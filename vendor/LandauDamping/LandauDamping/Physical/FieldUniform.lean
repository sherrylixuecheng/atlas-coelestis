import LandauDamping.Physical.ClassL1Bounds
import LandauDamping.Physical.ClassNormHorizon
import LandauDamping.Physical.CompetitorFieldSummable

/-!
# The competitor's field is bounded uniformly on the horizon

`Limit.summable_norm_bareFieldCoeff_of_memPhysHkEll` says the competitor's field coefficients are
`ℓ¹` at each time.  The FTC–Fubini route needs more: a **single** bound on `∑_l‖Ê(t,l)_j‖` valid
at every `t` of the horizon, because the field multiplies the velocity gradient inside an integral
that is then integrated in time (`MATH-R10-time-derivative-route`).

The upgrade is quantitative bookkeeping and nothing else.  The landed qualitative proof already
runs on the lattice envelope `⟨l⟩^{2N}‖b(l, ξ)‖ ≤ C`, uniform in the velocity frequency `ξ`; what
this module does is keep `C` **linear in the class norm** instead of existentially quantified, so
that `Limit.PhysicalCompetitor.exists_bound_physHkEllNorm_physProfile` can be substituted into it.

* `Limit.tsum_norm_bareFieldCoeff_le_of_envelope` — the estimate itself, at an arbitrary
  coefficient field with a lattice envelope.  Three factors: the kernel's `C_W|l|^{-2}`, the
  symbol's `|l_j| ≤ |l|`, and the envelope; the zero mode dies by its own `l_j`.
* `Limit.exists_uniform_latticeEnvelope` — the envelope with the constant linear in the class
  norm, from the two `L¹` bounds of `Physical/ClassL1Bounds.lean`.
* `Limit.PhysicalCompetitor.exists_bound_field` — the two composed at the competitor: one
  constant `S`, bound **before** `t`, with `‖E(t, y)_j‖ ≤ S` everywhere on the horizon.

## Regime

Every `d`, `K`, `L`, `N` with `1 ≤ N`, `d < 2N`, `2N + 1 ≤ K`, `d < 2L`; every horizon `0 ≤ T`.
The kernel hypothesis is `cleanLD.tex`'s own `|Ŵ(k)| ≤ C_w|k|^{-2}`.  No smallness, no Gevrey,
no `ε`.

## Fidelity

Helpers throughout; no source `label:`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The estimate, at an arbitrary coefficient field with an envelope -/

/-- **The termwise field bound.**  Each field coefficient is dominated by the kernel constant
times the envelope times `⟨l⟩^{-2N}`, with **no dependence on the shear parameter `t`** — the
envelope being uniform in the velocity frequency is exactly what removes it.  The zero mode's
coefficient vanishes by its own symbol factor.

Regime: every `d`, `N`, `t`, `j`, `l`; `0 ≤ C_W`, `0 ≤ A`, and the source's own kernel decay. -/
theorem norm_bareFieldCoeff_le_of_envelope (N : ℕ)
    {W : LatticeVec d → ℂ} {C_W : ℝ} (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    {b : MixedCoeffField d d} {A : ℝ} (hA : 0 ≤ A)
    (henv : ∀ (l : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      latticeBracket l ^ (2 * N : ℕ) * ‖b l xi‖ ≤ A)
    (t : ℝ) (j : Fin d) (l : LatticeVec d) :
    ‖bareFieldCoeff W b t l j‖ ≤ (C_W * A) * (latticeBracket l ^ (2 * N : ℕ))⁻¹ := by
  classical
  by_cases hl : l = 0
  · have hzero : bareFieldCoeff W b t l j = 0 := by
      rw [bareFieldCoeff, hl]
      norm_num
    rw [hzero, norm_zero]
    have hposb : (0 : ℝ) < latticeBracket l :=
      lt_of_lt_of_le zero_lt_one (one_le_latticeBracket l)
    have hpow : (0 : ℝ) < latticeBracket l ^ (2 * N : ℕ) := by positivity
    have hnn : (0 : ℝ) ≤ C_W * A := mul_nonneg hCW hA
    positivity
  · have hone : (1 : ℝ) ≤ latticeNorm l := one_le_latticeNorm hl
    have hposn : (0 : ℝ) < latticeNorm l := lt_of_lt_of_le zero_lt_one hone
    have hposb : (0 : ℝ) < latticeBracket l :=
      lt_of_lt_of_le zero_lt_one (one_le_latticeBracket l)
    have hpow : (0 : ℝ) < latticeBracket l ^ (2 * N : ℕ) := by positivity
    have hsym : |((l j : ℤ) : ℝ)| ≤ latticeNorm l := abs_coord_le_latticeNorm l j
    have hker : ‖W l‖ ≤ C_W * latticeNorm l ^ (-(2 : ℝ)) := hW l hl
    have htrace : ‖bareTrace b t l‖ ≤ A * (latticeBracket l ^ (2 * N : ℕ))⁻¹ := by
      have h := henv l (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
      rw [le_mul_inv_iff₀ hpow, bareTrace]
      linarith [h]
    have hnorm : ‖bareFieldCoeff W b t l j‖
        = |((l j : ℤ) : ℝ)| * (‖W l‖ * ‖bareTrace b t l‖) := by
      rw [bareFieldCoeff, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_intCast]
      ring
    have hkerbound : ‖W l‖ ≤ C_W * (latticeNorm l)⁻¹ * (latticeNorm l)⁻¹ := by
      have hrw : latticeNorm l ^ (-(2 : ℝ)) = (latticeNorm l)⁻¹ * (latticeNorm l)⁻¹ := by
        rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
        field_simp
      rw [hrw] at hker
      calc ‖W l‖ ≤ C_W * ((latticeNorm l)⁻¹ * (latticeNorm l)⁻¹) := hker
        _ = C_W * (latticeNorm l)⁻¹ * (latticeNorm l)⁻¹ := by ring
    have hcoordinv : |((l j : ℤ) : ℝ)| * (latticeNorm l)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hposn, one_mul]
      exact hsym
    have hinvle : (latticeNorm l)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hposn]
      exact hone
    have hT0 : (0 : ℝ) ≤ ‖bareTrace b t l‖ := norm_nonneg _
    have habs : (0 : ℝ) ≤ |((l j : ℤ) : ℝ)| := abs_nonneg _
    calc ‖bareFieldCoeff W b t l j‖
        = |((l j : ℤ) : ℝ)| * (‖W l‖ * ‖bareTrace b t l‖) := hnorm
      _ ≤ |((l j : ℤ) : ℝ)| * ((C_W * (latticeNorm l)⁻¹ * (latticeNorm l)⁻¹)
            * (A * (latticeBracket l ^ (2 * N : ℕ))⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ?_ habs
          exact mul_le_mul hkerbound htrace hT0 (by positivity)
      _ = (C_W * A * (latticeBracket l ^ (2 * N : ℕ))⁻¹)
            * ((|((l j : ℤ) : ℝ)| * (latticeNorm l)⁻¹) * (latticeNorm l)⁻¹) := by ring
      _ ≤ (C_W * A * (latticeBracket l ^ (2 * N : ℕ))⁻¹) * (1 * 1) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hcoordinv hinvle (by positivity) zero_le_one) ?_
          have hnn : (0 : ℝ) ≤ C_W * A := mul_nonneg hCW hA
          have hp : (0 : ℝ) < (latticeBracket l ^ (2 * N : ℕ))⁻¹ := by positivity
          positivity
      _ = (C_W * A) * (latticeBracket l ^ (2 * N : ℕ))⁻¹ := by ring


/-- **The `ℓ¹` field bound, quantitatively.**

    ∑_l‖Ê[b](t,l)_j‖ ≤ C_W·A·∑_l⟨l⟩^{-2N} ,

whenever `⟨l⟩^{2N}‖b(l, ξ)‖ ≤ A` uniformly in the velocity frequency.  Uniformity in `ξ` is what
lets the envelope be read on the moving line `ξ = t·l` where `Limit.bareTrace` evaluates it, and
is therefore also what makes the conclusion uniform in `t`.

Regime: every `d`, `N` with `d < 2N`; every `t`, `j`; `0 ≤ C_W`, `0 ≤ A`, and the source's own
kernel decay. -/
theorem tsum_norm_bareFieldCoeff_le_of_envelope (N : ℕ) (hNd : d < 2 * N)
    {W : LatticeVec d → ℂ} {C_W : ℝ} (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    {b : MixedCoeffField d d} {A : ℝ} (hA : 0 ≤ A)
    (henv : ∀ (l : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      latticeBracket l ^ (2 * N : ℕ) * ‖b l xi‖ ≤ A)
    (t : ℝ) (j : Fin d) :
    (∑' l : LatticeVec d, ‖bareFieldCoeff W b t l j‖)
      ≤ C_W * A * ∑' l : LatticeVec d, (latticeBracket l ^ (2 * N : ℕ))⁻¹ := by
  classical
  have hmaj : Summable fun l : LatticeVec d =>
      (C_W * A) * (latticeBracket l ^ (2 * N : ℕ))⁻¹ :=
    (summable_latticeBracket_npow_inv N hNd).mul_left _
  have hterm : ∀ l : LatticeVec d, ‖bareFieldCoeff W b t l j‖
      ≤ (C_W * A) * (latticeBracket l ^ (2 * N : ℕ))⁻¹ := fun l =>
    norm_bareFieldCoeff_le_of_envelope N hCW hW hA henv t j l
  have hsum : Summable fun l : LatticeVec d => ‖bareFieldCoeff W b t l j‖ :=
    Summable.of_nonneg_of_le (fun l => norm_nonneg _) hterm hmaj
  calc (∑' l : LatticeVec d, ‖bareFieldCoeff W b t l j‖)
      ≤ ∑' l : LatticeVec d, (C_W * A) * (latticeBracket l ^ (2 * N : ℕ))⁻¹ :=
        hsum.tsum_le_tsum hterm hmaj
    _ = C_W * A * ∑' l : LatticeVec d, (latticeBracket l ^ (2 * N : ℕ))⁻¹ :=
        tsum_mul_left

/-! ## The envelope, with the constant linear in the class norm -/

/-- **The lattice envelope, uniformly over a class-norm ball.**

`Limit.exists_latticeEnvelope_of_memPhysHkEll` produces a constant per function; this produces a
constant per *class*, with the dependence on the function reduced to the single factor
`physHkEllNorm K L u`.  That is exactly what a horizon-uniform statement needs, because
`Limit.PhysicalCompetitor.exists_bound_physHkEllNorm_physProfile` bounds that factor uniformly.

Regime: every `d`, `K`, `L`, `N` with `1 ≤ N`, `2N + 1 ≤ K`, `d < 2L`. -/
theorem exists_uniform_latticeEnvelope (K L : ℕ) (N : ℕ) (hN1 : 1 ≤ N) (hNK : 2 * N + 1 ≤ K)
    (hL : d < 2 * L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X d → EuclideanSpace ℝ (Fin d) → ℂ,
      (∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v) →
        MemPhysHkEll K L u → ∀ (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
          latticeBracket k ^ (2 * N : ℕ) * ‖physCoeff u k xi‖ ≤ C * physHkEllNorm K L u := by
  classical
  have hzerodeg : (∑ i, (0 : Fin d → ℕ) i) = 0 := by simp
  obtain ⟨C1, hC10, hC1⟩ := exists_bound_integral_physMoment (d := d) (K := K) (L := L)
    (β := (0 : Fin d → ℕ)) (by rw [hzerodeg]; exact Nat.zero_le L)
    (by rw [hzerodeg]; simpa using hL)
  choose Cj hCj0 hCj using fun j : Fin d =>
    exists_bound_integral_iteratedPositionDeriv_physMoment (d := d) K L (2 * N) (by omega)
      (0 : Fin d → ℕ) (by rw [hzerodeg]; exact Nat.zero_le L)
      (by rw [hzerodeg]; simpa using hL) j
  refine ⟨((1 + 2 * d : ℕ) : ℝ) ^ N * boxCoeffConst d * (C1 + ∑ j : Fin d, Cj j), ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ ((1 + 2 * d : ℕ) : ℝ) ^ N * boxCoeffConst d :=
      mul_nonneg (by positivity) (boxCoeffConst_nonneg d)
    have h2 : (0 : ℝ) ≤ C1 + ∑ j : Fin d, Cj j := by
      have : (0 : ℝ) ≤ ∑ j : Fin d, Cj j := Finset.sum_nonneg fun j _ => hCj0 j
      linarith
    exact mul_nonneg h1 h2
  intro u hper hu k xi
  -- the zeroth moment IS the function
  have hmon : ∀ v : EuclideanSpace ℝ (Fin d),
      CylinderFourier.velMonomial (0 : Fin d → ℕ) v = 1 := by
    intro v
    rw [CylinderFourier.velMonomial]
    exact Finset.prod_eq_one fun i _ => by simp
  have hzerofun : (fun (y : X d) (w : EuclideanSpace ℝ (Fin d)) =>
      CylinderFourier.velMonomial (0 : Fin d → ℕ) w * u y w) = u := by
    funext y w
    rw [hmon w, one_mul]
  -- the fibrewise smoothness and the two integrabilities
  have hfib : ∀ v : EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ((2 * N + 1 : ℕ) : WithTop ℕ∞) fun x : X d => u x v := by
    intro v
    have hjoint : ContDiff ℝ ((2 * N + 1 : ℕ) : WithTop ℕ∞)
        (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) := by
      refine hu.contDiff.of_le ?_
      exact_mod_cast hNK
    exact hjoint.comp (contDiff_id.prodMk contDiff_const)
  have hu0 : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)
      (physProdMeasure d) := by
    have h := integrable_physMoment_of_memPhysHkEll (β := (0 : Fin d → ℕ))
      (by rw [hzerodeg]; exact Nat.zero_le L) (by rw [hzerodeg]; simpa using hL) hu
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    rw [physMoment_apply, hmon p.2, one_mul]
  have hd : ∀ j : Fin d, Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedPositionDeriv j (2 * N) u p.1 p.2) (physProdMeasure d) := by
    intro j
    have h := integrable_iteratedPositionDeriv_physMoment (m := 2 * N) hu (by omega)
      (β := (0 : Fin d → ℕ)) (by rw [hzerodeg]; exact Nat.zero_le L)
      (by rw [hzerodeg]; simpa using hL) j
    rwa [hzerofun] at h
  -- the landed envelope, with both `L¹` norms bounded by the class norm
  have hbase := latticeBracket_pow_mul_norm_physCoeff_le N hN1 hfib hper hu0 hd k xi
  have hb1 : (∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d)) ≤ C1 * physHkEllNorm K L u := by
    have h := hC1 u hu
    refine le_trans (le_of_eq ?_) h
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [physMoment_apply, hmon p.2, one_mul]
  have hb2 : ∀ j : Fin d,
      (∫ p, ‖iteratedPositionDeriv j (2 * N) u p.1 p.2‖ ∂(physProdMeasure d))
        ≤ Cj j * physHkEllNorm K L u := by
    intro j
    have h := hCj j u hu
    rwa [hzerofun] at h
  have hsumb : (∑ j : Fin d, ∫ p, ‖iteratedPositionDeriv j (2 * N) u p.1 p.2‖
        ∂(physProdMeasure d))
      ≤ (∑ j : Fin d, Cj j) * physHkEllNorm K L u := by
    calc (∑ j : Fin d, ∫ p, ‖iteratedPositionDeriv j (2 * N) u p.1 p.2‖ ∂(physProdMeasure d))
        ≤ ∑ j : Fin d, Cj j * physHkEllNorm K L u := Finset.sum_le_sum fun j _ => hb2 j
      _ = (∑ j : Fin d, Cj j) * physHkEllNorm K L u := by rw [← Finset.sum_mul]
  refine hbase.trans ?_
  have hconst : (0 : ℝ) ≤ ((1 + 2 * d : ℕ) : ℝ) ^ N * boxCoeffConst d :=
    mul_nonneg (by positivity) (boxCoeffConst_nonneg d)
  calc ((1 + 2 * d : ℕ) : ℝ) ^ N * boxCoeffConst d
        * ((∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d))
          + ∑ j : Fin d, ∫ p, ‖iteratedPositionDeriv j (2 * N) u p.1 p.2‖
              ∂(physProdMeasure d))
      ≤ ((1 + 2 * d : ℕ) : ℝ) ^ N * boxCoeffConst d
          * (C1 * physHkEllNorm K L u + (∑ j : Fin d, Cj j) * physHkEllNorm K L u) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hb1 hsumb) hconst
    _ = ((1 + 2 * d : ℕ) : ℝ) ^ N * boxCoeffConst d * (C1 + ∑ j : Fin d, Cj j)
          * physHkEllNorm K L u := by ring

/-- **The competitor's own lattice envelope, uniform on the horizon.**

`⟨l⟩^{2(d+1)}‖a(t, l, ξ)‖ ≤ A` at every horizon time, every mode and every velocity frequency,
with `A` bound **before** all three.  This is the hypothesis
`Limit.norm_bareFieldCoeff_le_of_envelope` and
`Limit.tsum_norm_bareFieldCoeff_le_of_envelope` read, and the uniformity in the velocity frequency
is what lets them be applied on the moving line.

Regime: every `d`, `K`, `L` with `5d + 6 ≤ K` and `2d + 4 ≤ L`; every horizon `0 ≤ T`. -/
theorem PhysicalCompetitor.exists_uniform_envelope {W : LatticeVec d → ℂ} {T : ℝ} {K L : ℕ}
    {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : physClassFloorK d ≤ K) (hL : physClassFloorL d ≤ L) (hT0 : 0 ≤ T) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ (l : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
        latticeBracket l ^ (2 * (d + 1) : ℕ)
            * ‖physCompetitorFamily (physProfile f0 F t) 0 l xi‖ ≤ A := by
  classical
  have hKf : 5 * d + 6 ≤ K := by
    have := hK
    rwa [physClassFloorK] at this
  have hLf : 2 * d + 4 ≤ L := by
    have := hL
    rwa [physClassFloorL] at this
  obtain ⟨M, hM0, hM⟩ := H.exists_bound_physHkEllNorm_physProfile hT0
  obtain ⟨C, hC0, hC⟩ := exists_uniform_latticeEnvelope (d := d) K L (d + 1) (by omega)
    (by omega) (by omega)
  have hnu0 : (0 : ℝ) ≤ fourierModeNormalization d := fourierModeNormalization_nonneg d
  refine ⟨fourierModeNormalization d * (C * M), by positivity, ?_⟩
  intro t ht l xi
  have hmem : MemPhysHkEll K L (physProfile f0 F t) := H.memPhysHkEll_physProfile ht
  have hper : ∀ v : EuclideanSpace ℝ (Fin d),
      PeriodicX2pi fun z : X d => physProfile f0 F t z v := H.periodicX2pi_physProfile t
  have hval : physCompetitorFamily (physProfile f0 F t) 0 l xi
      = ((fourierModeNormalization d : ℝ) : ℂ) * physCoeff (physProfile f0 F t) l xi := by
    rw [physCompetitorFamily_zero]
  have hnorm : ‖physCompetitorFamily (physProfile f0 F t) 0 l xi‖
      = fourierModeNormalization d * ‖physCoeff (physProfile f0 F t) l xi‖ := by
    rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnu0]
  have hbase := hC (physProfile f0 F t) hper hmem l xi
  calc latticeBracket l ^ (2 * (d + 1) : ℕ)
          * ‖physCompetitorFamily (physProfile f0 F t) 0 l xi‖
      = fourierModeNormalization d * (latticeBracket l ^ (2 * (d + 1) : ℕ)
          * ‖physCoeff (physProfile f0 F t) l xi‖) := by rw [hnorm]; ring
    _ ≤ fourierModeNormalization d * (C * physHkEllNorm K L (physProfile f0 F t)) :=
        mul_le_mul_of_nonneg_left hbase hnu0
    _ ≤ fourierModeNormalization d * (C * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM t ht) hC0) hnu0

/-! ## The field itself -/

/-- The physical field is bounded by the `ℓ¹` norm of its own coefficients: the lattice character
is unimodular, so the synthesis is dominated termwise. -/
theorem norm_physicalField_le_tsum {W : LatticeVec d → ℂ} {b : MixedCoeffField d d} (t : ℝ)
    (j : Fin d) (hsum : Summable fun l : LatticeVec d => ‖bareFieldCoeff W b t l j‖) (x : X d) :
    ‖physicalField W b t x j‖ ≤ ∑' l : LatticeVec d, ‖bareFieldCoeff W b t l j‖ := by
  have hfield : physicalField W b t x j
      = ∑' l : LatticeVec d, bareFieldCoeff W b t l j * latticeChar l x := rfl
  have hnormfun : (fun l : LatticeVec d => ‖bareFieldCoeff W b t l j * latticeChar l x‖)
      = fun l : LatticeVec d => ‖bareFieldCoeff W b t l j‖ := by
    funext l
    rw [norm_mul, norm_latticeChar, mul_one]
  rw [hfield]
  refine (norm_tsum_le_tsum_norm (by rw [hnormfun]; exact hsum)).trans_eq ?_
  rw [hnormfun]

/-! ## The competitor -/

/-- **The competitor's field, bounded uniformly on the horizon.**

One constant `S`, bound **before** the time, the shear parameter, the component and the position:
`‖E(t, y)_j‖ ≤ S` for every `t ∈ [0, T]`.  This is what the FTC–Fubini route needs and what
`Limit.summable_norm_bareFieldCoeff_of_memPhysHkEll`, being an existential per time, does not
supply.

Regime: every `d`, `K`, `L` with `5d + 6 ≤ K` and `2d + 4 ≤ L`; every horizon `0 ≤ T`; `0 ≤ C_W`
and the source's own kernel decay. -/
theorem PhysicalCompetitor.exists_bound_field {W : LatticeVec d → ℂ} {T : ℝ} {K L : ℕ} {n0 : ℂ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : physClassFloorK d ≤ K) (hL : physClassFloorL d ≤ L) {C_W : ℝ} (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hT0 : 0 ≤ T) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (s : ℝ) (j : Fin d) (x : X d),
      ‖physicalField W (physCompetitorFamily (physProfile f0 F t) 0) s x j‖ ≤ S := by
  classical
  have hKf : 5 * d + 6 ≤ K := by
    have := hK
    rwa [physClassFloorK] at this
  have hLf : 2 * d + 4 ≤ L := by
    have := hL
    rwa [physClassFloorL] at this
  obtain ⟨M, hM0, hM⟩ := H.exists_bound_physHkEllNorm_physProfile hT0
  obtain ⟨C, hC0, hC⟩ := exists_uniform_latticeEnvelope (d := d) K L (d + 1) (by omega)
    (by omega) (by omega)
  set nu : ℝ := fourierModeNormalization d with hnu
  have hnu0 : (0 : ℝ) ≤ nu := fourierModeNormalization_nonneg d
  set A : ℝ := nu * (C * M) with hA
  have hA0 : (0 : ℝ) ≤ A := by
    have : (0 : ℝ) ≤ C * M := mul_nonneg hC0 hM0
    exact mul_nonneg hnu0 this
  set Z : ℝ := ∑' l : LatticeVec d, (latticeBracket l ^ (2 * (d + 1) : ℕ))⁻¹ with hZ
  have hZ0 : (0 : ℝ) ≤ Z := by
    rw [hZ]
    refine tsum_nonneg fun l => ?_
    have h1 : (0 : ℝ) < latticeBracket l := lt_of_lt_of_le zero_lt_one (one_le_latticeBracket l)
    positivity
  refine ⟨C_W * A * Z, by positivity, ?_⟩
  intro t ht s j x
  -- the envelope at the competitor's own family
  have hmem : MemPhysHkEll K L (physProfile f0 F t) := H.memPhysHkEll_physProfile ht
  have hper : ∀ v : EuclideanSpace ℝ (Fin d),
      PeriodicX2pi fun z : X d => physProfile f0 F t z v := H.periodicX2pi_physProfile t
  have henv : ∀ (l : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      latticeBracket l ^ (2 * (d + 1) : ℕ)
          * ‖physCompetitorFamily (physProfile f0 F t) 0 l xi‖ ≤ A := by
    intro l xi
    have hval : physCompetitorFamily (physProfile f0 F t) 0 l xi
        = ((nu : ℝ) : ℂ) * physCoeff (physProfile f0 F t) l xi := by
      rw [physCompetitorFamily_zero]
    have hbase := hC (physProfile f0 F t) hper hmem l xi
    have hnorm : ‖physCompetitorFamily (physProfile f0 F t) 0 l xi‖
        = nu * ‖physCoeff (physProfile f0 F t) l xi‖ := by
      rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnu0]
    have hbr0 : (0 : ℝ) ≤ latticeBracket l ^ (2 * (d + 1) : ℕ) :=
      pow_nonneg (le_trans zero_le_one (one_le_latticeBracket l)) _
    have hnormle : physHkEllNorm K L (physProfile f0 F t) ≤ M := hM t ht
    calc latticeBracket l ^ (2 * (d + 1) : ℕ)
            * ‖physCompetitorFamily (physProfile f0 F t) 0 l xi‖
        = nu * (latticeBracket l ^ (2 * (d + 1) : ℕ)
            * ‖physCoeff (physProfile f0 F t) l xi‖) := by rw [hnorm]; ring
      _ ≤ nu * (C * physHkEllNorm K L (physProfile f0 F t)) :=
          mul_le_mul_of_nonneg_left hbase hnu0
      _ ≤ nu * (C * M) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnormle hC0) hnu0
      _ = A := by rw [hA]
  -- the `ℓ¹` bound and the synthesis
  have hsum : Summable fun l : LatticeVec d =>
      ‖bareFieldCoeff W (physCompetitorFamily (physProfile f0 F t) 0) s l j‖ :=
    H.summable_norm_bareFieldCoeff hK hL hCW hW ht s j
  have htsum := tsum_norm_bareFieldCoeff_le_of_envelope (d := d) (d + 1) (by omega) hCW hW
    hA0 henv s j
  exact (norm_physicalField_le_tsum s j hsum x).trans htsum

end

end Limit

end LandauDamping
