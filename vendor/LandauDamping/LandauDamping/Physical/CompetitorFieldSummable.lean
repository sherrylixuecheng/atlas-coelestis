import LandauDamping.Physical.CompetitorField
import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction.Decay

/-!
# The competitor's field coefficients are `ℓ¹`

`Limit.summable_norm_bareFieldCoeff` is the landed `ℓ¹` bound on the field's Fourier coefficients
and it hypothesises **mixed Gevrey decay** of the coefficient field, which a finite-Sobolev
competitor has none of.  This module is the polynomial replacement, and it needs nothing but the
source's own kernel hypothesis and the physical class:

* the kernel contributes `C_W·|l|^{-2}` (`hW`, `cleanLD.tex`'s displayed bound);
* the field symbol contributes `|l_j| ≤ |l|`;
* the density contributes `⟨l⟩^{-2N}` from `Limit.latticeBracket_pow_mul_norm_physCoeff_le` —
  **uniformly in the velocity frequency**, which is exactly what lets it be read on the moving line
  `η = t·l` where `Limit.bareTrace` evaluates it.

The three together give `‖Ê(t,l)_j‖ ≤ C·⟨l⟩^{-2N}` off the zero mode, and the zero mode's term
vanishes identically (`l_j = 0`), so the lattice `p`-series closes it at `d < 2N`.

## Regime

Every `d`, every `t` in the closed horizon, every component `j`; `N` with `1 ≤ N`, `d < 2N`, and
the class orders `2N + 1 ≤ K`, `d < 2L`.  No smallness, no Gevrey, no `ε`.

## Fidelity

Helpers throughout; no source `label:`.  This is the `ℓ¹` hypothesis blueprint items 19.26 and
19.28 consume.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The envelope at a class member -/

/-- **The lattice envelope, at a member of the physical class**, with the constant bound before the
mode and the velocity frequency (`AGENTS.md`: constants uniform-by-type).

Regime: every `d`, `K`, `L`, `N` with `1 ≤ N`, `2N + 1 ≤ K`, `d < 2L`; `u` `2π`-periodic in
position and in `H^K_L`. -/
theorem exists_latticeEnvelope_of_memPhysHkEll {K L : ℕ} (N : ℕ) (hN1 : 1 ≤ N)
    (hNK : 2 * N + 1 ≤ K) (hL : d < 2 * L) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hu : MemPhysHkEll K L u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      latticeBracket k ^ (2 * N : ℕ) * ‖physCoeff u k xi‖ ≤ C := by
  classical
  have hmon : ∀ v : EuclideanSpace ℝ (Fin d),
      CylinderFourier.velMonomial (0 : Fin d → ℕ) v = 1 := by
    intro v
    rw [CylinderFourier.velMonomial]
    refine Finset.prod_eq_one ?_
    intro i _
    simp
  -- the fibrewise smoothness
  have hfib : ∀ v : EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ((2 * N + 1 : ℕ) : WithTop ℕ∞) fun x : X d => u x v := by
    intro v
    have hjoint : ContDiff ℝ ((2 * N + 1 : ℕ) : WithTop ℕ∞)
        (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) := by
      refine hu.contDiff.of_le ?_
      exact_mod_cast hNK
    have hinc : ContDiff ℝ ((2 * N + 1 : ℕ) : WithTop ℕ∞)
        (fun x : X d => ((x, v) : X d × EuclideanSpace ℝ (Fin d))) :=
      contDiff_id.prodMk contDiff_const
    exact hjoint.comp hinc
  -- joint integrability of `u` and of its pure position derivatives
  have hu0 : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)
      (physProdMeasure d) := by
    have h := integrable_physMoment_of_memPhysHkEll (β := (0 : Fin d → ℕ))
      (by simp) (by simpa using hL) hu
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    rw [physMoment_apply, hmon p.2, one_mul]
  have hd : ∀ j : Fin d, Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedPositionDeriv j (2 * N) u p.1 p.2) (physProdMeasure d) := by
    intro j
    have h := integrable_iteratedPositionDeriv_physMoment (m := 2 * N) hu
      (by omega) (β := (0 : Fin d → ℕ)) (by simp) (by simpa using hL) j
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    have hfun : (fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) =>
          CylinderFourier.velMonomial (0 : Fin d → ℕ) v * u x v)
        = u := by
      funext x v
      rw [hmon v, one_mul]
    rw [hfun]
  refine ⟨((1 + 2 * d : ℕ) : ℝ) ^ N * boxCoeffConst d *
    ((∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d))
      + ∑ j : Fin d, ∫ p, ‖iteratedPositionDeriv j (2 * N) u p.1 p.2‖ ∂(physProdMeasure d)),
    ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ ((1 + 2 * d : ℕ) : ℝ) ^ N * boxCoeffConst d :=
      mul_nonneg (by positivity) (boxCoeffConst_nonneg d)
    have h2 : (0 : ℝ) ≤ (∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d))
        + ∑ j : Fin d, ∫ p, ‖iteratedPositionDeriv j (2 * N) u p.1 p.2‖
            ∂(physProdMeasure d) := by
      have ha : (0 : ℝ) ≤ ∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d) :=
        integral_nonneg fun p => norm_nonneg _
      have hb : (0 : ℝ) ≤ ∑ j : Fin d, ∫ p, ‖iteratedPositionDeriv j (2 * N) u p.1 p.2‖
          ∂(physProdMeasure d) :=
        Finset.sum_nonneg fun j _ => integral_nonneg fun p => norm_nonneg _
      linarith
    exact mul_nonneg h1 h2
  · intro k xi
    exact latticeBracket_pow_mul_norm_physCoeff_le N hN1 hfib hper hu0 hd k xi

/-! ## The `ℓ¹` bound -/

/-- **The field coefficients of a physical class member are `ℓ¹`.**

`Limit.summable_norm_bareFieldCoeff` is the Gevrey version; this is the polynomial one, and it is
what a finite-Sobolev competitor supplies.

Regime: every `d`, `K`, `L`, `N` with `1 ≤ N`, `d < 2N`, `2N + 1 ≤ K`, `d < 2L`; every `t`, `j`.
The kernel hypothesis is `cleanLD.tex`'s own `|Ŵ(k)| ≤ C_w|k|^{-2}` read at `gamma = 1`. -/
theorem summable_norm_bareFieldCoeff_of_memPhysHkEll {K L : ℕ} (N : ℕ) (hN1 : 1 ≤ N)
    (hNd : d < 2 * N) (hNK : 2 * N + 1 ≤ K) (hL : d < 2 * L)
    {W : LatticeVec d → ℂ} {C_W : ℝ} (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hu : MemPhysHkEll K L u) (t : ℝ) (j : Fin d) :
    Summable fun l : LatticeVec d =>
      ‖bareFieldCoeff W (physCompetitorFamily u 0) t l j‖ := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_latticeEnvelope_of_memPhysHkEll N hN1 hNK hL hper hu
  set nu : ℝ := fourierModeNormalization d with hnu
  have hnu0 : (0 : ℝ) ≤ nu := fourierModeNormalization_nonneg d
  -- the majorant
  have hmaj : Summable fun l : LatticeVec d =>
      (C_W * (nu * C)) * (latticeBracket l ^ (2 * N : ℕ))⁻¹ :=
    (summable_latticeBracket_npow_inv N hNd).mul_left _
  refine Summable.of_nonneg_of_le (fun l => norm_nonneg _) (fun l => ?_) hmaj
  by_cases hl : l = 0
  · -- the zero mode's coefficient vanishes: the symbol carries the factor `l_j`
    have hzero : bareFieldCoeff W (physCompetitorFamily u 0) t l j = 0 := by
      rw [bareFieldCoeff, hl]
      norm_num
    rw [hzero, norm_zero]
    have hpos : (0 : ℝ) < latticeBracket l ^ (2 * N : ℕ) := by
      have h1 : (0 : ℝ) < latticeBracket l :=
        lt_of_lt_of_le zero_lt_one (one_le_latticeBracket l)
      positivity
    have : (0 : ℝ) ≤ (C_W * (nu * C)) * (latticeBracket l ^ (2 * N : ℕ))⁻¹ := by
      have hnn : (0 : ℝ) ≤ C_W * (nu * C) := mul_nonneg hCW (mul_nonneg hnu0 hC0)
      positivity
    exact this
  · have hone : (1 : ℝ) ≤ latticeNorm l := one_le_latticeNorm hl
    have hposn : (0 : ℝ) < latticeNorm l := lt_of_lt_of_le zero_lt_one hone
    have hposb : (0 : ℝ) < latticeBracket l :=
      lt_of_lt_of_le zero_lt_one (one_le_latticeBracket l)
    -- the three factors
    have hsym : |((l j : ℤ) : ℝ)| ≤ latticeNorm l := abs_coord_le_latticeNorm l j
    have hker : ‖W l‖ ≤ C_W * latticeNorm l ^ (-(2 : ℝ)) := hW l hl
    have htrace : ‖bareTrace (physCompetitorFamily u 0) t l‖
        ≤ nu * C * (latticeBracket l ^ (2 * N : ℕ))⁻¹ := by
      have hval : bareTrace (physCompetitorFamily u 0) t l
          = ((nu : ℝ) : ℂ) * physCoeff u l (t • latticeToEuclidean l) := by
        rw [bareTrace, physCompetitorFamily_zero]
      have henv := hC l (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
      have hpow : (0 : ℝ) < latticeBracket l ^ (2 * N : ℕ) := by positivity
      have hle : ‖physCoeff u l (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))‖
          ≤ C * (latticeBracket l ^ (2 * N : ℕ))⁻¹ := by
        rw [le_mul_inv_iff₀ hpow]
        linarith [henv]
      rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnu0]
      have := mul_le_mul_of_nonneg_left hle hnu0
      calc nu * ‖physCoeff u l (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))‖
          ≤ nu * (C * (latticeBracket l ^ (2 * N : ℕ))⁻¹) := this
        _ = nu * C * (latticeBracket l ^ (2 * N : ℕ))⁻¹ := by ring
    -- put them together
    have hnorm : ‖bareFieldCoeff W (physCompetitorFamily u 0) t l j‖
        = |((l j : ℤ) : ℝ)| * (‖W l‖ * ‖bareTrace (physCompetitorFamily u 0) t l‖) := by
      rw [bareFieldCoeff]
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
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
    have hT0 : (0 : ℝ) ≤ ‖bareTrace (physCompetitorFamily u 0) t l‖ := norm_nonneg _
    have habs : (0 : ℝ) ≤ |((l j : ℤ) : ℝ)| := abs_nonneg _
    calc ‖bareFieldCoeff W (physCompetitorFamily u 0) t l j‖
        = |((l j : ℤ) : ℝ)| * (‖W l‖ * ‖bareTrace (physCompetitorFamily u 0) t l‖) := hnorm
      _ ≤ |((l j : ℤ) : ℝ)| * ((C_W * (latticeNorm l)⁻¹ * (latticeNorm l)⁻¹)
            * (nu * C * (latticeBracket l ^ (2 * N : ℕ))⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ?_ habs
          exact mul_le_mul hkerbound htrace hT0
            (by positivity)
      _ = (C_W * (nu * C) * (latticeBracket l ^ (2 * N : ℕ))⁻¹)
            * ((|((l j : ℤ) : ℝ)| * (latticeNorm l)⁻¹) * (latticeNorm l)⁻¹) := by ring
      _ ≤ (C_W * (nu * C) * (latticeBracket l ^ (2 * N : ℕ))⁻¹) * (1 * 1) := by
          refine mul_le_mul_of_nonneg_left ?_ ?_
          · exact mul_le_mul hcoordinv hinvle (by positivity) zero_le_one
          · have hnn : (0 : ℝ) ≤ C_W * (nu * C) := mul_nonneg hCW (mul_nonneg hnu0 hC0)
            have hp : (0 : ℝ) < (latticeBracket l ^ (2 * N : ℕ))⁻¹ := by positivity
            positivity
      _ = (C_W * (nu * C)) * (latticeBracket l ^ (2 * N : ℕ))⁻¹ := by ring

end

end Limit

end LandauDamping
