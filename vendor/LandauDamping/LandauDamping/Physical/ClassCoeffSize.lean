import LandauDamping.Physical.CoeffWeightedL2

/-!
# The size of a class member's coefficient field

This module instantiates `Physical/CoeffWeightedL2.lean`'s engine at a member of the physical
class `Limit.MemPhysHkEll K L`, and reads off the three shapes `Limit.UnregClassOn` asks for:

* `Limit.weightedCoeffSq_physMomentCoeff_le` — the weighted coefficient square of `v^β u`'s
  coefficient field, bounded by a constant (depending on `d` and the weight order alone) times
  `‖u‖²_{H^K_L}`;
* `Limit.weightedCoeffSq_physMomentCoeff_ne_top` — blueprint item 19.22's `hfin`;
* `Limit.integrable_sq_weighted_physMomentCoeff` — blueprint item 19.21's `hL2`;
* `Limit.sobolevNormQ_physMomentCoeff_le` — the single-moment half of item 19.23's `hbound`.

**Finiteness is proved before, and separately from, the size bound**, which is what
`MATH-P15a-uniqueness-assembly`'s Blocker 1 is about: a `toReal` on an infinite branch collapses
to `0` and would make the bound vacuous rather than informative.

## The order budget, stated once

Everything here runs at derivative order `n ≤ K` and moment order `|β| ≤ L` with the slack
`d < 2(L − |β|)`, and the weight order is any real `σ ≤ n`.  **No order beyond `n` is used** —
neither by the two multipliers (`Physical/CoeffPositionExact.lean`,
`Physical/CoeffVelocityMultiplier.lean`, both sharpened for exactly this) nor by the periodicity
bookkeeping (`Limit.periodicX2pi_iterate_coordDerivX_exactOrder` below, sharpened for the same
reason).  At the class floors that is `n = physClassFloorK d = 5d + 6` and `σ = 5d + 6`.

## Regime

Every `d`, `K`, `L`, `n ≤ K`, `σ ≤ n`, `β` with `|β| ≤ L` and `d < 2(L − |β|)`; `u` in the class
and fibrewise `2π`-periodic in position.

## Fidelity

Helpers; no source label, hence no `alignment:` row.  Feeds blueprint items 19.21–19.23 of
`_formalization/r10_physical_uniqueness.blueprint.md`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

attribute [local instance 101] secondCountableTopologyEither_of_left

noncomputable section

variable {d : ℕ}

/-! ## Two sharpened bookkeeping facts -/

/-- The squared `L²` seminorm of an a.e. strongly measurable function, as a lower Lebesgue integral. -/
theorem lintegral_enorm_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α] {mu : Measure α}
    (f : α → ℂ) (hf : AEStronglyMeasurable f mu) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂mu = eLpNorm f 2 mu ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast ((∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂mu) ^ (1 / (2 : ℝ))) 2,
    ← ENNReal.rpow_mul]
  norm_num

/-- **Periodicity of an iterated position derivative, at exactly the differentiation order.**
The landed `Limit.periodicX2pi_iterate_coordDerivX` asks for `C^{m+1}`; `C^m` is what the
argument uses, and the extra order is not affordable at `m = physClassFloorK d` (module
docstring of `Physical/CoeffPositionExact.lean`). -/
theorem periodicX2pi_iterate_coordDerivX_exactOrder (j : Fin d) :
    ∀ (m : ℕ) {w : X d → ℂ}, ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) w → PeriodicX2pi w →
      PeriodicX2pi ((CoordSobolev.coordDerivX j)^[m] w) := by
  intro m
  induction m with
  | zero =>
    intro w _ hper
    simpa using hper
  | succ m ih =>
    intro w hw hper
    have hwm : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) ((CoordSobolev.coordDerivX j)^[m] w) :=
      contDiff_iterate_coordDerivX_natOrder j m 1 hw
    have hpm : PeriodicX2pi ((CoordSobolev.coordDerivX j)^[m] w) :=
      ih (hw.of_le (by exact_mod_cast Nat.le_succ m)) hper
    have hdiff : ∀ x : X d, DifferentiableAt ℝ ((CoordSobolev.coordDerivX j)^[m] w) x :=
      fun x => (hwm.differentiable (by exact_mod_cast Nat.one_ne_zero)) x
    rw [Function.iterate_succ_apply']
    exact periodicX2pi_coordDerivX j hpm hdiff

/-! ## The `L²` membership of a velocity iterate -/

/-- **A pure velocity derivative of a moment is in `L²`** — the velocity twin of
`Limit.memLp_iteratedPositionDeriv_physMoment`, dominated by the class's own `iteratedFDeriv`
through `Limit.norm_iteratedVelocityDeriv_le`. -/
theorem memLp_iteratedVelocityDeriv_physMoment {K L m : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    (hm : m ≤ K) {γ : Fin d → ℕ} (hγ : (∑ i, γ i) ≤ L) (j : Fin d) :
    MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedVelocityDeriv j m (fun x v => CylinderFourier.velMonomial γ v * u x v) p.1 p.2)
      2 (physProdMeasure d) := by
  have hmm : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial γ p.2 * u p.1 p.2) :=
    (contDiff_physMoment γ hu.contDiff).of_le (by exact_mod_cast hm)
  have hmem := hu.memLp (mem_multiIndexLeDeg.mpr hγ) hm
  refine hmem.of_le ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact (continuous_iteratedVelocityDeriv j m hmm).aestronglyMeasurable
  · exact norm_iteratedVelocityDeriv_le j m hmm p.1 p.2

/-! ## The three `PhysL2Data` instances -/

/-- The moment `v^β u` of a periodic class member is Plancherel-ready. -/
theorem physL2Data_physMoment {K L : ℕ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemPhysHkEll K L u) (hper : ∀ v : EuclideanSpace ℝ (Fin d),
      PeriodicX2pi fun x : X d => u x v)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i)) :
    PhysL2Data (fun x v => CylinderFourier.velMonomial β v * u x v) := by
  refine ⟨(contDiff_physMoment β hu.contDiff).continuous, ?_, ?_, ?_⟩
  · intro v m x
    have h : u (x + twoPiShift m) v = u x v := hper v m x
    simp only
    rw [h]
  · exact integrable_physMoment_of_memPhysHkEll hβ hslack hu
  · exact memLp_physMoment hu hβ

/-- A pure position derivative of the moment is Plancherel-ready. -/
theorem physL2Data_iteratedPositionDeriv {K L n : ℕ} (hn : n ≤ K)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i)) (i : Fin d) :
    PhysL2Data (iteratedPositionDeriv i n
      (fun x v => CylinderFourier.velMonomial β v * u x v)) := by
  have hmm : ContDiff ℝ ((n : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial β p.2 * u p.1 p.2) :=
    (contDiff_physMoment β hu.contDiff).of_le (by exact_mod_cast hn)
  refine ⟨continuous_iteratedPositionDeriv i n hmm, ?_,
    integrable_iteratedPositionDeriv_physMoment hu hn hβ hslack i,
    memLp_iteratedPositionDeriv_physMoment hu hn hβ i⟩
  intro v
  have hfib : ContDiff ℝ ((n : ℕ) : WithTop ℕ∞)
      (fun x : X d => CylinderFourier.velMonomial β v * u x v) :=
    hmm.comp (contDiff_id.prodMk contDiff_const)
  have hperv : PeriodicX2pi fun x : X d => CylinderFourier.velMonomial β v * u x v := by
    intro m x
    have h : u (x + twoPiShift m) v = u x v := hper v m x
    simp only
    rw [h]
  exact periodicX2pi_iterate_coordDerivX_exactOrder i n hfib hperv

/-- A pure velocity derivative of the moment is Plancherel-ready.  Periodicity is free here:
the velocity iterate acts on the fibre `w x` as a whole, and `w (x + shift) = w x` as functions
of the velocity. -/
theorem physL2Data_iteratedVelocityDeriv {K L n : ℕ} (hn : n ≤ K)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i)) (i : Fin d) :
    PhysL2Data (iteratedVelocityDeriv i n
      (fun x v => CylinderFourier.velMonomial β v * u x v)) := by
  have hmm : ContDiff ℝ ((n : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial β p.2 * u p.1 p.2) :=
    (contDiff_physMoment β hu.contDiff).of_le (by exact_mod_cast hn)
  refine ⟨continuous_iteratedVelocityDeriv i n hmm, ?_,
    integrable_iteratedVelocityDeriv_physMoment hn hu hβ hslack i,
    memLp_iteratedVelocityDeriv_physMoment hu hn hβ i⟩
  intro v m x
  have hfun : (fun w : EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial β w * u (x + twoPiShift m) w)
      = fun w : EuclideanSpace ℝ (Fin d) => CylinderFourier.velMonomial β w * u x w := by
    funext w
    have h : u (x + twoPiShift m) w = u x w := hper w m x
    rw [h]
  simp only [iteratedVelocityDeriv]
  rw [hfun]

/-! ## The size constant -/

/-- The constant of `Limit.weightedCoeffSq_physMomentCoeff_le`: it depends on `d` and the
derivative order `n` alone, and is bound **before** the class member. -/
def physCoeffSizeConst (d n : ℕ) : ℝ :=
  ((1 + 2 * d : ℕ) : ℝ) ^ n * (2 * Real.pi) ^ d * (2 * (d : ℝ) + 1)

theorem physCoeffSizeConst_pos (d n : ℕ) : 0 < physCoeffSizeConst d n := by
  rw [physCoeffSizeConst]
  have h1 : (0 : ℝ) < ((1 + 2 * d : ℕ) : ℝ) ^ n := by positivity
  have h2 : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  have h3 : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
  positivity

theorem physCoeffSizeConst_nonneg (d n : ℕ) : 0 ≤ physCoeffSizeConst d n :=
  (physCoeffSizeConst_pos d n).le

/-! ## The headline size bound -/

/-- **The weighted coefficient square of a class member's moment.**

    ∑ₖ∫_ξ ⟨k,ξ⟩^{2σ}‖physMomentCoeff u β k ξ‖² ≤ physCoeffSizeConst d n · ‖u‖²_{H^K_L} ,

for every real weight order `σ ≤ n ≤ K`.  The constant is bound before `u`
(`AGENTS.md`: constants uniform-by-type).

Regime: every `d`, `K`, `L`, `n ≤ K`, `σ ≤ n`, `β` with `|β| ≤ L` and `d < 2(L − |β|)`; `u` in
the class and fibrewise `2π`-periodic in position. -/
theorem weightedCoeffSq_physMomentCoeff_le {K L n : ℕ} (hn : n ≤ K) {σ : ℝ} (hσn : σ ≤ (n : ℝ))
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i)) :
    weightedCoeffSq (sobolevWeight σ) (mixedCoeffUncurry (physMomentCoeff u β))
      ≤ ENNReal.ofReal (physCoeffSizeConst d n * physHkEllNorm K L u ^ 2) := by
  classical
  set N : ℝ := physHkEllNorm K L u with hN
  have hN0 : (0 : ℝ) ≤ N := physHkEllNorm_nonneg K L u
  have hmm : ContDiff ℝ ((n : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial β p.2 * u p.1 p.2) :=
    (contDiff_physMoment β hu.contDiff).of_le (by exact_mod_cast hn)
  -- every `L²` piece dominated by an `iteratedFDeriv` of the moment is at most `N` in `L²`
  have hpiece : ∀ (j : ℕ), j ≤ K → ∀ f : X d × EuclideanSpace ℝ (Fin d) → ℂ,
      AEStronglyMeasurable f (physProdMeasure d) →
      (∀ p, ‖f p‖ ≤ ‖iteratedFDeriv ℝ j (physMoment β u) p‖) →
      (∫⁻ p : X d × EuclideanSpace ℝ (Fin d), ‖f p‖ₑ ^ 2 ∂(physProdMeasure d))
        ≤ ENNReal.ofReal (N ^ 2) := by
    intro j hj f hf hle
    have hfin : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        iteratedFDeriv ℝ j (physMoment β u) p) 2 (physProdMeasure d) ≠ ⊤ :=
      eLpNorm_ne_top_of_memPhysHkEll hu (mem_multiIndexLeDeg.mpr hβ) hj
    have hmono : eLpNorm f 2 (physProdMeasure d)
        ≤ eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            iteratedFDeriv ℝ j (physMoment β u) p) 2 (physProdMeasure d) :=
      eLpNorm_mono hf hle
    have hfinf : eLpNorm f 2 (physProdMeasure d) ≠ ⊤ := ne_top_of_le_ne_top hfin hmono
    have hlef : (eLpNorm f 2 (physProdMeasure d)).toReal ≤ N :=
      (ENNReal.toReal_mono hfin hmono).trans
        (eLpNorm_le_physHkEllNorm hu (mem_multiIndexLeDeg.mpr hβ) hj)
    have hofReal : eLpNorm f 2 (physProdMeasure d) ≤ ENNReal.ofReal N := by
      rw [← ENNReal.ofReal_toReal hfinf]
      exact ENNReal.ofReal_le_ofReal hlef
    rw [lintegral_enorm_sq_eq_eLpNorm_sq f hf, ENNReal.ofReal_pow hN0]
    exact pow_le_pow_left' hofReal 2
  have hI0 : (∫⁻ p : X d × EuclideanSpace ℝ (Fin d),
        ‖CylinderFourier.velMonomial β p.2 * u p.1 p.2‖ₑ ^ 2 ∂(physProdMeasure d))
      ≤ ENNReal.ofReal (N ^ 2) := by
    refine hpiece 0 (Nat.zero_le K) _
      (contDiff_physMoment β hu.contDiff).continuous.aestronglyMeasurable fun p => ?_
    exact le_of_eq (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := physMoment β u) (x := p)).symm
  have hIx : ∀ i : Fin d, (∫⁻ p : X d × EuclideanSpace ℝ (Fin d),
        ‖iteratedPositionDeriv i n
          (fun x v => CylinderFourier.velMonomial β v * u x v) p.1 p.2‖ₑ ^ 2
        ∂(physProdMeasure d)) ≤ ENNReal.ofReal (N ^ 2) := by
    intro i
    refine hpiece n hn _
      (continuous_iteratedPositionDeriv i n hmm).aestronglyMeasurable fun p => ?_
    exact norm_iteratedPositionDeriv_le i n hmm p.1 p.2
  have hIv : ∀ i : Fin d, (∫⁻ p : X d × EuclideanSpace ℝ (Fin d),
        ‖iteratedVelocityDeriv i n
          (fun x v => CylinderFourier.velMonomial β v * u x v) p.1 p.2‖ₑ ^ 2
        ∂(physProdMeasure d)) ≤ ENNReal.ofReal (N ^ 2) := by
    intro i
    refine hpiece n hn _
      (continuous_iteratedVelocityDeriv i n hmm).aestronglyMeasurable fun p => ?_
    exact norm_iteratedVelocityDeriv_le i n hmm p.1 p.2
  -- the two multipliers
  have hfib : ∀ v : EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ((n : ℕ) : WithTop ℕ∞)
        fun x : X d => CylinderFourier.velMonomial β v * u x v :=
    fun v => hmm.comp (contDiff_id.prodMk contDiff_const)
  have hperw : ∀ v : EuclideanSpace ℝ (Fin d),
      PeriodicX2pi fun x : X d => CylinderFourier.velMonomial β v * u x v := by
    intro v m x
    have h : u (x + twoPiShift m) v = u x v := hper v m x
    simp only
    rw [h]
  have hmx : ∀ (i : Fin d) (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      physCoeff (iteratedPositionDeriv i n
          (fun x v => CylinderFourier.velMonomial β v * u x v)) k xi
        = (Complex.I * ((k i : ℝ) : ℂ)) ^ n
          * physCoeff (fun x v => CylinderFourier.velMonomial β v * u x v) k xi := by
    intro i k xi
    exact physCoeff_iteratedPositionDeriv_exactOrder i n hfib hperw
      (integrable_physMoment_of_memPhysHkEll hβ hslack hu)
      (integrable_iteratedPositionDeriv_physMoment hu hn hβ hslack i) k xi
  have hmv : ∀ (i : Fin d) (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
      physCoeff (iteratedVelocityDeriv i n
          (fun x v => CylinderFourier.velMonomial β v * u x v)) k xi
        = (Complex.I * ((xi i : ℝ) : ℂ)) ^ n
          * physCoeff (fun x v => CylinderFourier.velMonomial β v * u x v) k xi :=
    fun i k xi => physCoeff_iteratedVelocityDeriv_of_memPhysHkEll hn hu hβ hslack i k xi
  have hmain := weightedCoeffSq_physCoeff_le
    (u := fun x v => CylinderFourier.velMonomial β v * u x v) n hσn
    (physL2Data_physMoment hu hper hβ hslack)
    (fun i => physL2Data_iteratedPositionDeriv hn hu hper hβ hslack i)
    (fun i => physL2Data_iteratedVelocityDeriv hn hu hper hβ hslack i) hmx hmv
  refine hmain.trans ?_
  -- collapse the `2d + 1` pieces
  have hsumx : (∑ i : Fin d, ∫⁻ p : X d × EuclideanSpace ℝ (Fin d),
        ‖iteratedPositionDeriv i n
          (fun x v => CylinderFourier.velMonomial β v * u x v) p.1 p.2‖ₑ ^ 2
        ∂(physProdMeasure d)) ≤ (d : ℕ) • ENNReal.ofReal (N ^ 2) := by
    calc (∑ i : Fin d, ∫⁻ p : X d × EuclideanSpace ℝ (Fin d),
            ‖iteratedPositionDeriv i n
              (fun x v => CylinderFourier.velMonomial β v * u x v) p.1 p.2‖ₑ ^ 2
            ∂(physProdMeasure d))
        ≤ ∑ _i : Fin d, ENNReal.ofReal (N ^ 2) := Finset.sum_le_sum fun i _ => hIx i
      _ = (d : ℕ) • ENNReal.ofReal (N ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hsumv : (∑ i : Fin d, ∫⁻ p : X d × EuclideanSpace ℝ (Fin d),
        ‖iteratedVelocityDeriv i n
          (fun x v => CylinderFourier.velMonomial β v * u x v) p.1 p.2‖ₑ ^ 2
        ∂(physProdMeasure d)) ≤ (d : ℕ) • ENNReal.ofReal (N ^ 2) := by
    calc (∑ i : Fin d, ∫⁻ p : X d × EuclideanSpace ℝ (Fin d),
            ‖iteratedVelocityDeriv i n
              (fun x v => CylinderFourier.velMonomial β v * u x v) p.1 p.2‖ₑ ^ 2
            ∂(physProdMeasure d))
        ≤ ∑ _i : Fin d, ENNReal.ofReal (N ^ 2) := Finset.sum_le_sum fun i _ => hIv i
      _ = (d : ℕ) • ENNReal.ofReal (N ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have htotal : (∫⁻ p : X d × EuclideanSpace ℝ (Fin d),
        ‖CylinderFourier.velMonomial β p.2 * u p.1 p.2‖ₑ ^ 2 ∂(physProdMeasure d))
      + (∑ i : Fin d, ∫⁻ p : X d × EuclideanSpace ℝ (Fin d),
          ‖iteratedPositionDeriv i n
            (fun x v => CylinderFourier.velMonomial β v * u x v) p.1 p.2‖ₑ ^ 2
          ∂(physProdMeasure d))
      + (∑ i : Fin d, ∫⁻ p : X d × EuclideanSpace ℝ (Fin d),
          ‖iteratedVelocityDeriv i n
            (fun x v => CylinderFourier.velMonomial β v * u x v) p.1 p.2‖ₑ ^ 2
          ∂(physProdMeasure d))
      ≤ ENNReal.ofReal ((2 * (d : ℝ) + 1) * N ^ 2) := by
    have hstep := add_le_add (add_le_add hI0 hsumx) hsumv
    refine hstep.trans (le_of_eq ?_)
    rw [nsmul_eq_mul]
    have hring : ENNReal.ofReal (N ^ 2) + (d : ℝ≥0∞) * ENNReal.ofReal (N ^ 2)
          + (d : ℝ≥0∞) * ENNReal.ofReal (N ^ 2)
        = (1 + (d : ℝ≥0∞) + (d : ℝ≥0∞)) * ENNReal.ofReal (N ^ 2) := by ring
    rw [hring, ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg d),
      ← ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg d)]
    congr 1
    ring
  calc ENNReal.ofReal (((1 + 2 * d : ℕ) : ℝ) ^ n) * ENNReal.ofReal ((2 * Real.pi) ^ d)
        * ((∫⁻ p : X d × EuclideanSpace ℝ (Fin d),
            ‖CylinderFourier.velMonomial β p.2 * u p.1 p.2‖ₑ ^ 2 ∂(physProdMeasure d))
          + (∑ i : Fin d, ∫⁻ p : X d × EuclideanSpace ℝ (Fin d),
              ‖iteratedPositionDeriv i n
                (fun x v => CylinderFourier.velMonomial β v * u x v) p.1 p.2‖ₑ ^ 2
              ∂(physProdMeasure d))
          + ∑ i : Fin d, ∫⁻ p : X d × EuclideanSpace ℝ (Fin d),
              ‖iteratedVelocityDeriv i n
                (fun x v => CylinderFourier.velMonomial β v * u x v) p.1 p.2‖ₑ ^ 2
              ∂(physProdMeasure d))
      ≤ ENNReal.ofReal (((1 + 2 * d : ℕ) : ℝ) ^ n) * ENNReal.ofReal ((2 * Real.pi) ^ d)
          * ENNReal.ofReal ((2 * (d : ℝ) + 1) * N ^ 2) := mul_le_mul' le_rfl htotal
    _ = ENNReal.ofReal (physCoeffSizeConst d n * N ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          physCoeffSizeConst]
        congr 1
        ring

/-! ## The three class-field shapes -/

/-- **Blueprint item 19.22 — the `hfin` field.**  Finiteness, proved *before* and separately from
the size bound: a `toReal` on the infinite branch collapses to `0`, which would make the bound
vacuous rather than informative (`MATH-P15a-uniqueness-assembly`'s Blocker 1). -/
theorem weightedCoeffSq_physMomentCoeff_ne_top {K L n : ℕ} (hn : n ≤ K) {σ : ℝ}
    (hσn : σ ≤ (n : ℝ)) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i)) :
    weightedCoeffSq (sobolevWeight σ) (mixedCoeffUncurry (physMomentCoeff u β)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (weightedCoeffSq_physMomentCoeff_le hn hσn hu hper hβ hslack)

/-- The single-mode fibre of the weighted coefficient square is finite — one nonnegative summand
of the `tsum` that `Limit.weightedCoeffSq_physMomentCoeff_ne_top` bounds. -/
theorem lintegral_sq_weighted_physMomentCoeff_ne_top {K L n : ℕ} (hn : n ≤ K) {σ : ℝ}
    (hσn : σ ≤ (n : ℝ)) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i))
    (k : LatticeVec d) :
    (∫⁻ xi : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (sobolevWeight σ k xi) ^ 2 * ‖physMomentCoeff u β k xi‖ₑ ^ 2) ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (weightedCoeffSq_physMomentCoeff_ne_top hn hσn hu hper hβ hslack) ?_
  exact le_tsum (fun l : LatticeVec d => ∫⁻ xi : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (sobolevWeight σ l xi) ^ 2 * ‖physMomentCoeff u β l xi‖ₑ ^ 2) k

/-- **Blueprint item 19.21 — the `hL2` field.**

    ξ ↦ (⟨k,ξ⟩^σ ‖physMomentCoeff u β k ξ‖)²  is integrable on `ℝ^d`, at every mode `k`.

The Gevrey radius is `0`, so `sobolevGevreyWeight σ 0 0` *is* `Limit.sobolevWeight σ`
(`sobolevGevreyWeight_lam_zero`), and the statement is the single-mode fibre of the weighted
coefficient square, which the previous lemma shows finite. -/
theorem integrable_sq_weighted_physMomentCoeff {K L n : ℕ} (hn : n ≤ K) {σ : ℝ}
    (hσn : σ ≤ (n : ℝ)) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i))
    (k : LatticeVec d) :
    Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight σ 0 0 k xi * ‖physMomentCoeff u β k xi‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  have hcoeff : Continuous fun xi : EuclideanSpace ℝ (Fin d) => physMomentCoeff u β k xi :=
    continuous_physMomentCoeff_fibre hβ hslack hu k
  have hcont : Continuous fun xi : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight σ 0 0 k xi * ‖physMomentCoeff u β k xi‖) ^ 2 :=
    ((continuous_sobolevGevreyWeight σ 0 0 k).mul hcoeff.norm).pow 2
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  have hpt : ∀ xi : EuclideanSpace ℝ (Fin d),
      ‖(sobolevGevreyWeight σ 0 0 k xi * ‖physMomentCoeff u β k xi‖) ^ 2‖ₑ
        = ENNReal.ofReal (sobolevWeight σ k xi) ^ 2 * ‖physMomentCoeff u β k xi‖ₑ ^ 2 := by
    intro xi
    have hw0 : (0 : ℝ) ≤ sobolevGevreyWeight σ 0 0 k xi :=
      (sobolevGevreyWeight_pos σ 0 0 k xi).le
    have hprod : (0 : ℝ) ≤ sobolevGevreyWeight σ 0 0 k xi * ‖physMomentCoeff u β k xi‖ := by
      positivity
    rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_pow hprod,
      ENNReal.ofReal_mul hw0, ofReal_norm_eq_enorm, mul_pow]
    congr 2
    rw [sobolevGevreyWeight_lam_zero, sobolevWeight_apply]
  rw [hasFiniteIntegral_iff_enorm, lintegral_congr hpt]
  exact lt_top_iff_ne_top.mpr
    (lintegral_sq_weighted_physMomentCoeff_ne_top hn hσn hu hper hβ hslack k)

/-- **The single-moment half of blueprint item 19.23's `hbound`.**

    ‖physMomentCoeff u β‖_{H^σ_{k,ξ}} ≤ √(physCoeffSizeConst d n) · ‖u‖_{H^K_L} ,

with the constant bound before `u`.  The square root is where the `toReal` of the weighted
coefficient square becomes a norm, which is why finiteness had to come first. -/
theorem sobolevNormQ_physMomentCoeff_le {K L n : ℕ} (hn : n ≤ K) {σ : ℝ} (hσn : σ ≤ (n : ℝ))
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i)) :
    sobolevNormQ σ (mixedCoeffUncurry (physMomentCoeff u β))
      ≤ Real.sqrt (physCoeffSizeConst d n) * physHkEllNorm K L u := by
  have hN0 : (0 : ℝ) ≤ physHkEllNorm K L u := physHkEllNorm_nonneg K L u
  have hC0 : (0 : ℝ) ≤ physCoeffSizeConst d n := physCoeffSizeConst_nonneg d n
  have hle := weightedCoeffSq_physMomentCoeff_le hn hσn hu hper hβ hslack
  have htoReal : (weightedCoeffSq (sobolevWeight σ)
      (mixedCoeffUncurry (physMomentCoeff u β))).toReal
      ≤ physCoeffSizeConst d n * physHkEllNorm K L u ^ 2 := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans (le_of_eq ?_)
    exact ENNReal.toReal_ofReal (by positivity)
  rw [sobolevNormQ]
  calc Real.sqrt (weightedCoeffSq (sobolevWeight σ)
        (mixedCoeffUncurry (physMomentCoeff u β))).toReal
      ≤ Real.sqrt (physCoeffSizeConst d n * physHkEllNorm K L u ^ 2) :=
        Real.sqrt_le_sqrt htoReal
    _ = Real.sqrt (physCoeffSizeConst d n) * physHkEllNorm K L u := by
        rw [Real.sqrt_mul hC0, Real.sqrt_sq hN0]

end

end Limit

end LandauDamping
