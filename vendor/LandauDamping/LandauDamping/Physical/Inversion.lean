import LandauDamping.Physical.Analysis
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Inversion

/-!
# The analysis map inverts the synthesis, and conversely

`Limit.physCoeff` reads a mixed coefficient field off a physical function;
`Limit.profileReconstruction` puts one back.  This module lands the two composites, which together
say that no information is lost in either direction.  They are the pair whose absence is recorded
as `MATH-R9-reconstruction-injectivity`:

* `profileReconstruction_physCoeff` — `𝒮(𝒜 u) = u` for a physical competitor.  This is the
  statement that makes the uniqueness argument *physical*: once two competitors' coefficient
  fields agree, this recovers equality of the functions themselves.
* `physCoeff_profileReconstruction` — `𝒜(𝒮 b) = b` on the Gevrey decay class, i.e. the
  constructed solution's own coefficient field is recoverable from the function it reconstructs.

Two helpers serve the second one: `boxCoeff_fourierMode` (the box coefficient of a single position
mode is the Kronecker delta) and `boxCoeff_const_mul` (a scalar factors out of `Limit.boxCoeff`).

## Why the first one carries analytic hypotheses

`profileReconstruction_physCoeff` is stated against six explicit analytic facts rather than
against `Limit.MemPhysHkEll` directly.  That is deliberate: the two Fourier inversions it chains
(velocity, then position) each have their own hypothesis list in the landed API
(`Limit.velocitySynthesis_velocityAnalysis`, `Limit.hasSum_boxCoeff_fourierMode`), and every one
of the six is discharged from the physical class in the competitor layer, where the Cauchy-Schwarz
budget that discharges it is already being spent.  Pushing the class into this module would
duplicate that budget, not avoid it.

`profileReconstruction_physCoeff_at` is the same statement with the **three fibrewise hypotheses
asked at a single position** rather than at every position, and it is the form the competitor
layer can meet: five of the six hold at every position
(`LandauDamping/Physical/CompetitorFibre.lean`), but `Integrable (velocitySynthesis (u z))` needs
velocity decay and position localization at the same `z`, which the class supplies only almost
everywhere (`LandauDamping/Physical/CompetitorInversion.lean`,
`MATH-R10-inversion-everywhere-z`).  The `∀ z` form below is unchanged and is now a one-line
corollary of it.

## Why the second one carries `hsyn`

`Integrable (velocitySynthesis (latticeProfile b z))` does **not** follow from joint Gevrey decay:
exponential decay in the velocity frequency gives smoothness in `v` and nothing else, and decay in
`v` is *regularity in the frequency*, which `HasMixedGevreyDecay` does not assert.  The landed
`Limit.HasMixedGevreyDecay.integral_pullbackReconstruction` carries the same hypothesis for the
same reason, under the register entry `MATH-R8-velocity-integrability`; this module inherits it
rather than re-deciding it.

## Regime

Every `d`; every `z`, `v`, `k`, `η`.  No horizon, no time, no equation: both statements are
identities of Fourier transforms.

## Fidelity

Helpers; no source label.  Register entries: `MATH-R9-reconstruction-injectivity` (this module is
its discharge), `MATH-R8-velocity-integrability` (inherited by the second statement's `hsyn`).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The synthesis recovers a physical function from its analysis -/

/-- **Item 19.9 — the analysis map loses nothing.**

    profileReconstruction (physCoeff u) = u .

The proof is the two inversions in sequence and nothing else: the position series
(`hasSum_boxCoeff_fourierMode`) turns `latticeProfile (physCoeff u) z` into the velocity analysis
map of the fibre `u z`, and the velocity inversion
(`Limit.velocitySynthesis_velocityAnalysis`) turns that back into `u z`.

**This equation is what fixes `Limit.boxCoeff`'s normalization.**  It closes with no leftover
constant precisely because `boxCoeff` carries `(fourierModeNormalization d)⁻¹ · ((2π)^d)⁻¹`; had
the constant been chosen differently the identity would be off by a power of `2π`, which is why
`boxCoeff`'s docstring calls the constant derived rather than selected.

Regime: every `d`, every `z`, `v`.  The six hypotheses are the hypothesis lists of the two landed
inversions.  The three fibrewise ones are asked **at the single position `z`** and the three
frequency ones at every velocity frequency, because that is what the physical class discharges:
`Limit.ae_profileReconstruction_physCoeff_of_memPhysHkEll` supplies the fibrewise three at almost
every `z` and the frequency three at every `η`. -/
theorem profileReconstruction_physCoeff_at
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (z : X d)
    (hcontz : Continuous (u z))
    (hintz : Integrable (u z) volume)
    (hsynz : Integrable (velocitySynthesis (u z)) volume)
    (hwcont : ∀ eta : EuclideanSpace ℝ (Fin d),
      Continuous fun x : X d => velocityAnalysis (u x) eta)
    (hwper : ∀ eta : EuclideanSpace ℝ (Fin d),
      PeriodicX2pi fun x : X d => velocityAnalysis (u x) eta)
    (hwsum : ∀ eta : EuclideanSpace ℝ (Fin d),
      Summable fun k : LatticeVec d => ‖physCoeff u k eta‖)
    (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction (physCoeff u) z v = u z v := by
  have hlat : latticeProfile (physCoeff u) z = fun eta => velocityAnalysis (u z) eta := by
    funext eta
    exact (hasSum_boxCoeff_fourierMode (hwcont eta) (hwper eta) (hwsum eta) z).tsum_eq
  rw [profileReconstruction_def, hlat]
  exact velocitySynthesis_velocityAnalysis hcontz hintz hsynz v

/-- **Item 19.9 with the three fibrewise hypotheses quantified over every position.**  The
`∀ z` form of `Limit.profileReconstruction_physCoeff_at`; it is the shape the blueprint states,
and the per-fibre form above is what the competitor layer can actually discharge, because
`Integrable (velocitySynthesis (u z))` needs velocity decay *and* position localization at the
same `z` and the physical class delivers that only almost everywhere. -/
theorem profileReconstruction_physCoeff
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hcont : ∀ z : X d, Continuous (u z))
    (hint : ∀ z : X d, Integrable (u z) volume)
    (hsyn : ∀ z : X d, Integrable (velocitySynthesis (u z)) volume)
    (hwcont : ∀ eta : EuclideanSpace ℝ (Fin d),
      Continuous fun x : X d => velocityAnalysis (u x) eta)
    (hwper : ∀ eta : EuclideanSpace ℝ (Fin d),
      PeriodicX2pi fun x : X d => velocityAnalysis (u x) eta)
    (hwsum : ∀ eta : EuclideanSpace ℝ (Fin d),
      Summable fun k : LatticeVec d => ‖physCoeff u k eta‖)
    (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction (physCoeff u) z v = u z v :=
  profileReconstruction_physCoeff_at z (hcont z) (hint z) (hsyn z) hwcont hwper hwsum v

/-! ## The analysis map recovers a Gevrey coefficient field from its synthesis -/

/-- **Box orthogonality.**  The box coefficient of a single position mode is the Kronecker delta.

    boxCoeff (fourierMode l ·) k = if k = l then 1 else 0 .

Both normalizations cancel: `fourierMode` carries `(2π)^{-d/2}` and `boxCoeff` carries its
inverse, so this is Mathlib's mass-one orthonormality of `UnitAddTorus.mFourier` read through
`boxCoeff_eq_mFourierCoeff`.

Regime: every `d`, `k`, `l`. -/
theorem boxCoeff_fourierMode (k l : LatticeVec d) :
    boxCoeff (fun z : X d => fourierMode l z) k = if k = l then 1 else 0 := by
  classical
  have hortho : UnitAddTorus.mFourierCoeff
      (fun y : UnitAddTorus (Fin d) => UnitAddTorus.mFourier l y) k
        = if k = l then 1 else 0 := by
    have hinner := (orthonormal_iff_ite.mp
      (UnitAddTorus.orthonormal_mFourier (d := Fin d))) k l
    simp only [ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg,
      ← UnitAddTorus.mFourier_add] at hinner
    rw [UnitAddTorus.mFourierCoeff, ← hinner]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul, UnitAddTorus.mFourier_add, mul_comm]
  have hU : ∀ x : X d,
      ((fourierModeNormalization d : ℝ) : ℂ) * UnitAddTorus.mFourier l
          (CylinderFourier.Internal.TorusBox.boxToTorus x) = fourierMode l x := by
    intro x
    rw [CylinderFourier.Internal.TorusBox.mFourier_boxToTorus l x, fourierMode_def,
      mixedIntRealDot_def]
  rw [boxCoeff_eq_mFourierCoeff (fun z : X d => fourierMode l z)
      (fun y : UnitAddTorus (Fin d) =>
        ((fourierModeNormalization d : ℝ) : ℂ) * UnitAddTorus.mFourier l y) hU k,
    mFourierCoeff_const_mul, ← mul_assoc,
    inv_mul_cancel₀ (fourierModeNormalization_ne_zero_complex d), one_mul, hortho]

/-- **A scalar comes out of the position analysis map.**  `boxCoeff` is a Bochner integral
against a fixed character, so a constant factor of the integrand factors out unconditionally —
at the junk value too, both sides being `0` when the integrand is not integrable.

Regime: every `d`, `c`, `u`, `k`. -/
theorem boxCoeff_const_mul (c : ℂ) (u : X d → ℂ) (k : LatticeVec d) :
    boxCoeff (fun x : X d => c * u x) k = c * boxCoeff u k := by
  have hmul : (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
        c * u x * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))))
      = c * ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          u x * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))) := by
    have hassoc : (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          c * u x * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))))
        = ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
            c * (u x * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    rw [hassoc]
    exact integral_const_mul c _
  rw [boxCoeff_def, boxCoeff_def, hmul]
  ring

/-- **Item 19.10 — the synthesis loses nothing on the Gevrey class.**

    physCoeff (profileReconstruction b) = b ,   whenever `b` has mixed Gevrey decay.

This is the declaration `MATH-R9-reconstruction-injectivity`'s trigger asks for: an explicit
analysis map from a classical solution back to its coefficient field, proved inverse to
`Limit.profileReconstruction`.

Regime: every `d`, every `k`, `η`; `b` with joint Gevrey decay and velocity-integrable inverted
fibres (`hsyn`, see the module docstring). -/
theorem physCoeff_profileReconstruction {b : MixedCoeffField d d} {C lam s : ℝ}
    (h : HasMixedGevreyDecay b C lam s)
    (hsyn : ∀ z : X d, Integrable (velocitySynthesis (latticeProfile b z)) volume)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCoeff (profileReconstruction b) k eta = b k eta := by
  classical
  -- The box carries finite Lebesgue mass `(2π)^d`, so constants are integrable on it.
  have hmassQ : (volume : Measure (X d)) (CylinderFourier.Internal.TorusBox.sourceBox d)
      = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
    have hb := CylinderFourier.Internal.TorusBox.boxMeasure_univ d
    rwa [CylinderFourier.Internal.TorusBox.boxMeasure, Measure.restrict_apply_univ] at hb
  haveI : IsFiniteMeasure ((volume : Measure (X d)).restrict
      (CylinderFourier.Internal.TorusBox.sourceBox d)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, hmassQ]
    exact ENNReal.ofReal_lt_top
  -- Step 1: the velocity inversion at every fibre.
  have hvel : ∀ z : X d, velocityAnalysis (profileReconstruction b z) eta
      = latticeProfile b z eta := fun z =>
    velocityAnalysis_velocitySynthesis (h.continuous_latticeProfile_freq z)
      (h.integrable_latticeProfile z) (hsyn z) eta
  -- Step 2: unfolding the analysis map leaves the position coefficient of the lattice profile.
  have hstep : physCoeff (profileReconstruction b) k eta
      = boxCoeff (fun z : X d => latticeProfile b z eta) k := by
    rw [physCoeff_apply]
    congr 1
    funext z
    exact hvel z
  -- Step 3: the position character is unimodular, so each lattice term is bounded on the box.
  have hchar : ∀ x : X d,
      ‖Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))‖ = 1 := by
    intro x
    rw [Complex.norm_exp]
    simp
  have hcontchar : Continuous fun x : X d =>
      Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))) := by
    fun_prop
  have hnormF : ∀ (l : LatticeVec d) (x : X d),
      ‖b l eta * fourierMode l x
          * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))‖
        = ‖b l eta‖ * fourierModeNormalization d := by
    intro l x
    rw [norm_mul, norm_mul, norm_fourierMode, hchar x, mul_one]
  have hFcont : ∀ l : LatticeVec d, Continuous fun x : X d =>
      b l eta * fourierMode l x
        * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))) :=
    fun l => (continuous_const.mul (fourierMode_contDiff l).continuous).mul hcontchar
  have hFint : ∀ l : LatticeVec d, Integrable (fun x : X d =>
      b l eta * fourierMode l x
        * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))))
      ((volume : Measure (X d)).restrict
        (CylinderFourier.Internal.TorusBox.sourceBox d)) := by
    intro l
    refine Integrable.mono' (integrable_const (‖b l eta‖ * fourierModeNormalization d))
      (hFcont l).aestronglyMeasurable ?_
    filter_upwards with x
    exact le_of_eq (hnormF l x)
  have hIntNorm : ∀ l : LatticeVec d,
      (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
        ‖b l eta * fourierMode l x
          * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))‖)
        = (2 * Real.pi) ^ d * (‖b l eta‖ * fourierModeNormalization d) := by
    intro l
    have hreal : (volume : Measure (X d)).real
        (CylinderFourier.Internal.TorusBox.sourceBox d) = (2 * Real.pi) ^ d := by
      rw [measureReal_def, hmassQ, ENNReal.toReal_ofReal (by positivity)]
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x => hnormF l x),
      integral_const, measureReal_restrict_apply_univ, hreal, smul_eq_mul]
  -- The Gevrey majorant dominates the box integrals of the termwise norms.
  have hsum : Summable fun l : LatticeVec d =>
      ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
        ‖b l eta * fourierMode l x
          * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))‖ := by
    have hmaj : Summable fun l : LatticeVec d =>
        (2 * Real.pi) ^ d * latticeTermBound C lam s d l :=
      h.summable_latticeTermBound.mul_left _
    have hbox : (0 : ℝ) ≤ (2 * Real.pi) ^ d := by positivity
    refine Summable.of_nonneg_of_le (fun l => ?_) (fun l => ?_) hmaj
    · rw [hIntNorm l]
      exact mul_nonneg hbox
        (mul_nonneg (norm_nonneg _) (fourierModeNormalization_nonneg d))
    · rw [hIntNorm l]
      have hle := h.norm_latticeTerm_le (0 : X d) eta l
      rw [norm_mul, norm_fourierMode] at hle
      exact mul_le_mul_of_nonneg_left hle hbox
  -- The interchange of the box integral with the lattice series.
  have hswap : (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
        latticeProfile b x eta
          * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))))
      = ∑' l : LatticeVec d, ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          b l eta * fourierMode l x
            * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))) := by
    rw [integral_tsum_of_summable_integral_norm hFint hsum]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [latticeProfile_def]
    rw [← tsum_mul_right]
  -- Each term is the box coefficient of a single mode: the Kronecker delta.
  have hterm : ∀ l : LatticeVec d,
      ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
        (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          b l eta * fourierMode l x
            * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))))
        = b l eta * (if k = l then 1 else 0) := by
    intro l
    have hdef := boxCoeff_def (fun x : X d => b l eta * fourierMode l x) k
    rw [boxCoeff_const_mul, boxCoeff_fourierMode] at hdef
    exact hdef.symm
  rw [hstep, boxCoeff_def, hswap, ← tsum_mul_left, tsum_congr hterm,
    tsum_eq_single k (fun l hl => by rw [if_neg (Ne.symm hl), mul_zero]), if_pos rfl, mul_one]

end

end Limit

end LandauDamping
