import AnalysisBase.Geometry.PeriodicBoxTranslation
import LandauDamping.Physical.Analysis
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Density

/-!
# The box: integrability, reflected translation, and the lattice character

Two blocks that `LandauDamping/Physical/Field.lean` used to carry and that have no convolution
content of their own, split out under `HYG-R10-physical-consolidation` item (4) before that file
crossed the size cap:

* **integrability on the box is free for continuous periodic data** — periodicity gives
  boundedness (`Limit.exists_norm_bound_of_continuous_periodic`) and the box has finite measure
  `(2π)^d`, so every integrability side condition of the convolution layer discharges through
  `integrable_restrict_of_continuous_periodic`;
* **the reflected translation `y ↦ x − y` preserves the box integral of a periodic function**
  (`setIntegral_sourceBox_sub_eq_of_periodic`), with its pure-translation companion — this is what
  the substitution `w = x − y` in a torus convolution costs, and the only place a *reflected*
  translation is spent;
* **the lattice character's algebra**: `2π`-periodicity, additivity in the *position*
  (`latticeChar_add`, in `PhysicalPDE/Modulation.lean`, is additivity in the *mode*), the zero
  mode, the inverse mode, and the identification of `latticeChar (−k)` with the conjugate
  exponential that `Limit.boxCoeff` integrates against.

`setIntegral_mul_latticeChar_neg` is where those two blocks meet: `Limit.boxCoeff` read backwards,
as a raw box integral against `e^{-i⟪k,·⟫}`.

## Regime

Every `d`.  No `hd : 1 ≤ d` is needed anywhere: at `d = 0` the box is a point of measure `1` and
every statement is a triviality that still holds.  No decay, smallness or Gevrey hypothesis
appears.

## Fidelity

Helpers throughout; no source `label:`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## Integrability on the box is free for continuous periodic data -/

/-- The source box has finite Lebesgue measure `(2π)^d`.

Regime: every `d`. -/
theorem volume_sourceBox_ne_top (d : ℕ) :
    (volume : Measure (X d)) (CylinderFourier.Internal.TorusBox.sourceBox d) ≠ ⊤ := by
  have h := CylinderFourier.Internal.TorusBox.boxMeasure_univ d
  rw [CylinderFourier.Internal.TorusBox.boxMeasure, Measure.restrict_apply_univ] at h
  rw [h]
  exact ENNReal.ofReal_ne_top

/-- The half-open source box `(0, 2π]^d` and the closed `Geometry`-layer box `[0, 2π]^d` restrict
Lebesgue measure to the *same* measure, so every integral over one is literally the integral over
the other.  This is
`CylinderFourier.Internal.TorusBox.boxMeasure_eq_volume_restrict_periodicBox` with `boxMeasure`
unfolded, named once so the conversion is a single rewrite downstream.

Regime: every `d`. -/
theorem restrict_sourceBox_eq_restrict_periodicBox (d : ℕ) :
    (volume : Measure (X d)).restrict (CylinderFourier.Internal.TorusBox.sourceBox d)
      = (volume : Measure (X d)).restrict (PeriodicBoxIntegral.periodicBox d) :=
  CylinderFourier.Internal.TorusBox.boxMeasure_eq_volume_restrict_periodicBox d

/-- The closed fundamental box `[0, 2π]^d` has finite Lebesgue measure, being a null-set
modification of the source box.

Regime: every `d`. -/
theorem volume_periodicBox_ne_top (d : ℕ) :
    (volume : Measure (X d)) (PeriodicBoxIntegral.periodicBox d) ≠ ⊤ := by
  have h := congrArg (fun μ : Measure (X d) => μ Set.univ)
    (restrict_sourceBox_eq_restrict_periodicBox d)
  simp only [Measure.restrict_apply_univ] at h
  rw [← h]
  exact volume_sourceBox_ne_top d

/-- A continuous `2π`-periodic function is integrable over any finite-measure set: periodicity
makes it bounded (`Limit.exists_norm_bound_of_continuous_periodic`), and a bounded measurable
function on a finite measure space is integrable.

Regime: every `d`, every continuous periodic `f`, every set of finite Lebesgue measure. -/
theorem integrable_restrict_of_continuous_periodic {f : X d → ℂ} (hc : Continuous f)
    (hp : PeriodicX2pi f) {s : Set (X d)} (hs : (volume : Measure (X d)) s ≠ ⊤) :
    Integrable f ((volume : Measure (X d)).restrict s) := by
  obtain ⟨C, _, hC⟩ := exists_norm_bound_of_continuous_periodic hc hp
  have hfin : ((volume : Measure (X d)).restrict s) Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hs
  haveI : IsFiniteMeasure ((volume : Measure (X d)).restrict s) := ⟨hfin⟩
  exact Integrable.of_bound hc.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-! ## Reflection–translation invariance of the box integral -/

/-- **The reflected translation `y ↦ x − y` preserves the box integral of a periodic function.**

This is the one nontrivial measure-theoretic input of the module, and it is what the substitution
`w = x − y` in the convolution costs.  The map `y ↦ x − y` is measure preserving and carries the
closed box `[0, 2π]^d` onto the real-translated box `x − [0, 2π]^d`, over which
`PeriodicBoxIntegral.realTranslatedBoxIntegral_eq_boxIntegral_of_periodic` returns the base box
integral.  The half-open `sourceBox` and the closed `periodicBox` differ by a null set
(`CylinderFourier.Internal.TorusBox.boxMeasure_eq_volume_restrict_periodicBox`).

Regime: every `d`, every continuous `2π`-periodic `f`, every `x`. -/
theorem setIntegral_sourceBox_sub_eq_of_periodic {f : X d → ℂ} (hc : Continuous f)
    (hp : PeriodicX2pi f) (x : X d) :
    (∫ y in CylinderFourier.Internal.TorusBox.sourceBox d, f (x - y))
      = ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d, f y := by
  classical
  set a : X d := fun i => x i - 2 * Real.pi with ha
  have hmeas := restrict_sourceBox_eq_restrict_periodicBox d
  have hvolbox := volume_periodicBox_ne_top d
  -- the translated box, and its (equal) measure
  have hpre : PeriodicBoxIntegral.realTranslatedPeriodicBox a
      = (fun z : X d => z - a) ⁻¹' PeriodicBoxIntegral.periodicBox d := rfl
  have hmpsub : MeasurePreserving (fun z : X d => z - a) volume volume :=
    measurePreserving_sub_right volume a
  have hvoltrans : (volume : Measure (X d))
      (PeriodicBoxIntegral.realTranslatedPeriodicBox a) ≠ ⊤ := by
    rw [hpre, hmpsub.measure_preimage
      PeriodicBoxIntegral.measurableSet_periodicBox.nullMeasurableSet]
    exact hvolbox
  -- integrability, free from continuity + periodicity
  have hfa : Continuous fun z : X d => f (z + a) := hc.comp (continuous_id.add continuous_const)
  have hfaper : PeriodicX2pi fun z : X d => f (z + a) := by
    intro m z
    change f (z + twoPiShift m + a) = f (z + a)
    have hz : z + twoPiShift m + a = z + a + twoPiShift m := by abel
    rw [hz, hp m (z + a)]
  have hint : Integrable f ((volume : Measure (X d)).restrict
      (PeriodicBoxIntegral.periodicBox d)) :=
    integrable_restrict_of_continuous_periodic hc hp hvolbox
  have htrans : Integrable f ((volume : Measure (X d)).restrict
      (PeriodicBoxIntegral.realTranslatedPeriodicBox a)) :=
    integrable_restrict_of_continuous_periodic hc hp hvoltrans
  have haint : Integrable (fun z : X d => f (z + a)) ((volume : Measure (X d)).restrict
      (PeriodicBoxIntegral.periodicBox d)) :=
    integrable_restrict_of_continuous_periodic hfa hfaper hvolbox
  -- the reflected translation `y ↦ x - y` carries the closed box onto the translated box
  have hset : (fun y : X d => x - y) ⁻¹' PeriodicBoxIntegral.realTranslatedPeriodicBox a
      = PeriodicBoxIntegral.periodicBox d := by
    ext y
    simp only [Set.mem_preimage, PeriodicBoxIntegral.mem_realTranslatedPeriodicBox,
      PeriodicBoxIntegral.periodicBox, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_Icc, ha]
    constructor
    · intro h i
      have hi := h i
      simp only [Pi.sub_apply] at hi
      constructor <;> linarith [hi.1, hi.2]
    · intro h i
      have hi := h i
      simp only [Pi.sub_apply]
      constructor <;> linarith [hi.1, hi.2]
  have hmp : MeasurePreserving (fun y : X d => x - y) volume volume :=
    Measure.measurePreserving_sub_left volume x
  have hemb : MeasurableEmbedding fun y : X d => x - y :=
    (MeasurableEquiv.subLeft x).measurableEmbedding
  have hkey := hmp.setIntegral_preimage_emb hemb f
    (PeriodicBoxIntegral.realTranslatedPeriodicBox a)
  rw [hset] at hkey
  have hfinal : PeriodicBoxIntegral.realTranslatedBoxIntegral a f
      = PeriodicBoxIntegral.boxIntegral f :=
    PeriodicBoxIntegral.realTranslatedBoxIntegral_eq_boxIntegral_of_periodic hp htrans hint haint
  rw [hmeas]
  exact hkey.trans hfinal

/-- **Translation invariance of the box integral**, in the orientation the Fubini step of
`Limit.boxCoeff_torusConv` consumes: for a continuous `2π`-periodic `f`, integrating the shifted
`f (· − y)` over the box returns the unshifted box integral.

Regime: every `d`, every continuous `2π`-periodic `f`, every shift `y`. -/
theorem setIntegral_sourceBox_sub_shift_eq_of_periodic {f : X d → ℂ} (hc : Continuous f)
    (hp : PeriodicX2pi f) (y : X d) :
    (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d, f (x - y))
      = ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d, f x := by
  have hvolbox := volume_periodicBox_ne_top d
  have hfsub : Continuous fun z : X d => f (z - y) :=
    hc.comp (continuous_id.sub continuous_const)
  have hfsubper : PeriodicX2pi fun z : X d => f (z - y) := by
    intro m z
    change f (z + twoPiShift m - y) = f (z - y)
    have hz : z + twoPiShift m - y = z - y + twoPiShift m := by abel
    rw [hz, hp m (z - y)]
  have hint : Integrable f ((volume : Measure (X d)).restrict
      (PeriodicBoxIntegral.periodicBox d)) :=
    integrable_restrict_of_continuous_periodic hc hp hvolbox
  have hsub : Integrable (fun z : X d => f (z - y)) ((volume : Measure (X d)).restrict
      (PeriodicBoxIntegral.periodicBox d)) :=
    integrable_restrict_of_continuous_periodic hfsub hfsubper hvolbox
  rw [restrict_sourceBox_eq_restrict_periodicBox d]
  exact PeriodicBoxIntegral.periodicBoxIntegral_sub_realShift_eq hp hint hsub

/-! ## The lattice character: periodicity, position additivity, the conjugate mode -/

/-- The lattice pairing against a `2π`-lattice shift is `2π` times an integer.

Regime: every `d`, `l`, `m`, `z`. -/
theorem mixedIntRealDot_add_twoPiShift (l m : LatticeVec d) (z : X d) :
    mixedIntRealDot l (z + twoPiShift m)
      = mixedIntRealDot l z + 2 * Real.pi * ((∑ i, l i * m i : ℤ) : ℝ) := by
  simp only [mixedIntRealDot_def, twoPiShift, Pi.add_apply]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The lattice character is `2π`-periodic.**  The shift contributes `e^{2πi n} = 1`.

Regime: every `d`, every mode `l`. -/
theorem periodicX2pi_latticeChar (l : LatticeVec d) : PeriodicX2pi (latticeChar l) := by
  intro m z
  have hexp : Complex.exp (Complex.I *
      ((2 * Real.pi * ((∑ i, l i * m i : ℤ) : ℝ) : ℝ) : ℂ)) = 1 := by
    have hrw : (Complex.I * ((2 * Real.pi * ((∑ i, l i * m i : ℤ) : ℝ) : ℝ) : ℂ))
        = ((∑ i, l i * m i : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hrw, Complex.exp_int_mul_two_pi_mul_I]
  rw [latticeChar_def, latticeChar_def, mixedIntRealDot_add_twoPiShift l m z]
  push_cast
  rw [mul_add, Complex.exp_add]
  push_cast at hexp
  rw [hexp, mul_one]

/-- The character is additive in the **position** (as well as, by `Limit.latticeChar_add`, in the
mode).

Regime: every `d`, `l`, `a`, `b`. -/
theorem latticeChar_add_right (l : LatticeVec d) (a b : X d) :
    latticeChar l (a + b) = latticeChar l a * latticeChar l b := by
  rw [latticeChar_def, latticeChar_def, latticeChar_def, ← Complex.exp_add, ← mul_add]
  congr 2
  simp only [mixedIntRealDot_def, Pi.add_apply]
  push_cast
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The zero mode is the constant character `1`. -/
@[simp] theorem latticeChar_zero (z : X d) : latticeChar (0 : LatticeVec d) z = 1 := by
  rw [latticeChar_def]
  have : mixedIntRealDot (0 : LatticeVec d) z = 0 := by
    simp [mixedIntRealDot_def]
  rw [this]
  simp

/-- The opposite mode is the multiplicative inverse of the character, pointwise. -/
theorem latticeChar_mul_neg (l : LatticeVec d) (z : X d) :
    latticeChar l z * latticeChar (-l) z = 1 := by
  rw [← latticeChar_add, add_neg_cancel, latticeChar_zero]

/-- **The conjugate character in `boxCoeff`'s own integrand shape.**  `latticeChar (-l)` is
`e^{-i⟪l,·⟫}`, which is exactly the exponential `Limit.boxCoeff` integrates against.

Regime: every `d`, `l`, `w`. -/
theorem latticeChar_neg_eq (l : LatticeVec d) (w : X d) :
    latticeChar (-l) w = Complex.exp (-(Complex.I * ((∑ i, (l i : ℝ) * w i : ℝ) : ℂ))) := by
  have hdot : mixedIntRealDot (-l) w = -(∑ i, (l i : ℝ) * w i) := by
    simp only [mixedIntRealDot_def, Pi.neg_apply]
    push_cast
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [latticeChar_def, hdot]
  push_cast
  ring_nf

/-- **`Limit.boxCoeff` read backwards.**  The raw box integral of `u` against the conjugate
character `e^{-i⟪k,·⟫}` is `ν_d (2π)^d` times `boxCoeff u k`.  Unconditional: both sides are the
same Bochner integral up to a nonzero scalar, so the identity holds at the junk value too.

Regime: every `d`, `u`, `k`. -/
theorem setIntegral_mul_latticeChar_neg (u : X d → ℂ) (k : LatticeVec d) :
    (∫ w in CylinderFourier.Internal.TorusBox.sourceBox d, u w * latticeChar (-k) w)
      = ((fourierModeNormalization d : ℝ) : ℂ) * (((2 * Real.pi) ^ d : ℝ) : ℂ)
          * boxCoeff u k := by
  have hnu : ((fourierModeNormalization d : ℝ) : ℂ) ≠ 0 :=
    fourierModeNormalization_ne_zero_complex d
  have hvol : (((2 * Real.pi) ^ d : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
    exact_mod_cast hpos.ne'
  have hcong : (∫ w in CylinderFourier.Internal.TorusBox.sourceBox d, u w * latticeChar (-k) w)
      = ∫ w in CylinderFourier.Internal.TorusBox.sourceBox d,
          u w * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * w i : ℝ) : ℂ))) :=
    integral_congr_ae (Filter.Eventually.of_forall fun w => by
      change u w * latticeChar (-k) w
        = u w * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * w i : ℝ) : ℂ)))
      rw [latticeChar_neg_eq])
  rw [boxCoeff_def, hcong]
  field_simp

end

end Limit

end LandauDamping
