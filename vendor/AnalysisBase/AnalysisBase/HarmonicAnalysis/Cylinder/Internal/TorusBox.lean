import AnalysisBase.HarmonicAnalysis.Cylinder.Type
import AnalysisBase.Geometry.PeriodicBox
import AnalysisBase.Geometry.PeriodicBoxIntegral

/-!
# Internal bridge: the `2π`-periodic Euclidean cover ↔ `UnitAddTorus`

**Internal implementation detail.**  The public position space of the cylinder-Fourier
foundation is *always* `UnitAddTorus (Fin d)` (blueprint item 1).  This module is not an
alternative encoding: it is the one pointwise/measure bridge that lets us *compare* the
mass-1 Haar convention carried by `UnitAddTorus` with the source `.tex`'s box
`Q_d = [0, 2π)^d`, so that the `(2π)^d` normalization divergence recorded in
`AnalysisBase.HarmonicAnalysis.Cylinder.Type` is an explicit, proved scalar relation rather
than an unstated convention mismatch.

## Main declarations

* `boxToTorus : Geometry.X d → UnitAddTorus (Fin d)` — coordinatewise `x i ↦ x i / (2π)`.
* `measurable_boxToTorus`, `boxToTorus_add_twoPiShift` — measurability and `2π`-shift
  invariance (so `boxToTorus` factors exactly the `PeriodicBox.PeriodicX2pi` relation).
* `mFourier_boxToTorus` — the pullback of Mathlib's monomial `UnitAddTorus.mFourier k` is the
  source-convention mode `exp (i k · x)`.
* `sourceBox`, `boxMeasure`, `boxMeasure_univ : boxMeasure d univ = ofReal ((2π)^d)` — the
  source box and its total mass, the concrete form of the F0 divergence.
* `boxMeasure_eq_volume_restrict_periodicBox` — the reuse certificate: the half-open source
  box `(0, 2π]^d` and the closed `Geometry` box `PeriodicBoxIntegral.periodicBox d = [0, 2π]^d`
  carry the *same* restricted Lebesgue measure, so the repo has one fundamental box, not two.
* `integral_torus_eq_inv_boxVolume_smul_integral_box` — the measure bridge
  `∫_{T^d} F = ((2π)^d)⁻¹ • ∫_{Q_d} F ∘ boxToTorus`.
* `mFourierCoeff_eq_inv_boxVolume_smul_integral_box` and `mFourierCoeff_eq_boxFourierCoeff` —
  Mathlib's `UnitAddTorus.mFourierCoeff` *is* the source-normalized box coefficient
  `(2π)^{-d} ∫_{Q_d} e^{-i k · x} F(x) dx`.
* **Blueprint item 24A** (appended for the source-normalization slice):
  `map_boxToTorus_boxMeasure` — the bridge as an identity of *measures*,
  `Measure.map boxToTorus (boxMeasure d) = (2π)^d • torusMeasure d`, strictly stronger than
  the integral bridge; `boxToCylinder`, `boxCylinderMeasure`, `map_boxToCylinder` — its product
  form in the source's `Q_d × ℝⁿ` coordinates; and `lintegral_boxCylinder` — the `∫⁻` transfer
  principle every box-side statement of `SourceNormalized/` consumes.

This file must not import any weight, multiplier, PDE or domain module (blueprint import
acyclicity risk).
-/

namespace CylinderFourier.Internal.TorusBox

open MeasureTheory Geometry PeriodicBox
open scoped ENNReal CylinderFourier

variable {d : ℕ}

/-! ## The quotient map and its pointwise properties -/

/-- **Item 4.** The coordinatewise quotient map from the `2π`-periodic Euclidean cover to
Mathlib's unit additive torus: `x ↦ (x i / (2π))ᵢ`. -/
noncomputable def boxToTorus (x : X d) : UnitAddTorus (Fin d) :=
  fun i => ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem measurable_boxToTorus : Measurable (boxToTorus (d := d)) := by
  rw [measurable_pi_iff]
  intro i
  exact AddCircle.measurable_mk'.comp ((measurable_pi_apply i).div_const _)

private theorem intCast_unitAddCircle_eq_zero (m : ℤ) :
    ((m : ℝ) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨m, by simp⟩

/-- **`2π`-shift invariance.** `boxToTorus` is invariant under the lattice shifts
`PeriodicBox.twoPiShift`, i.e. it factors precisely the relation whose invariants are the
`PeriodicBox.PeriodicX2pi` functions. -/
theorem boxToTorus_add_twoPiShift (m : LatticeVec d) (x : X d) :
    boxToTorus (x + twoPiShift m) = boxToTorus x := by
  funext i
  simp only [boxToTorus, Pi.add_apply, twoPiShift]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [show (x i + 2 * Real.pi * (m i : ℝ)) / (2 * Real.pi)
      = x i / (2 * Real.pi) + (m i : ℝ) by field_simp [hpi]]
  rw [AddCircle.coe_add, intCast_unitAddCircle_eq_zero, add_zero]

/-- Every pullback along `boxToTorus` is `2π`-periodic. -/
theorem periodicX2pi_comp_boxToTorus {α : Sort*} (F : UnitAddTorus (Fin d) → α) :
    PeriodicX2pi (fun x : X d => F (boxToTorus x)) := by
  intro m x
  change F (boxToTorus (x + twoPiShift m)) = F (boxToTorus x)
  rw [boxToTorus_add_twoPiShift]

/-! ## Fourier monomials pull back to the source-convention modes -/

private theorem fourier_boxToTorus_apply (k : LatticeVec d) (x : X d) (i : Fin d) :
    AddCircle.fourier (k i) (boxToTorus x i)
      = Complex.exp (Complex.I * ((k i : ℂ) * (x i : ℂ))) := by
  change AddCircle.fourier (k i) (((x i / (2 * Real.pi) : ℝ) : UnitAddCircle)) = _
  rw [AddCircle.fourier_coe_apply]
  have h : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  congr 1
  push_cast
  field_simp

/-- **The mode pullback.** Mathlib's monomial `UnitAddTorus.mFourier k` pulls back along
`boxToTorus` to the source convention's mode `exp (i k · x)` on the `2π`-box. -/
theorem mFourier_boxToTorus (k : LatticeVec d) (x : X d) :
    UnitAddTorus.mFourier k (boxToTorus x)
      = Complex.exp (Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)) := by
  change (∏ i, AddCircle.fourier (k i) (boxToTorus x i)) = _
  rw [Finset.prod_congr rfl fun i _ => fourier_boxToTorus_apply k x i,
    ← Complex.exp_sum, ← Finset.mul_sum]
  push_cast
  ring_nf

/-! ## The source box and its measure -/

/-- The source `.tex`'s position box `Q_d`, realized as `(0, 2π]^d` (a.e. equal to the
half-open `[0, 2π)^d`, so all integrals agree). -/
noncomputable def sourceBox (d : ℕ) : Set (X d) :=
  Set.pi Set.univ fun _ => Set.Ioc (0 : ℝ) (2 * Real.pi)

theorem measurableSet_sourceBox : MeasurableSet (sourceBox d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

/-- Lebesgue measure restricted to the source box `Q_d`. -/
noncomputable def boxMeasure (d : ℕ) : Measure (X d) :=
  (volume : Measure (X d)).restrict (sourceBox d)

/-- **The F0 divergence in source coordinates.** The source box has total mass `(2π)^d`,
against total mass `1` for `CylinderFourier.torusMeasure d`. -/
theorem boxMeasure_univ (d : ℕ) :
    boxMeasure d Set.univ = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  rw [boxMeasure, Measure.restrict_apply_univ, sourceBox, volume_pi_pi]
  simp [Real.volume_Ioc, ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ 2 * Real.pi)]

/-- **The box reuse certificate.**  The half-open source box `sourceBox d = (0, 2π]^d` and the
closed `Geometry`-layer box `PeriodicBoxIntegral.periodicBox d = [0, 2π]^d` differ by the null
set `⋃ᵢ {x | xᵢ = 0}`, so the measures they restrict Lebesgue measure to are *equal*:

`boxMeasure d = volume.restrict (PeriodicBoxIntegral.periodicBox d)`.

Consequently every integral over one box — `boxIntegral` included — is literally the same number
as the corresponding integral over the other.  This is the only reason the repo may carry both
spellings: the closed one because the Fubini peel of `PeriodicBoxIntegral` slices against
`Set.Icc 0 (2π)`, the half-open one because it is the `.tex`'s `Q_d`. -/
theorem boxMeasure_eq_volume_restrict_periodicBox (d : ℕ) :
    boxMeasure d = (volume : Measure (X d)).restrict (PeriodicBoxIntegral.periodicBox d) := by
  have hsub : sourceBox d ⊆ PeriodicBoxIntegral.periodicBox d :=
    Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self
  have hsrc : (volume : Measure (X d)) (sourceBox d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
    have h := boxMeasure_univ d
    rwa [boxMeasure, Measure.restrict_apply_univ] at h
  have hbox : (volume : Measure (X d)) (PeriodicBoxIntegral.periodicBox d)
      = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
    rw [PeriodicBoxIntegral.periodicBox, volume_pi_pi]
    simp [Real.volume_Icc, ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ 2 * Real.pi)]
  have hae : sourceBox d =ᵐ[(volume : Measure (X d))] PeriodicBoxIntegral.periodicBox d := by
    rw [ae_eq_set]
    refine ⟨by rw [Set.diff_eq_empty.2 hsub, measure_empty], ?_⟩
    rw [measure_diff hsub measurableSet_sourceBox.nullMeasurableSet
      (by rw [hsrc]; exact ENNReal.ofReal_ne_top), hsrc, hbox, tsub_self]
  rw [boxMeasure, Measure.restrict_congr_set hae]

/-! ## The measure bridge -/

/-- The `(2π)`-dilation of the coordinate space, as a continuous linear map. -/
private noncomputable def dilation (d : ℕ) : (X d) →L[ℝ] (X d) :=
  (2 * Real.pi) • ContinuousLinearMap.id ℝ (X d)

private theorem boxToTorus_dilation (y : X d) :
    boxToTorus (dilation d y) = fun i => ((y i : ℝ) : UnitAddCircle) := by
  funext i
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  change (((2 * Real.pi) * y i / (2 * Real.pi) : ℝ) : UnitAddCircle) = _
  congr 1
  field_simp

private theorem abs_det_dilation (d : ℕ) :
    |ContinuousLinearMap.det (dilation d)| = (2 * Real.pi) ^ d := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  simp only [dilation, ContinuousLinearMap.det, ContinuousLinearMap.coe_smul,
    ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one]
  simp [abs_of_pos hpos, abs_pow]

/-- **The measure bridge (item 4).** An integral over the mass-1 torus equals `((2π)^d)⁻¹`
times the integral of the pullback over the source box `Q_d`.  This is the single place where
the F0 normalization constant `(2π)^d` is produced. -/
theorem integral_torus_eq_inv_boxVolume_smul_integral_box
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : UnitAddTorus (Fin d) → E) :
    ∫ t : UnitAddTorus (Fin d), F t
      = ((2 * Real.pi) ^ d)⁻¹ • ∫ x, F (boxToTorus x) ∂boxMeasure d := by
  set c : ℝ := 2 * Real.pi with hc
  have hc_pos : 0 < c := by rw [hc]; positivity
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  set unitBox : Set (X d) := {x | ∀ i : Fin d, x i ∈ Set.Ioc (0 : ℝ) 1} with hunit
  have hunit_meas : MeasurableSet unitBox := by
    rw [hunit, show {x : X d | ∀ i : Fin d, x i ∈ Set.Ioc (0 : ℝ) 1}
        = Set.pi Set.univ fun _ : Fin d => Set.Ioc (0 : ℝ) 1 by ext x; simp [Set.mem_pi]]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  -- the dilation maps the unit box onto the source box
  have himage : (fun y => dilation d y) '' unitBox = sourceBox d := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      intro i _
      have hyi := hy i
      refine ⟨mul_pos hc_pos hyi.1, ?_⟩
      simpa [dilation, hc] using mul_le_mul_of_nonneg_left hyi.2 hc_pos.le
    · intro hx
      refine ⟨fun i => x i / c, fun i => ?_, ?_⟩
      · have hxi := hx i (Set.mem_univ i)
        exact ⟨div_pos hxi.1 hc_pos, (div_le_one hc_pos).2 hxi.2⟩
      · funext i
        change c * (x i / c) = x i
        field_simp
  have hderiv : ∀ y ∈ unitBox,
      HasFDerivWithinAt (fun y => dilation d y) (dilation d) unitBox y :=
    fun y _ => (dilation d).hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn (fun y => dilation d y) unitBox := by
    intro x _ y _ hxy
    funext i
    have hi := congrFun hxy i
    simp only [dilation, ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_id',
      Pi.smul_apply, id_eq, smul_eq_mul, ← hc] at hi
    exact mul_left_cancel₀ hc_ne hi
  have hchange :=
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := (volume : Measure (X d))) (s := unitBox)
      (f := fun y => dilation d y) (f' := fun _ => dilation d)
      (g := fun x => F (boxToTorus x)) hunit_meas hderiv hinj
  rw [himage] at hchange
  -- rescale: the box integral is `c ^ d` times the unit-box integral
  have hscale : ∫ x in sourceBox d, F (boxToTorus x)
      = c ^ d • ∫ y in unitBox, F (fun i => ((y i : ℝ) : UnitAddCircle)) := by
    calc ∫ x in sourceBox d, F (boxToTorus x)
        = ∫ y in unitBox, |ContinuousLinearMap.det (dilation d)| •
            F (boxToTorus (dilation d y)) := hchange
      _ = ∫ y in unitBox, c ^ d • F (fun i => ((y i : ℝ) : UnitAddCircle)) := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards with y
          rw [abs_det_dilation, boxToTorus_dilation, hc]
      _ = c ^ d • ∫ y in unitBox, F (fun i => ((y i : ℝ) : UnitAddCircle)) :=
          MeasureTheory.integral_smul _ _
  -- Mathlib's torus/unit-box comparison
  have hpre : ∫ t : UnitAddTorus (Fin d), F t
      = ∫ y in unitBox, F (fun i => ((y i : ℝ) : UnitAddCircle)) := by
    simpa [hunit, Set.mem_Ioc] using
      UnitAddTorus.integral_preimage (d := Fin d) F (fun _ : Fin d => (0 : ℝ))
  rw [hpre, boxMeasure, hscale, inv_smul_smul₀ (pow_ne_zero d hc_ne)]

/-! ## `mFourierCoeff` is the source-normalized box coefficient -/

/-- **Item 4, coefficient form.** Mathlib's mass-1 Fourier coefficient equals `((2π)^d)⁻¹`
times the box pairing of the conjugate monomial against the pullback. -/
theorem mFourierCoeff_eq_inv_boxVolume_smul_integral_box
    (F : UnitAddTorus (Fin d) → ℂ) (k : LatticeVec d) :
    UnitAddTorus.mFourierCoeff F k
      = ((2 * Real.pi) ^ d)⁻¹ •
          ∫ x, UnitAddTorus.mFourier (-k) (boxToTorus x) * F (boxToTorus x)
            ∂boxMeasure d := by
  rw [UnitAddTorus.mFourierCoeff]
  simpa only [smul_eq_mul] using
    integral_torus_eq_inv_boxVolume_smul_integral_box
      (fun t : UnitAddTorus (Fin d) => UnitAddTorus.mFourier (-k) t • F t)

/-- **The source-normalized box coefficient, explicitly.** Mathlib's mass-1 coefficient is
exactly the `.tex`'s `(2π)^{-d} ∫_{Q_d} e^{-i k·x} F(x) dx`.  This is the identity that lets
the downstream source-normalization reconciliation (blueprint item 24) be a pure scalar
computation. -/
theorem mFourierCoeff_eq_boxFourierCoeff
    (F : UnitAddTorus (Fin d) → ℂ) (k : LatticeVec d) :
    UnitAddTorus.mFourierCoeff F k
      = ((2 * Real.pi) ^ d : ℝ)⁻¹ •
          ∫ x, Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))) * F (boxToTorus x)
            ∂boxMeasure d := by
  rw [mFourierCoeff_eq_inv_boxVolume_smul_integral_box F k]
  congr 1
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with x
  have hsum : ((∑ i, (((-k) i : ℤ) : ℝ) * x i : ℝ) : ℂ)
      = -((∑ i, ((k i : ℤ) : ℝ) * x i : ℝ) : ℂ) := by
    push_cast
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.neg_apply, Int.cast_neg]; ring
  rw [mFourier_boxToTorus, hsum, mul_neg]

/-! ## Items 24.1–24.5 — the position-mass bridge, upgraded to a measure identity

Blueprint item 24A.  The integral bridge above is upgraded to an identity of *measures*,
`Measure.map boxToTorus (boxMeasure d) = (2π)^d • torusMeasure d`.  Everything downstream
(`∫`, `∫⁻`, the product with the velocity factor, `Lp` seminorms) then follows from
`lintegral_map'`/`lintegral_smul_measure` with **no** re-run of the Jacobian/dilation argument,
which is what lets blueprint item 24 be pure scalar bookkeeping.
-/

instance instIsFiniteMeasureBoxMeasure (d : ℕ) : IsFiniteMeasure (boxMeasure d) :=
  ⟨by rw [boxMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- **Item 24.1.  The position bridge as a measure identity.**  Pushing the source box measure
forward along the quotient `boxToTorus` gives the mass-1 Haar measure scaled by the box volume
`(2π)^d`:

`Measure.map boxToTorus (boxMeasure d) = ENNReal.ofReal ((2π)^d) • torusMeasure d`.

Strictly stronger than `integral_torus_eq_inv_boxVolume_smul_integral_box` (item 4), from which
it is obtained by feeding in indicator functions.  This is the **only** form of the `(2π)^d`
position divergence that the source-normalized layer consumes. -/
theorem map_boxToTorus_boxMeasure (d : ℕ) :
    Measure.map (boxToTorus (d := d)) (boxMeasure d)
      = ENNReal.ofReal ((2 * Real.pi) ^ d) • torusMeasure d := by
  have hc : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  refine Measure.ext fun s hs => ?_
  have hpre : MeasurableSet (boxToTorus ⁻¹' s) := measurable_boxToTorus hs
  have hfun : (fun x : X d => Set.indicator s (1 : UnitAddTorus (Fin d) → ℝ) (boxToTorus x))
      = Set.indicator (boxToTorus ⁻¹' s) (1 : X d → ℝ) := by
    funext x
    by_cases hx : boxToTorus x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (by exact hx)]
      rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (by exact hx)]
  have hbridge := integral_torus_eq_inv_boxVolume_smul_integral_box
    (Set.indicator s (1 : UnitAddTorus (Fin d) → ℝ))
  rw [hfun, integral_indicator_one hs, integral_indicator_one hpre, smul_eq_mul,
    Measure.real_def, Measure.real_def] at hbridge
  rw [Measure.map_apply measurable_boxToTorus hs, Measure.smul_apply, smul_eq_mul]
  have h1 : boxMeasure d (boxToTorus ⁻¹' s) ≠ ⊤ := measure_ne_top _ _
  have h2 : ENNReal.ofReal ((2 * Real.pi) ^ d) * torusMeasure d s ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_eq_toReal_iff' h1 h2).mp ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  rw [show (volume : Measure (UnitAddTorus (Fin d))) = torusMeasure d from rfl] at hbridge
  field_simp at hbridge
  linarith [hbridge]

/-! ### The product form: the source's `Q_d × ℝⁿ` coordinates -/

/-- **Item 24.2.**  The source `.tex`'s coordinates on the cylinder: the position box `Q_d`
times the velocity space, mapped onto `Cylinder d n` by the position quotient. -/
noncomputable def boxToCylinder (d n : ℕ) :
    X d × EuclideanSpace ℝ (Fin n) → Cylinder d n :=
  fun q => (boxToTorus q.1, q.2)

theorem boxToCylinder_eq_prodMap (d n : ℕ) :
    boxToCylinder d n = Prod.map (boxToTorus (d := d)) (id : EuclideanSpace ℝ (Fin n) → _) := rfl

theorem measurable_boxToCylinder (d n : ℕ) : Measurable (boxToCylinder d n) :=
  (measurable_boxToTorus.comp measurable_fst).prodMk measurable_snd

/-- **Item 24.3.  The source-coordinate reference measure** on `Q_d × ℝⁿ`: the restricted
Lebesgue measure of the box tensored with Lebesgue measure in velocity.  This is tex B §2's
`L²_{x,v}(Q_d × ℝⁿ)` measure, of total mass `(2π)^d · ∞` (i.e. `(2π)^d` on the position leg). -/
noncomputable def boxCylinderMeasure (d n : ℕ) : Measure (X d × EuclideanSpace ℝ (Fin n)) :=
  (boxMeasure d).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))

instance instSigmaFiniteBoxCylinderMeasure (d n : ℕ) : SigmaFinite (boxCylinderMeasure d n) := by
  rw [boxCylinderMeasure]; infer_instance

/-- **Item 24.4.**  The product form of item 24.1: the source-coordinate measure pushes forward
to `(2π)^d` times the cylinder reference measure.  Only the position leg contributes a
constant; the velocity leg is untouched. -/
theorem map_boxToCylinder (d n : ℕ) :
    Measure.map (boxToCylinder d n) (boxCylinderMeasure d n)
      = ENNReal.ofReal ((2 * Real.pi) ^ d) • cylinderMeasure d n := by
  rw [boxToCylinder_eq_prodMap, boxCylinderMeasure,
    ← Measure.map_prod_map (f := boxToTorus (d := d))
      (g := (id : EuclideanSpace ℝ (Fin n) → _)) _ _ measurable_boxToTorus measurable_id,
    map_boxToTorus_boxMeasure, Measure.map_id, Measure.prod_smul_left, cylinderMeasure_eq_prod]

/-- **Item 24.5.  The transfer principle.**  Every lower Lebesgue integral in source coordinates
is `(2π)^d` times the corresponding integral against the cylinder reference measure.  Stated
with `∫⁻`, so no integrability side condition is needed; this is the single lemma every later
box-side statement of the source-normalized layer consumes. -/
theorem lintegral_boxCylinder {d n : ℕ} {g : Cylinder d n → ℝ≥0∞}
    (hg : AEMeasurable g (cylinderMeasure d n)) :
    ∫⁻ q, g (boxToCylinder d n q) ∂(boxCylinderMeasure d n)
      = ENNReal.ofReal ((2 * Real.pi) ^ d) * ∫⁻ p, g p ∂(cylinderMeasure d n) := by
  have hmap : AEMeasurable g (Measure.map (boxToCylinder d n) (boxCylinderMeasure d n)) := by
    rw [map_boxToCylinder]
    exact hg.smul_measure _
  rw [← lintegral_map' hmap (measurable_boxToCylinder d n).aemeasurable, map_boxToCylinder,
    lintegral_smul_measure, smul_eq_mul]

end CylinderFourier.Internal.TorusBox
