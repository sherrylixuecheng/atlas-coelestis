import Coelestis.QuantumFieldTheory.WeinbergWittenMasslessMeasureParent
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# QF-22 · Jacobian of the future massless spatial action

At a nonzero spatial momentum, the time component of the shell
differentiates as the radial covector. Multiplying the Lorentz matrix
by the corresponding time-row shear makes the spatial derivative its
principal minor. This minor is the time-time entry of the inverse
of the sheared determinant-one matrix and equals the ratio of
outgoing and incoming energies.
-/

set_option autoImplicit false

open Complex Matrix MatrixGroups MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)
local notation "Spin" => SL(2, ℂ)
local notation "V3" => EuclideanSpace ℝ (Fin 3)

open private spinLorentz_apply from Coelestis.QuantumFieldTheory.WeinbergWittenSpinCoverParent

private noncomputable def realSpinMatrix : Spin →* Matrix (Fin 4) (Fin 4) ℝ :=
  (Matrix.reindexRingEquiv ℝ weinbergWittenSpinIndices.symm).toMonoidHom.comp
    { toFun := fun g => (Lorentz.SL2C.toLorentzGroup g).1
      map_one' := by simp
      map_mul' := by intro g h; simp }

private theorem realSpinMatrix_apply (g : Spin) (i j : Fin 4) :
    realSpinMatrix g i j =
      (Lorentz.SL2C.toLorentzGroup g).1 (weinbergWittenSpinIndices i) (weinbergWittenSpinIndices j) :=
  rfl

private theorem realSpinMatrix_det (g : Spin) : (realSpinMatrix g).det = 1 := by
  change ((Lorentz.SL2C.toLorentzGroup g).1.submatrix weinbergWittenSpinIndices
    weinbergWittenSpinIndices).det = 1
  rw [Matrix.det_submatrix_equiv_self, Lorentz.SL2C.toLorentzGroup_det_one]

private theorem realSpinMatrix_inverse_time (g : Spin) (j : Fin 4) :
    realSpinMatrix g⁻¹ j 0 = if j = 0 then realSpinMatrix g 0 0 else -realSpinMatrix g 0 j := by
  rw [realSpinMatrix_apply, map_inv, LorentzGroup.inv_eq_dual]
  fin_cases j <;> simp [realSpinMatrix_apply, weinbergWittenSpinIndices, minkowskiMatrix.dual_apply]

private def timeShear (u : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 : Matrix (Fin 4) (Fin 4) ℝ).updateRow 0 (Fin.cases 1 u)

private theorem timeShear_det (u : Fin 3 → ℝ) : (timeShear u).det = 1 := by
  rw [Matrix.det_succ_column_zero]
  have h : (timeShear u).submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simp [Matrix.submatrix_apply, timeShear, Matrix.updateRow_ne, Matrix.one_apply]
  have hCol (i : Fin 4) : timeShear u i 0 = if i = 0 then 1 else 0 := by
    fin_cases i <;> simp [timeShear]
  simp [h, hCol]

private theorem timeShear_cancel (u : Fin 3 → ℝ) : timeShear u * timeShear (-u) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [timeShear, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  all_goals first | exact neg_add_cancel (u 0) | exact neg_add_cancel (u 1) |
    exact neg_add_cancel (u 2)

private theorem spatialMinor_apply (g : Spin) (u : Fin 3 → ℝ) (i j : Fin 3) :
    (realSpinMatrix g * timeShear u) i.succ j.succ =
      realSpinMatrix g i.succ 0 * u j + realSpinMatrix g i.succ j.succ := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [timeShear, Matrix.updateRow_self, Fin.cases_succ]
  have hSum : (∑ x : Fin 3, realSpinMatrix g i.succ x.succ *
      ((1 : Matrix (Fin 4) (Fin 4) ℝ).updateRow 0 (Fin.cases 1 u)) x.succ j.succ) =
      realSpinMatrix g i.succ j.succ := by
    simp [Matrix.updateRow_ne, Matrix.one_apply, Fin.succ_ne_zero]
  rw [hSum]

private theorem spatialMinor_det (g : Spin) (u : Fin 3 → ℝ) :
    ((realSpinMatrix g * timeShear u).submatrix Fin.succ Fin.succ).det =
      realSpinMatrix g 0 0 + ∑ j : Fin 3, realSpinMatrix g 0 j.succ * u j := by
  let M := realSpinMatrix g * timeShear u
  let N := timeShear (-u) * realSpinMatrix g⁻¹
  have hDet : M.det = 1 := by simp [M, Matrix.det_mul, timeShear_det, realSpinMatrix_det]
  have hMN : M * N = 1 := by
    change (realSpinMatrix g * timeShear u) * (timeShear (-u) * realSpinMatrix g⁻¹) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (timeShear u), timeShear_cancel, one_mul,
      ← map_mul, mul_inv_cancel, map_one]
  have hAdj : M.adjugate = N := calc
    M.adjugate = M.adjugate * (M * N) := by rw [hMN, mul_one]
    _ = N := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, hDet, one_smul, one_mul]
  have hEntry : M.adjugate 0 0 = (M.submatrix Fin.succ Fin.succ).det := by
    simp [Matrix.adjugate_fin_succ_eq_det_submatrix]
  change (M.submatrix Fin.succ Fin.succ).det = _
  rw [← hEntry, hAdj]
  change (timeShear (-u) * realSpinMatrix g⁻¹) 0 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [timeShear, realSpinMatrix_inverse_time, mul_comm]

private theorem shell_mulVec_re (g : Spin) (k : V3) (i : Fin 4) :
    ((weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell k) i).re =
      realSpinMatrix g i 0 * ‖k‖ + ∑ j : Fin 3, realSpinMatrix g i j.succ * k j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Complex.re_sum, Fin.sum_univ_succ]
  simp only [spinLorentz_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  simp only [← realSpinMatrix_apply]
  congr 1

private theorem masslessAction_apply (g : Spin) (k : V3) (i : Fin 3) :
    weinbergWittenMasslessSpatialAction g k i =
      realSpinMatrix g i.succ 0 * ‖k‖ + ∑ j : Fin 3, realSpinMatrix g i.succ j.succ * k j :=
  shell_mulVec_re g k i.succ

private theorem norm_hasDeriv (k : V3) (hk : k ≠ 0) :
    HasFDerivAt (fun x : V3 => ‖x‖) (‖k‖⁻¹ • innerSL ℝ k) k := by
  have hNorm : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have h := (hasStrictFDerivAt_norm_sq k).hasFDerivAt.sqrt (pow_ne_zero 2 hNorm.ne')
  simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
  rw [two_smul, smul_add, ← add_smul,
    show 1 / (2 * ‖k‖) + 1 / (2 * ‖k‖) = ‖k‖⁻¹ by
      field_simp [hNorm.ne'] <;> norm_num] at h
  exact h

private theorem dot_radial (k x : V3) :
    (‖k‖⁻¹ • innerSL ℝ k) x = ∑ j, (k j / ‖k‖) * x j := by
  simp only [smul_apply, innerSL_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, RCLike.conj_to_real, smul_eq_mul, Finset.mul_sum, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The determinant of the spatial derivative on the future null
shell equals the positive ratio of the outgoing and incoming energies. -/
theorem weinberg_witten_massless_spatial_jacobian
    (g : SL(2, ℂ)) (k : EuclideanSpace ℝ (Fin 3)) (hk : k ≠ 0) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (weinbergWittenMasslessSpatialAction g) L k ∧
        L.det = ‖weinbergWittenMasslessSpatialAction g k‖ / ‖k‖ := by
  let u (j : Fin 3) := k j / ‖k‖
  let J := ((realSpinMatrix g * timeShear u).submatrix Fin.succ Fin.succ)
  let D := (realSpinMatrix g).submatrix Fin.succ Fin.succ
  let d' : V3 →L[ℝ] V3 := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) D
  let j' : V3 →L[ℝ] V3 := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) J
  let c : V3 := WithLp.toLp 2 (fun i => realSpinMatrix g i.succ 0)
  have hFn : weinbergWittenMasslessSpatialAction g =
      fun x => ‖x‖ • c + d' x := by
    funext x
    apply WithLp.ofLp_injective 2
    funext i
    rw [masslessAction_apply]
    change realSpinMatrix g i.succ 0 * ‖x‖ + (D *ᵥ WithLp.ofLp x) i =
      ‖x‖ * realSpinMatrix g i.succ 0 + (D *ᵥ WithLp.ofLp x) i
    rw [mul_comm ‖x‖]
  have hDeriv := ((norm_hasDeriv k hk).smul_const c).add d'.hasFDerivAt
  have hCLM : (‖k‖⁻¹ • innerSL ℝ k).smulRight c + d' = j' := by
    ext x : 1
    apply WithLp.ofLp_injective 2
    funext i
    change ((‖k‖⁻¹ • innerSL ℝ k) x) * realSpinMatrix g i.succ 0 +
      (D *ᵥ WithLp.ofLp x) i = (J *ᵥ WithLp.ofLp x) i
    rw [dot_radial]
    simp only [J, D, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, spatialMinor_apply, u,
      add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine ⟨j', ?_, ?_⟩
  · rw [hFn, ← hCLM]
    exact hDeriv
  · change LinearMap.det ((Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) J :
        V3 →L[ℝ] V3) : V3 →ₗ[ℝ] V3) = _
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.det_toLin]
    change ((realSpinMatrix g * timeShear u).submatrix Fin.succ Fin.succ).det = _
    rw [spatialMinor_det]
    have h := (weinberg_witten_spin_preserves_future_massless_shell g k hk).2.2
    have h0 := congrArg (fun p : P => (p 0).re) h
    change ‖weinbergWittenMasslessSpatialAction g k‖ =
      ((weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell k) 0).re at h0
    rw [h0, shell_mulVec_re]
    simp only [u, div_eq_mul_inv, add_mul, Finset.sum_mul]
    rw [mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk), mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The spectral measure d³k/(2|k|) is invariant under the actual
future massless action. The Jacobian theorem is used away from zero;
the chart origin is fixed and contributes no mass. -/
theorem weinberg_witten_massless_measure_preserved (g : SL(2, ℂ)) :
    MeasurePreserving (weinbergWittenMasslessSpatialAction g)
      weinbergWittenMasslessMeasure weinbergWittenMasslessMeasure := by
  let f := weinbergWittenMasslessSpatialAction g
  have hCont : Continuous f := by
    have hFn : f = fun x => WithLp.toLp 2 (fun i : Fin 3 =>
        realSpinMatrix g i.succ 0 * ‖x‖ + ∑ j : Fin 3, realSpinMatrix g i.succ j.succ * x j) := by
      funext x
      apply WithLp.ofLp_injective 2
      funext i
      exact masslessAction_apply g x i
    rw [hFn]
    fun_prop
  have hZero (h : Spin) : weinbergWittenMasslessSpatialAction h 0 = 0 := by
    have hShell : weinbergWittenMasslessShell (0 : V3) = 0 := by
      ext j
      fin_cases j <;> simp [weinbergWittenMasslessShell]
    have hChart : weinbergWittenSpatialChart (0 : P) = 0 := by
      apply WithLp.ofLp_injective 2
      funext i
      simp [weinbergWittenSpatialChart]
    rw [weinbergWittenMasslessSpatialAction, hShell, mulVec_zero, hChart]
  have hInv (h : Spin) (x : V3) :
      weinbergWittenMasslessSpatialAction h⁻¹ (weinbergWittenMasslessSpatialAction h x) = x := by
    by_cases hx : x = 0
    · rw [hx, hZero, hZero]
    · have hShell := (weinberg_witten_spin_preserves_future_massless_shell h x hx).2.2
      change weinbergWittenSpatialChart (weinbergWittenSpinLorentz h⁻¹ *ᵥ
        weinbergWittenMasslessShell (weinbergWittenMasslessSpatialAction h x)) = x
      rw [hShell, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]
      apply WithLp.ofLp_injective 2
      funext i
      fin_cases i <;> simp [weinbergWittenSpatialChart, weinbergWittenMasslessShell]
  have hfInv : Function.LeftInverse (weinbergWittenMasslessSpatialAction g⁻¹) f := hInv g
  have hfRight : Function.RightInverse (weinbergWittenMasslessSpatialAction g⁻¹) f := by
    intro x
    simpa only [inv_inv] using hInv g⁻¹ x
  have hChange (s : Set V3) (hs : MeasurableSet s) (hAway : (0 : V3) ∉ s) :
      weinbergWittenMasslessMeasure (f '' s) = weinbergWittenMasslessMeasure s := by
    have hD (x : V3) (hx : x ∈ s) :
        HasFDerivWithinAt f (fderiv ℝ f x) s x := by
      have hx' : x ≠ 0 := fun e => hAway (e ▸ hx)
      obtain ⟨L, hL, _⟩ := weinberg_witten_massless_spatial_jacobian g x hx'
      rw [hL.fderiv]
      exact hL.hasFDerivWithinAt
    have hImage : MeasurableSet (f '' s) :=
      measurable_image_of_fderivWithin hs hD hfInv.injective.injOn
    rw [weinbergWittenMasslessMeasure, withDensity_apply _ hImage, withDensity_apply _ hs,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hD hfInv.injective.injOn]
    apply setLIntegral_congr_fun hs
    intro x hx
    have hx' : x ≠ 0 := fun e => hAway (e ▸ hx)
    have hfx' : f x ≠ 0 := (weinberg_witten_spin_preserves_future_massless_shell g x hx').2.1
    obtain ⟨L, hL, hDet⟩ := weinberg_witten_massless_spatial_jacobian g x hx'
    have hFD : fderiv ℝ f x = L := hL.fderiv
    change ENNReal.ofReal |(fderiv ℝ f x).det| *
      ENNReal.ofReal (weinbergWittenMasslessDensity (f x)) =
        ENNReal.ofReal (weinbergWittenMasslessDensity x)
    rw [hFD, hDet, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      ← ENNReal.ofReal_mul (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    congr 1
    unfold weinbergWittenMasslessDensity
    field_simp [norm_ne_zero_iff.mpr hx', norm_ne_zero_iff.mpr hfx']
    rfl
  have hNull := weinberg_witten_massless_measure_regular.2.2.2
  have hAll (s : Set V3) (hs : MeasurableSet s) :
      weinbergWittenMasslessMeasure (f '' s) = weinbergWittenMasslessMeasure s := by
    have hImageDiff : f '' (s \ {0}) = f '' s \ {0} := by
      have hf0 : f 0 = 0 := hZero g
      rw [Set.image_sdiff hfInv.injective, Set.image_singleton, hf0]
    have h := hChange (s \ {0}) (hs.diff (measurableSet_singleton 0)) (by simp)
    rwa [hImageDiff, measure_sdiff_null hNull, measure_sdiff_null hNull] at h
  refine ⟨hCont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hCont.measurable hs]
  have h := hAll (f ⁻¹' s) (hCont.measurable hs)
  rw [Set.image_preimage_eq s hfRight.surjective] at h
  exact h.symm

end Coelestis.QuantumFieldTheory
