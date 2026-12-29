import Coelestis.QuantumFieldTheory.WignerMassiveShellParent
import Coelestis.QuantumFieldTheory.WeinbergWittenMasslessJacobianParent
import Coelestis.QuantumFieldTheory.WignerPoincareStrongContinuityParent
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# QF-02 · The invariant measure of the future massive shell

The spatial derivative of the actual spin action has determinant equal to
the outgoing energy divided by the incoming energy. In the change of
variables against the weighted Euclidean measure this cancels the energy
in its density. Positive mass permits the Jacobian argument at the origin.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MatrixGroups Lorentz Lorentz.Vector Lorentz.SL2C MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "Spin" => SL(2, ℂ)

/-- Lorentz-invariant positive-energy mass-shell measure in spatial coordinates. -/
noncomputable def wignerMassiveMeasure (m : ℝ) : Measure V3 :=
  volume.withDensity fun p => ENNReal.ofReal (1 / (2 * wignerMassiveEnergy m p))

open private realSpinMatrix realSpinMatrix_apply timeShear spatialMinor_apply spatialMinor_det
  from Coelestis.QuantumFieldTheory.WeinbergWittenMasslessJacobianParent
open private massiveEnergy_sq massiveEnergy_pos
  from Coelestis.QuantumFieldTheory.WignerMassiveShellParent

private theorem massiveSpin_apply (g : Spin) (m : ℝ) (p : V3) (i : Fin 4) :
    (toLorentzGroup g • wignerMassiveMomentum m p) (weinbergWittenSpinIndices i) =
      realSpinMatrix g i 0 * wignerMassiveEnergy m p +
        ∑ j : Fin 3, realSpinMatrix g i j.succ * p j := by
  rw [Vector.smul_eq_sum]
  rw [← Equiv.sum_comp weinbergWittenSpinIndices
    (fun j => (toLorentzGroup g).1 (weinbergWittenSpinIndices i) j * wignerMassiveMomentum m p j)]
  rw [Fin.sum_univ_succ]
  rfl

private theorem massive_energy_deriv {m : ℝ} (hm : 0 < m) (p : V3) :
    HasFDerivAt (wignerMassiveEnergy m) ((wignerMassiveEnergy m p)⁻¹ • innerSL ℝ p) p := by
  have hp : 0 < m ^ 2 + ‖p‖ ^ 2 := by positivity
  have h := ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_add (m ^ 2)).sqrt hp.ne'
  change HasFDerivAt (wignerMassiveEnergy m)
    ((1 / (2 * wignerMassiveEnergy m p)) • (2 • innerSL ℝ p)) p at h
  have hFactor : 1 / (2 * wignerMassiveEnergy m p) + 1 / (2 * wignerMassiveEnergy m p) =
      (wignerMassiveEnergy m p)⁻¹ := by
    field_simp [(massiveEnergy_pos hm p).ne']
    norm_num
  rw [two_smul, _root_.smul_add, ← add_smul, hFactor] at h
  exact h

private theorem massive_radial_dot (m : ℝ) (p x : V3) :
    ((wignerMassiveEnergy m p)⁻¹ • innerSL ℝ p) x =
      ∑ j, (p j / wignerMassiveEnergy m p) * x j := by
  simp only [smul_apply, innerSL_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, RCLike.conj_to_real, smul_eq_mul, Finset.mul_sum, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem massive_spin_coefficient_continuous (i j : Fin 4) :
    Continuous (fun g : Spin => realSpinMatrix g i j) := by
  let i' := weinbergWittenSpinIndices i
  let j' := weinbergWittenSpinIndices j
  let A := (PauliMatrix.pauliSelfAdjoint' i').1
  let B := (PauliMatrix.pauliSelfAdjoint' j').1
  have h (g : Spin) : realSpinMatrix g i j =
      (Matrix.trace (A * (g.1 * B * g.1ᴴ)) / 2).re := by
    simpa only [realSpinMatrix_apply, Complex.ofReal_re] using
      congrArg Complex.re (toLorentzGroup_eq_trace g i' j')
  simp_rw [h]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  fun_prop

/-- The actual massive spin action is jointly continuous, also at rest. -/
theorem wigner_massive_spin_action_continuous (m : ℝ) :
    Continuous (fun z : Spin × V3 => wignerMassiveSpatialAction m z.1 z.2) := by
  have hE : Continuous (wignerMassiveEnergy m) := by
    unfold wignerMassiveEnergy
    fun_prop
  change Continuous (fun z : Spin × V3 => WithLp.toLp 2 (fun j : Fin 3 =>
    (toLorentzGroup z.1 • wignerMassiveMomentum m z.2) (weinbergWittenSpinIndices j.succ)))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro j
  simp_rw [massiveSpin_apply]
  have hCoeff (i j : Fin 4) : Continuous (fun z : Spin × V3 => realSpinMatrix z.1 i j) :=
    (massive_spin_coefficient_continuous i j).comp continuous_fst
  fun_prop

/-- The exact spatial Jacobian of the massive chart action is the ratio of energies. -/
theorem wigner_massive_spatial_jacobian {m : ℝ} (hm : 0 < m) (g : Spin) (p : V3) :
    ∃ L : V3 →L[ℝ] V3, HasFDerivAt (wignerMassiveSpatialAction m g) L p ∧
      L.det = wignerMassiveEnergy m (wignerMassiveSpatialAction m g p) / wignerMassiveEnergy m p := by
  let E := wignerMassiveEnergy m
  let u (j : Fin 3) := p j / E p
  let J := (realSpinMatrix g * timeShear u).submatrix Fin.succ Fin.succ
  let D := (realSpinMatrix g).submatrix Fin.succ Fin.succ
  let d' : V3 →L[ℝ] V3 := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) D
  let j' : V3 →L[ℝ] V3 := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) J
  let c : V3 := WithLp.toLp 2 (fun i => realSpinMatrix g i.succ 0)
  have hFn : wignerMassiveSpatialAction m g = fun q => E q • c + d' q := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    change (toLorentzGroup g • wignerMassiveMomentum m q) (weinbergWittenSpinIndices i.succ) =
      E q * realSpinMatrix g i.succ 0 + (D *ᵥ WithLp.ofLp q) i
    rw [massiveSpin_apply]
    rw [mul_comm (E q)]
    rfl
  have hDeriv := ((massive_energy_deriv hm p).smul_const c).add d'.hasFDerivAt
  have hCLM : ((E p)⁻¹ • innerSL ℝ p).smulRight c + d' = j' := by
    ext q : 1
    apply WithLp.ofLp_injective 2
    funext i
    change ((E p)⁻¹ • innerSL ℝ p) q * realSpinMatrix g i.succ 0 +
      (D *ᵥ WithLp.ofLp q) i = (J *ᵥ WithLp.ofLp q) i
    rw [massive_radial_dot]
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
    rw [spatialMinor_det]
    have hEq := (wigner_massive_shell_equivariance hm).2.2 g p
    have h0 := congrArg (fun P : Lorentz.Vector 3 => P (weinbergWittenSpinIndices 0)) hEq
    change wignerMassiveEnergy m (wignerMassiveSpatialAction m g p) =
      (toLorentzGroup g • wignerMassiveMomentum m p) (weinbergWittenSpinIndices 0) at h0
    rw [h0, massiveSpin_apply]
    simp only [u, E, div_eq_mul_inv, add_mul, Finset.sum_mul]
    rw [mul_assoc, mul_inv_cancel₀ (massiveEnergy_pos hm p).ne', mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

set_option maxHeartbeats 500000 in
/-- The measure with density 1/(2E) is preserved by the actual massive spin action. -/
theorem wigner_massive_measure_preserved {m : ℝ} (hm : 0 < m) (g : Spin) :
    MeasurePreserving (wignerMassiveSpatialAction m g)
      (wignerMassiveMeasure m) (wignerMassiveMeasure m) := by
  let f := wignerMassiveSpatialAction m g
  have hPair : Continuous (fun p : V3 => (g, p)) :=
    continuous_const.prodMk continuous_id
  have hComp := Continuous.comp (wigner_massive_spin_action_continuous m) hPair
  have hCont : Continuous f := hComp
  obtain ⟨action, hAction, _⟩ := wigner_massive_spin_orbit hm
  let _ : MulAction Spin V3 := action
  have hf : f = fun p : V3 => g • p := funext fun p => (hAction g p).symm
  have hInj : Function.Injective f := hf.symm ▸ (MulAction.toPerm g).injective
  have hSurj : Function.Surjective f := hf.symm ▸ (MulAction.toPerm g).surjective
  have hImage (s : Set V3) (hs : MeasurableSet s) :
      wignerMassiveMeasure m (f '' s) = wignerMassiveMeasure m s := by
    have hD (p : V3) (_ : p ∈ s) : HasFDerivWithinAt f (fderiv ℝ f p) s p := by
      obtain ⟨L, hL, _⟩ := wigner_massive_spatial_jacobian hm g p
      rw [hL.fderiv]
      exact hL.hasFDerivWithinAt
    have hs' := measurable_image_of_fderivWithin hs hD hInj.injOn
    rw [wignerMassiveMeasure, withDensity_apply _ hs', withDensity_apply _ hs,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hD hInj.injOn]
    apply setLIntegral_congr_fun hs
    intro p _
    obtain ⟨L, hL, hDet⟩ := wigner_massive_spatial_jacobian hm g p
    change ENNReal.ofReal |(fderiv ℝ f p).det| *
      ENNReal.ofReal (1 / (2 * wignerMassiveEnergy m (f p))) =
        ENNReal.ofReal (1 / (2 * wignerMassiveEnergy m p))
    have hFD : fderiv ℝ f p = L := hL.fderiv
    change L.det = wignerMassiveEnergy m (f p) / wignerMassiveEnergy m p at hDet
    rw [hFD, hDet, abs_of_nonneg (div_nonneg (massiveEnergy_pos hm _).le (massiveEnergy_pos hm _).le),
      ← ENNReal.ofReal_mul (div_nonneg (massiveEnergy_pos hm _).le (massiveEnergy_pos hm _).le)]
    congr 1
    field_simp [(massiveEnergy_pos hm p).ne', (massiveEnergy_pos hm (f p)).ne']
  refine ⟨hCont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hCont.measurable hs]
  have h := hImage (f ⁻¹' s) (hCont.measurable hs)
  rw [Set.image_preimage_eq s hSurj] at h
  exact h.symm

end Coelestis.QuantumFieldTheory
