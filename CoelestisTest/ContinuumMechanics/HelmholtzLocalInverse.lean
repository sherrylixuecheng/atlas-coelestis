import Coelestis.ContinuumMechanics.HelmholtzLocalInverse
import CoelestisTest.ContinuumMechanics.HelmholtzMaterialVorticityEuler

/-!
# FL-37 and FL-64 tests

The steady shear has a regular flow at all times. At time one, the inverse derivative
must undo the shear of the second coordinate vector into the sum of the first two.
-/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics.HelmholtzLocalInverse

open Coelestis.ContinuumMechanics
open CoelestisTest.ContinuumMechanics.HelmholtzEulerVorticity
open CoelestisTest.ContinuumMechanics.HelmholtzMaterialVorticityEuler

open scoped NNReal

local notation "R3" => (Fin 3 → ℝ)

example (a : R3) : ∃ Y : R3 → R3, ContDiffAt ℝ 2 Y (shearFlow (1, a)) ∧
    fderiv ℝ Y (shearFlow (1, a)) ![1, 1, 0] = ![0, 1, 0] := by
  obtain ⟨Y, hY, _, _, hgrad⟩ := material_flow_local_inverse shearVelocity
    (shearVelocity_contDiff.of_le (by norm_num)) shearFlow shearFlow_contDiff
    shearFlow_zero shear_flow 1 a
  refine ⟨Y, hY, ?_⟩
  have h := DFunLike.congr_fun hgrad (![0, 1, 0] : R3)
  have hshear : materialDeformation shearFlow 1 a ![0, 1, 0] = ![1, 1, 0] := by
    rw [materialDeformation, (shearFlow_hasFDerivAt (1, a)).fderiv]
    ext i
    fin_cases i <;> simp [shear_apply]
  rw [ContinuousLinearMap.comp_apply, hshear, ContinuousLinearMap.id_apply] at h
  exact h

/-- The constructed flow recovers the nonzero shear vorticity at every particle. -/
example : ∃ X : ℝ × R3 → R3, ∀ t a, ∃ Y : R3 → R3,
    fderiv ℝ Y (X (t, a)) (eulerVorticity shearVelocity (t, X (t, a))) = ![0, 0, -1] := by
  have hK (t : ℝ) (x : R3) : ‖fderiv ℝ (fun y => shearVelocity (t, y)) x‖ ≤
      (‖shear‖₊ : ℝ) := by
    have h : HasFDerivAt (fun y => shearVelocity (t, y)) shear x := by
      simpa [shearVelocity] using shear.hasFDerivAt (x := x)
    rw [h.fderiv]
    exact le_rfl
  obtain ⟨X, _, _, _, h⟩ := helmholtz_pullback_by_local_inverse shearVelocity (fun _ => 0)
    shearVelocity_contDiff contDiff_const (fun q i => by simpa using shear_euler q i)
    shear_incompressible ‖shear‖₊ hK
  refine ⟨X, fun t a => ?_⟩
  obtain ⟨Y, _, _, _, hω⟩ := h t a
  exact ⟨Y, hω.trans (shear_vorticity (0, a))⟩

end CoelestisTest.ContinuumMechanics.HelmholtzLocalInverse
