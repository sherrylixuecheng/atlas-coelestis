import Coelestis.QuantumFieldTheory.WeinbergWittenOperatorForward

/-! QF-22 · Trivial axial action on a helicity-zero state and a nonzero
forward generator matrix element on the same normalized state. -/
set_option autoImplicit false
open scoped InnerProductSpace
namespace Coelestis.QuantumFieldTheory


example (θ : ℝ) :
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ) 1 = axialRotationPhase 0 (θ / 2) • (1 : ℂ) := by
  simp [axialRotationPhase]

/-- Known answer: the weight of the circular index list `(+, -, +)` is `1 - 1 + 1 = 1`. -/
example : axialTensorWeight (![2, 3, 2] : Fin 3 → Fin 4) = 1 := by
  simp [axialTensorWeight, Fin.sum_univ_three]

/-- Known answer: the helicity-one phase at angle `π` is `-1`. -/
example : axialRotationPhase 1 Real.pi = -1 := by
  simp [axialRotationPhase, Complex.exp_pi_mul_I]

/-- A rank-one operator: twice the time component of its vector slot, acting as a scalar.
This models the charge density `J⁰` of a conserved current. -/
private noncomputable def chargeOperator :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 => Fin 4 → ℂ) (ℂ →ₗ[ℂ] ℂ) :=
  MultilinearMap.ofSubsingleton (σ := RingHom.id ℂ) (N := Fin 4 → ℂ) (N' := ℂ →ₗ[ℂ] ℂ)
    (i := (0 : Fin 1))
    ((LinearMap.proj 0 : (Fin 4 → ℂ) →ₗ[ℂ] ℂ).smulRight ((2 : ℂ) • LinearMap.id))

private theorem chargeOperator_apply (v : Fin 1 → Fin 4 → ℂ) (x : ℂ) :
    chargeOperator v x = 2 * (v 0 0 * x) := by
  simp [chargeOperator, LinearMap.smulRight_apply]
  ring

/-- Witness for `weinberg_witten_operator_forward_generator`: a helicity-zero state on `H = ℂ`
with trivial axial action, the rank-one charge operator, and the charge generator `G = 2` with
nonzero eigenvalue `2` on the normalized state `u = 1`. The forward matrix element of the time
component is exactly `⟪u, G u⟫ = 2`. -/
example : |(0 : ℤ)| ≤ ((1 : ℕ) : ℤ) :=
  weinberg_witten_operator_forward_generator (H := ℂ) (r := 1) 0 (fun _ => chargeOperator)
    (fun _ _ => LinearMap.id) (fun _ => 1) (fun _ => 1)
    (fun _ _ _ _ => rfl)
    (fun _ θ => by simp [axialRotationPhase])
    (fun _ θ => by simp [axialRotationPhase])
    (fun _ θ v x => by
      simp only [LinearMap.id_apply, chargeOperator_apply]
      simp [axialPhysicalRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
    (fun _ => LinearMap.proj (fun _ => 0))
    ((2 : ℂ) • LinearMap.id) 1 2 (by simp) (by simp) (by norm_num)
    (tendsto_const_nhds.congr fun n => by
      simp [chargeOperator_apply, axialCircularVector])

end Coelestis.QuantumFieldTheory
