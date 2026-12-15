import Coelestis.Bonding.ElectrostaticForce

/-! CB-15: a one-configuration Hamiltonian with one electron and two unit-charge nuclei. -/

open Filter
open scoped InnerProductSpace Topology

namespace CoelestisTest.Bonding

open Coelestis.Bonding

private noncomputable def direction : ForcePosition :=
  EuclideanSpace.basisFun (Fin 3) ℝ 0

private noncomputable def state : EuclideanSpace ℝ Unit :=
  EuclideanSpace.basisFun Unit ℝ ()

private theorem direction_norm : ‖direction‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 0

private theorem state_norm : ‖state‖ = 1 :=
  (EuclideanSpace.basisFun Unit ℝ).orthonormal.norm_eq_one ()

private theorem direction_ne_zero : direction ≠ 0 := by
  intro h
  simpa [h] using direction_norm

/-- At the origin, repulsion from the nucleus at distance one gives `-1`, and attraction
toward the electron at distance two gives `1/4`. -/
private theorem force_value :
    nuclearForceComponent 1 (fun _ : Unit => 1) (fun _ => direction)
      (fun _ : Unit => (2 : ℝ) • direction)
      (gridElectronDensity (fun (_ : Unit) (_ : Unit) => ()) state) 0 direction = -3 / 4 := by
  have hstate : state () = 1 := by
    rw [← EuclideanSpace.basisFun_inner]
    simp [state]
  have hinner : ⟪direction, direction⟫_ℝ = 1 := by simp [direction_norm]
  norm_num [nuclearForceComponent, gridElectronDensity, hstate, direction_norm, hinner,
    real_inner_smul_left, norm_smul]

private noncomputable def branchEnergy (t : ℝ) : ℝ :=
  ‖t • direction - direction‖⁻¹ - ‖t • direction - (2 : ℝ) • direction‖⁻¹

/-- The explicit one-dimensional eigenproblem realizes all hypotheses of CB-15. -/
example : HasDerivAt (fun t => -branchEnergy t) (-3 / 4) 0 := by
  rw [← force_value]
  apply electrostaticForce_hasDerivAt (K := 0) (ψ := fun _ => state) (ψ' := 0)
  case hZ => norm_num
  case hcharge => intro _; norm_num
  · exact hasDerivAt_const _ _
  · exact state_norm
  · intro a b
    simp [gridCoulombHamiltonian, inner_sub_left, inner_sub_right,
      real_inner_smul_right, real_inner_comm, mul_comm]
  · intro _
    exact Ne.symm direction_ne_zero
  · intro _
    exact Ne.symm (smul_ne_zero (by norm_num) direction_ne_zero)
  · filter_upwards with t
    have hsingle : EuclideanSpace.single () (1 : ℝ) = state := by simp [state]
    simp [gridCoulombHamiltonian, branchEnergy, hsingle, state_norm, sub_smul]

end CoelestisTest.Bonding
