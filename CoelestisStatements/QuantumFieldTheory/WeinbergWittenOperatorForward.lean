import CoelestisStatements.QuantumFieldTheory.WeinbergWittenHelicityCovariance

/-!
# QF-22 · Axial operator covariance and the forward generator matrix element

A multilinear tensor operator transforms under the actual axial rotation in
each of its slots. Evaluate its conjugation law between two helicity
eigenstates, use unitarity, and obtain the doubled-helicity component law.
If a linear contraction of the transported matrix element tends to a forward
generator matrix element on a normalized eigenstate, the generator eigenvalue
is the limit. Nonzero eigenvalue then imposes the helicity bound.
The one-particle transformation laws, frame transport, and identification
of the forward limit with the generator are explicit inputs.
-/

set_option autoImplicit false
open Complex Matrix Filter
open scoped ComplexConjugate InnerProductSpace Topology
namespace Coelestis.QuantumFieldTheory

/-- Evaluate the axial conjugation law of a multilinear operator on actual
circular polarizations and opposite-momentum helicity eigenstates. -/
theorem axial_operator_matrix_element_covariance
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ}
    (m : ℤ) (O : MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => Fin 4 → ℂ) (H →ₗ[ℂ] H))
    (U : ℝ → H →ₗ[ℂ] H) (p q : H)
    (hUnitary : ∀ θ x y, ⟪U θ x, U θ y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hp : ∀ θ, U θ p = axialRotationPhase m (θ / 2) • p)
    (hq : ∀ θ, U θ q = axialRotationPhase m (-θ / 2) • q)
    (hOp : ∀ θ (v : Fin r → Fin 4 → ℂ) x,
      O v (U θ x) = U θ (O (fun j => axialPhysicalRotation θ *ᵥ v j) x))
    (θ : ℝ) (a : Fin r → Fin 4) :
    let M := ⟪q, O (fun j => axialCircularVector (a j)) p⟫_ℂ
    axialRotationPhase m θ * M = axialRotationPhase (axialTensorWeight a) θ * M := by
  let v := fun j => axialCircularVector (a j)
  let c : Fin r → ℂ := fun j =>
    axialRotationPhase (if a j = 2 then 1 else if a j = 3 then -1 else 0) θ
  have hRot : (fun j => axialPhysicalRotation θ *ᵥ v j) = fun j => c j • v j := by
    funext j
    exact axial_physical_rotation_character θ (a j)
  have hSlots : O (fun j => axialPhysicalRotation θ *ᵥ v j) =
      axialRotationPhase (axialTensorWeight a) θ • O v := by
    rw [hRot, O.map_smul_univ c v]
    simp only [RingHom.id_apply]
    exact congrArg (fun d : ℂ => d • O v) (axial_tensor_character_product a θ)
  change axialRotationPhase m θ * ⟪q, O v p⟫_ℂ =
    axialRotationPhase (axialTensorWeight a) θ * ⟪q, O v p⟫_ℂ
  calc
    _ = ⟪U θ q, O v (U θ p)⟫_ℂ := by
      rw [hp, hq, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
      rw [axial_back_to_back_bra_ket_phase]
    _ = ⟪q, O (fun j => axialPhysicalRotation θ *ᵥ v j) p⟫_ℂ := by
      rw [hOp, hUnitary]
    _ = _ := by
      rw [hSlots, LinearMap.smul_apply, inner_smul_right]

/-- A nonzero generator eigenvalue in the forward limit of an operator
matrix element implies the Weinberg–Witten tensor-rank helicity bound. -/
theorem weinberg_witten_operator_forward_generator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ}
    (m : ℤ) (O : ℕ → MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => Fin 4 → ℂ) (H →ₗ[ℂ] H))
    (U : ℕ → ℝ → H →ₗ[ℂ] H) (p q : ℕ → H)
    (hUnitary : ∀ n θ x y, ⟪U n θ x, U n θ y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hp : ∀ n θ, U n θ (p n) = axialRotationPhase m (θ / 2) • p n)
    (hq : ∀ n θ, U n θ (q n) = axialRotationPhase m (-θ / 2) • q n)
    (hOp : ∀ n θ (v : Fin r → Fin 4 → ℂ) x,
      O n v (U n θ x) = U n θ (O n (fun j => axialPhysicalRotation θ *ᵥ v j) x))
    (component : ℕ → (((Fin r → Fin 4) → ℂ) →ₗ[ℂ] ℂ))
    (G : H →ₗ[ℂ] H) (u : H) (eigenvalue : ℂ)
    (hu : ‖u‖ = 1) (hEigen : G u = eigenvalue • u) (hCharge : eigenvalue ≠ 0)
    (hLimit : Tendsto (fun n => component n
      (fun a => ⟪q n, O n (fun j => axialCircularVector (a j)) (p n)⟫_ℂ))
      atTop (𝓝 ⟪u, G u⟫_ℂ)) :
    |m| ≤ (r : ℤ) := by
  let A := fun n (a : Fin r → Fin 4) => ⟪q n, O n (fun j => axialCircularVector (a j)) (p n)⟫_ℂ
  have hCov (n : ℕ) (θ : ℝ) (a : Fin r → Fin 4) :
      axialRotationPhase m θ * A n a = axialRotationPhase (axialTensorWeight a) θ * A n a :=
    axial_operator_matrix_element_covariance m (O n) (U n) (p n) (q n)
      (hUnitary n) (hp n) (hq n) (hOp n) θ a
  have hScalar : ⟪u, G u⟫_ℂ = eigenvalue := by
    rw [hEigen, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    simp
  change Tendsto (fun n => component n (A n)) atTop (𝓝 ⟪u, G u⟫_ℂ) at hLimit
  rw [hScalar] at hLimit
  let inject : ℂ →ₗ[ℂ] ((Fin r → Fin 4) → ℂ) :=
    { toFun := fun z _ => z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc : Continuous inject := by
    apply continuous_pi
    intro a
    exact continuous_id
  have hT := (hc.tendsto eigenvalue).comp hLimit
  have hnz : inject eigenvalue ≠ 0 := by
    intro h
    exact hCharge (congrFun h (fun _ => 0))
  exact weinberg_witten_forward_weight_bound m A (fun n => inject.comp (component n))
    (inject eigenvalue) hCov hT hnz

end Coelestis.QuantumFieldTheory
