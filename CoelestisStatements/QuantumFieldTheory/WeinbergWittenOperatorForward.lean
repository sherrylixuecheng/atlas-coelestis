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
  sorry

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
  sorry

end Coelestis.QuantumFieldTheory
