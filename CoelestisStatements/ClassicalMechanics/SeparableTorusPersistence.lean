import CoelestisStatements.ClassicalMechanics.LiouvilleArnoldRadial
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# CM-37 · Fixed-frequency tori under separable action perturbations

This integrable special case of torus persistence concerns the perturbed radial
Hamiltonian with summands `K i (Iᵢ) + ε * P i (Iᵢ)`, where `Iᵢ = (qᵢ² + pᵢ²) / 2`.
At a positive joint action, assume the frequency profiles `Kᵢ'` and `Pᵢ'` are
locally C¹ and each unperturbed frequency derivative is nonzero. The scalar
implicit function theorem in each mode continues the joint action while keeping
the frequencies exactly fixed. The radial action-angle map gives the continued
tori and their Hamiltonian trajectories. The frequencies may in particular
be Diophantine. General angle-dependent KAM perturbations remain open (CM-14).
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Filter
open scoped Topology

/-- Nearby positive radial actions carry the same frequency under small separable perturbations. -/
theorem radial_separableTori_persist {n : ℕ}
    (K P : Fin n → ℝ → ℝ) (action : Fin n → ℝ)
    (hAction : ∀ i, 0 < action i)
    (hK : ∀ i, ∀ᶠ a in 𝓝 (action i), DifferentiableAt ℝ (K i) a)
    (hP : ∀ i, ∀ᶠ a in 𝓝 (action i), DifferentiableAt ℝ (P i) a)
    (hFreqK : ∀ i, ContDiffAt ℝ 1 (deriv (K i)) (action i))
    (hFreqP : ∀ i, ContDiffAt ℝ 1 (deriv (P i)) (action i))
    (hTwist : ∀ i, deriv (deriv (K i)) (action i) ≠ 0) :
    ∃ A : ℝ → Fin n → ℝ, A 0 = action ∧ ContinuousAt A 0 ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ i, 0 < A ε i) ∧
        ∀ i, HasDerivAt (fun a => K i a + ε * P i a)
          (deriv (K i) (action i)) (A ε i) := by
  sorry

/-- At each continued action, the perturbed Hamiltonian has the original angle translations. -/
theorem radial_separableTori_hamiltonian_flow {n : ℕ}
    (K P : Fin n → ℝ → ℝ) (action initial : Fin n → ℝ) (ε : ℝ)
    (hAction : ∀ i, 0 < action i)
    (hFreq : ∀ i, HasDerivAt (fun a => K i a + ε * P i a)
      (deriv (K i) (initial i)) (action i)) :
    Nonempty ((Fin n → Real.Angle) ≃ₜ
      {x : Fin n → ℝ × ℝ // ∀ i, radialAction (x i) = action i}) ∧
    ∀ θ : Fin n → ℝ,
      let x := fun (t : ℝ) i => radialToPhase (action i)
        ((↑(θ i) : Real.Angle) + ↑(t * deriv (K i) (initial i)))
      let H := fun i y => K i (radialAction y) + ε * P i (radialAction y)
      ∀ t i, radialAction (x t i) = action i ∧ HasDerivAt (fun s => x s i)
        (deriv (fun p => H i ((x t i).1, p)) (x t i).2,
          -deriv (fun q => H i (q, (x t i).2)) (x t i).1) t := by
  sorry

end Coelestis.ClassicalMechanics
