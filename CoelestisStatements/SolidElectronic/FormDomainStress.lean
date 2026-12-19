import Mathlib
import CoelestisStatements.SolidElectronic.QuantumStress

/-!
# BS-20 · Tensor stress on a fixed variational form domain

After pulling a strained periodic cell back to a reference cell, let Q be
the energy as a function of strain and a trial state on a common real
normed form domain (possibly infinite dimensional). The normalized trial
set is fixed. Along any differentiable minimizing branch, the state-only
derivative vanishes by constrained minimality, leaving the partial strain
derivative evaluated at the old state. This does not construct the
pullback or prove differentiability for a particular Coulomb Hamiltonian.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology
namespace Coelestis.SolidElectronic
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The derivative of the optimized energy is the explicit strain derivative. -/
theorem nm_form_branch (Q : NMStrain × D → ℝ) (S : Set D) (Δ : NMStrain)
    (ψ : ℝ → D) (v : D) (hψ : HasDerivAt ψ v 0)
    (hfeas : ∀ᶠ t in 𝓝 (0 : ℝ), ψ t ∈ S)
    (hmin : ∀ u ∈ S, Q (0, ψ 0) ≤ Q (0, u))
    (hQ : DifferentiableAt ℝ Q (0, ψ 0)) :
    HasDerivAt (fun t : ℝ => Q (t • Δ, ψ t))
      (fderiv ℝ Q (0, ψ 0) (Δ, 0)) 0 := by
  sorry

/-- Symmetric tensor components, with the same strain convention as BS-26. -/
theorem nm_form_stress_tensor (Q : NMStrain × D → ℝ) (S : Set D)
    (ψ : NMStrain → D) (Ω : ℝ) (hΩ : 0 < Ω)
    (hψ : DifferentiableAt ℝ ψ 0) (hfeas : ∀ ε, ψ ε ∈ S)
    (hmin : ∀ ε, ∀ u ∈ S, Q (ε, ψ ε) ≤ Q (ε, u))
    (hQ : DifferentiableAt ℝ Q (0, ψ 0)) (i j : Fin 3) :
    Ω * nmStressTensor Ω (fun ε => Q (ε, ψ ε)) i j =
      fderiv ℝ Q (0, ψ 0) (nmUnitStrain i j, 0) := by
  sorry

end Coelestis.SolidElectronic
