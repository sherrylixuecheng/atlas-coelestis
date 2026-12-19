import Mathlib

/-!
# PP-10 · Regulated limit for a constant diagonal chiral heat symbol

For a finite diagonal heat insertion with real eigenvalues and signed
chirality weights, cancellation of the zeroth and first spectral
moments leaves the quadratic trace coefficient after dividing by t².
The scalar Taylor remainder is controlled at each eigenvalue and
then summed. This result concerns the constant diagonal symbol.
Variable electromagnetic backgrounds need an interacting heat-kernel
expansion.
-/

set_option autoImplicit false
open Filter Asymptotics Set
open scoped Topology BigOperators

namespace Coelestis.ParticlePhysics

theorem chiral_scalar_heat_remainder_limit (a : ℝ) :
    Tendsto (fun t : ℝ => (Real.exp (t * a) - 1 - t * a) / t ^ 2)
      (𝓝[>] 0) (𝓝 (a ^ 2 / 2)) := by
  sorry
theorem chiral_diagonal_heat_limit {ι : Type*} [Fintype ι]
    (s eigenvalue : ι → ℝ) (h₀ : ∑ i, s i = 0) (h₁ : ∑ i, s i * eigenvalue i = 0) :
    Tendsto (fun t : ℝ => (∑ i, s i * Real.exp (t * eigenvalue i)) / t ^ 2)
      (𝓝[>] 0) (𝓝 (∑ i, s i * (eigenvalue i ^ 2 / 2))) := by
  sorry
end Coelestis.ParticlePhysics
