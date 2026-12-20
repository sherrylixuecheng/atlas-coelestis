import Mathlib

/-!
# CP-18 · Finite reflection positivity of the exponential cross-coupling

For finitely many configurations with real boundary coordinates, the
kernel exp(Σ Jᵢ xᵢ yᵢ), with Jᵢ ≥ 0, is positive semidefinite.
For one coordinate expand the exponential into squared moments.
For several coordinates combine the kernels by the Schur product theorem.
The result covers arbitrary real boundary vectors, including components
of O(N) spins, sampled on a finite set. Passing to Gibbs measures on
continuous spins and deriving the infrared bound require further steps.
-/

section

set_option autoImplicit false
open Matrix
open scoped BigOperators Matrix

namespace Coelestis.CriticalPhenomena

theorem fss_exp_rank_one_kernel {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    (Matrix.of fun i j => Real.exp (u i * u j)).PosSemidef := by
  sorry
theorem fss_reflection_kernel {ι κ : Type*} [Fintype ι]
    (S : Finset κ) (J : κ → ℝ) (hJ : ∀ k ∈ S, 0 ≤ J k) (u : κ → ι → ℝ) :
    (Matrix.of fun i j => Real.exp (∑ k ∈ S, J k * (u k i * u k j))).PosSemidef := by
  sorry
end Coelestis.CriticalPhenomena

namespace Coelestis.CriticalPhenomena

theorem fss_reflection_kernel_diag_nonneg {ι κ : Type*} [Fintype ι]
    (S : Finset κ) (J : κ → ℝ) (hJ : ∀ k ∈ S, 0 ≤ J k) (u : κ → ι → ℝ)
    (i : ι) :
    0 ≤ Real.exp (∑ k ∈ S, J k * (u k i * u k i)) := by sorry

end Coelestis.CriticalPhenomena

end

/-!
# CP-18 · Cauchy–Schwarz for a finite reflected Gibbs weight

The cross-reflection exponential kernel and the weights of either
half define a positive quadratic form. Apply its discriminant to
compare the partition weight with mismatched halves to the two
weights with identical reflected halves. This is the two-half
reflection step of chessboard estimates. Iteration on the lattice
and the infinite-volume infrared conclusion are separate.
-/

section

set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators

namespace Coelestis.CriticalPhenomena

theorem fss_reflection_cauchy_schwarz {ι κ : Type*} [Fintype ι]
    (S : Finset κ) (J : κ → ℝ) (hJ : ∀ k ∈ S, 0 ≤ J k) (u : κ → ι → ℝ)
    (a b : ι → ℝ) :
    let K : Matrix ι ι ℝ :=
      Matrix.of fun i j => Real.exp (∑ k ∈ S, J k * (u k i * u k j))
    (a ⬝ᵥ (K *ᵥ b)) ^ 2 ≤ (a ⬝ᵥ (K *ᵥ a)) * (b ⬝ᵥ (K *ᵥ b)) := by
  sorry

end Coelestis.CriticalPhenomena

end
