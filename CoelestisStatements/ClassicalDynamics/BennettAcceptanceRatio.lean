import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# MD-13 · Bennett acceptance ratio and MBAR

For finite pooled samples the MBAR weights use the candidate densities
`p i x = qᵢ(x) / cᵢ`, where `qᵢ = exp(−uᵢ)` and `cᵢ = exp(−fᵢ)`.
The normalizing-constant equation of Shirts and Chodera (2008), Eq. (10),
takes the form `∑ₓ p i x / (∑ⱼ Nⱼ p j x) = 1`. Multiplying by the counts
gives the soft classification count equation for sampled states. Unsampled
states use the original fixed-point equation. For two
sampled states the count equation is equivalent to the BAR balance of
opposite-state probabilities (Shirts and Chodera, Appendix E). The proof
splits the pooled sum by the sample labels and uses complementary weights.

For Bennett's two-state variance minimization (1976, Section II), the
two equilibrium probability masses are positive on a common finite
configuration space. The algebraic inequality also holds for positive
masses before normalizing them as probability distributions. For normalized bridges `∑ₓ α(x) p₀(x) p₁(x) = 1`, we minimize the
linearized log-ratio variance for independent samples: the weighted sum of
the two variances of `α p₁` under `p₀` and `α p₀` under `p₁`.
The positive quadratic weight is `p₀ p₁ (p₁/N₀ + p₀/N₁)`. Completing the
square gives the optimal normalized inverse-mixture bridge. The result
concerns this two-state variance functional. It does not establish
asymptotic normality, multistate statistical efficiency, or convergence
of numerical solvers.
-/

namespace Coelestis.ClassicalDynamics

open scoped BigOperators

/-- The mixture denominator in the empirical MBAR equations. -/
noncomputable def mbarDenominator {K X : Type*} [Fintype K]
    (p : K → X → ℝ) (count : K → ℝ) (x : X) : ℝ :=
  ∑ i, count i * p i x

/-- The soft assignment to state `i` of a pooled configuration `x`. -/
noncomputable def mbarResponsibility {K X : Type*} [Fintype K]
    (p : K → X → ℝ) (count : K → ℝ) (i : K) (x : X) : ℝ :=
  count i * p i x / mbarDenominator p count x

/-- For each sampled state, the MBAR fixed-point equation is equivalent
to matching its soft assignment count to its observed count. -/
theorem mbar_fixed_point_iff {K S X : Type*} [Fintype K] [Fintype S]
    (p : K → X → ℝ) (count : K → ℝ) (sample : S → X) (i : K)
    (hCount : count i ≠ 0) :
    (∑ s, p i (sample s) / mbarDenominator p count (sample s)) = 1 ↔
      (∑ s, mbarResponsibility p count i (sample s)) = count i := by
  sorry

/-- With two sampled states, the MBAR fixed-point system is exactly the
BAR equation equating sums of opposite-state responsibilities. -/
theorem mbar_two_state_iff_bar {S₀ S₁ X : Type*} [Fintype S₀] [Fintype S₁]
    [Nonempty S₀] [Nonempty S₁] (sample₀ : S₀ → X) (sample₁ : S₁ → X)
    (p : Bool → X → ℝ) (hp : ∀ i x, 0 < p i x) :
    let count : Bool → ℝ := fun i => if i then Fintype.card S₁ else Fintype.card S₀
    (∀ i, (∑ s : S₀ ⊕ S₁,
      p i (Sum.elim sample₀ sample₁ s) / mbarDenominator p count (Sum.elim sample₀ sample₁ s)) = 1) ↔
    (∑ s, mbarResponsibility p count true (sample₀ s)) =
      ∑ s, mbarResponsibility p count false (sample₁ s) := by
  sorry

/-- The positive mixture in the two-state linearized variance, equal to the
MBAR mixture divided by the product of the sample sizes. -/
noncomputable def barMixture {X : Type*} (p₀ p₁ : X → ℝ) (n₀ n₁ : ℝ) (x : X) : ℝ :=
  p₁ x / n₀ + p₀ x / n₁

/-- The overlap used to normalize the inverse-mixture bridge. -/
noncomputable def barOverlap {X : Type*} [Fintype X]
    (p₀ p₁ : X → ℝ) (n₀ n₁ : ℝ) : ℝ :=
  ∑ x, p₀ x * p₁ x / barMixture p₀ p₁ n₀ n₁ x

/-- Linearized log-ratio variance after imposing unit bridge overlap. -/
noncomputable def barLinearizedVariance {X : Type*} [Fintype X]
    (p₀ p₁ : X → ℝ) (n₀ n₁ : ℝ) (α : X → ℝ) : ℝ :=
  (∑ x, p₀ x * p₁ x * barMixture p₀ p₁ n₀ n₁ x * (α x)^2) - (1 / n₀ + 1 / n₁)

/-- The inverse-mixture bridge is normalized and minimizes the two-state
linearized variance among normalized bridges on the same support. -/
theorem bar_inverse_mixture_minimizes_variance {X : Type*} [Fintype X] [Nonempty X]
    (p₀ p₁ : X → ℝ) (n₀ n₁ : ℝ) (hp₀ : ∀ x, 0 < p₀ x) (hp₁ : ∀ x, 0 < p₁ x)
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁)
    (α : X → ℝ) (hNorm : ∑ x, p₀ x * p₁ x * α x = 1) :
    let β := fun x => (barMixture p₀ p₁ n₀ n₁ x * barOverlap p₀ p₁ n₀ n₁)⁻¹
    (∑ x, p₀ x * p₁ x * β x) = 1 ∧
      barLinearizedVariance p₀ p₁ n₀ n₁ β ≤ barLinearizedVariance p₀ p₁ n₀ n₁ α := by
  sorry

end Coelestis.ClassicalDynamics
