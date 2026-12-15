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
  simp only [mbarResponsibility, mul_div_assoc, ← Finset.mul_sum]
  constructor
  · intro h
    rw [h, mul_one]
  · intro h
    apply mul_left_cancel₀ hCount
    simpa only [mul_one] using h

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
  dsimp
  let count : Bool → ℝ := fun i => if i then Fintype.card S₁ else Fintype.card S₀
  change (∀ i, (∑ s : S₀ ⊕ S₁,
    p i (Sum.elim sample₀ sample₁ s) / mbarDenominator p count (Sum.elim sample₀ sample₁ s)) = 1) ↔ _
  have hCount (i : Bool) : 0 < count i := by
    cases i
    · change 0 < (Fintype.card S₀ : ℝ)
      exact_mod_cast Fintype.card_pos (α := S₀)
    · change 0 < (Fintype.card S₁ : ℝ)
      exact_mod_cast Fintype.card_pos (α := S₁)
  have hComplement (x : X) :
      mbarResponsibility p count false x + mbarResponsibility p count true x = 1 := by
    rw [mbarResponsibility, mbarResponsibility, ← add_div]
    have hDen : mbarDenominator p count x = count false * p false x + count true * p true x := by
      simp [mbarDenominator, add_comm]
    rw [hDen, div_self]
    exact (add_pos (mul_pos (hCount false) (hp false x)) (mul_pos (hCount true) (hp true x))).ne'
  have hSum₀ :
      (∑ s, mbarResponsibility p count false (sample₀ s)) +
        (∑ s, mbarResponsibility p count true (sample₀ s)) = (Fintype.card S₀ : ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp [hComplement]
  have hSum₁ :
      (∑ s, mbarResponsibility p count false (sample₁ s)) +
        (∑ s, mbarResponsibility p count true (sample₁ s)) = (Fintype.card S₁ : ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp [hComplement]
  have hFixed (i : Bool) :=
    mbar_fixed_point_iff p count (Sum.elim sample₀ sample₁) i (hCount i).ne'
  simp only [hFixed]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    have hTrue := h true
    change _ = (Fintype.card S₁ : ℝ) at hTrue
    linarith [hSum₁]
  · intro h i
    cases i
    · change _ = (Fintype.card S₀ : ℝ)
      linarith [hSum₀]
    · change _ = (Fintype.card S₁ : ℝ)
      linarith [hSum₁]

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
  let m := barMixture p₀ p₁ n₀ n₁
  let z := barOverlap p₀ p₁ n₀ n₁
  let β := fun x => (m x * z)⁻¹
  change (∑ x, p₀ x * p₁ x * β x) = 1 ∧ _
  have hm (x : X) : 0 < m x := add_pos (div_pos (hp₁ x) hn₀) (div_pos (hp₀ x) hn₁)
  have hz : 0 < z :=
    Finset.sum_pos (fun x _ => div_pos (mul_pos (hp₀ x) (hp₁ x)) (hm x)) Finset.univ_nonempty
  have hβ : (∑ x, p₀ x * p₁ x * β x) = 1 := by
    calc
      _ = (∑ x, p₀ x * p₁ x / m x) / z := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun x _ => by simp [β, div_eq_mul_inv, mul_assoc, mul_comm z⁻¹])
      _ = 1 := div_self hz.ne'
  refine ⟨hβ, ?_⟩
  have hCross (x : X) : m x * β x = z⁻¹ := by
    dsimp [β]
    field_simp [(hm x).ne', hz.ne']
  have hSq : 0 ≤ ∑ x, p₀ x * p₁ x * m x * (α x - β x)^2 :=
    Finset.sum_nonneg (fun x _ =>
      mul_nonneg (mul_pos (mul_pos (hp₀ x) (hp₁ x)) (hm x)).le (sq_nonneg _))
  have hExpand :
      (∑ x, p₀ x * p₁ x * m x * (α x - β x)^2) =
      (∑ x, p₀ x * p₁ x * m x * (α x)^2) - (∑ x, p₀ x * p₁ x * m x * (β x)^2) -
        (2 * z⁻¹) * ((∑ x, p₀ x * p₁ x * α x) - (∑ x, p₀ x * p₁ x * β x)) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    calc
      _ = p₀ x * p₁ x * m x * (α x)^2 - p₀ x * p₁ x * m x * (β x)^2 -
          (2 * (m x * β x)) * (p₀ x * p₁ x * α x - p₀ x * p₁ x * β x) := by ring
      _ = _ := by rw [hCross]; ring
  rw [hExpand, hNorm, hβ, sub_self, mul_zero, sub_zero] at hSq
  change (∑ x, p₀ x * p₁ x * m x * (β x)^2) - _ ≤
    (∑ x, p₀ x * p₁ x * m x * (α x)^2) - _
  linarith

end Coelestis.ClassicalDynamics
