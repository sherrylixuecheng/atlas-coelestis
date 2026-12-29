import Coelestis.Nonequilibrium.MarkovJumpUniformization

/-!
# NE-16 · Uncertainty relation for the stationary uniformized jump current

On a finite state space, let `Q` be an irreducible generator with reciprocal positive rates,
`π` a normalized stationary vector, and `d` an antisymmetric current increment. At any positive
uniformization rate `Λ` at least as large as every escape rate, `I + Q/Λ` is a stochastic
matrix with the strictly positive stationary law `π`. At any time `T ≥ 0`, the tilted
semigroup gives the moment generating function of the Poisson-uniformized current. When the
mean is nonzero and total entropy production is positive, its variance divided by the
squared mean is at least `2 / (T σ)`.

The proof uses uniqueness of the stationary vector for positivity, the escape bound for the
skeleton diagonal, and the uniformized counting-statistics and uncertainty theorems for the
current. The calculation is for the uniformized representation, without constructing a
probability measure on continuous-time trajectory space.

Catalogue id: NE-16.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open Finset

namespace Coelestis.Nonequilibrium

/-- The stationary stochastic skeleton realizes the tilted MGF and the finite-time TUR
for the same irreducible Markov jump current. -/
theorem markov_jump_uniformized_stationary_tur {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hIrr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hNorm : ∑ x, π x = 1)
    (hStat : ∀ y, ∑ x, π x * Q x y = 0) (hAnti : ∀ x y, d y x = -d x y)
    (hΛ : 0 < Λ) (hEsc : ∀ x, -Q x x ≤ Λ) (hT : 0 ≤ T) :
    (∀ x, 0 < π x) ∧
    (∀ x y, 0 ≤ uniformizedKernel Q Λ x y) ∧
    (∀ x, ∑ y, uniformizedKernel Q Λ x y = 1) ∧
    (∀ y, ∑ x, π x * uniformizedKernel Q Λ x y = π y) ∧
    (∀ θ : ℝ, jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s)) =
      π ⬝ᵥ (markovSemigroup (tiltedGenerator Q d θ) T *ᵥ fun _ => 1)) ∧
    (jumpCurrentMean Q π d Λ T ≠ 0 → 0 < T * markovEntropyRate Q π →
      2 / (T * markovEntropyRate Q π) ≤
        jumpCurrentVariance Q π d Λ T / jumpCurrentMean Q π d Λ T ^ 2) := by
  letI : Nonempty V := by
    by_contra hEmpty
    rw [not_nonempty_iff] at hEmpty
    letI : IsEmpty V := hEmpty
    simpa using hNorm
  have hGen : IsMarkovGenerator Q := ⟨hOff, hRow⟩
  have hπQ : π ᵥ* Q = 0 := by
    funext y
    simpa [Matrix.vecMul, dotProduct] using hStat y
  obtain ⟨π₀, hPos₀, hNorm₀, hStat₀⟩ := markov_stationary_exists Q hGen hIrr
  have hEq : π = π₀ :=
    markov_stationary_unique Q hGen hIrr π₀ π hStat₀ hNorm₀ hπQ hNorm
  have hPos : ∀ x, 0 < π x := by
    rw [hEq]
    exact hPos₀
  have hApply (x y : V) :
      uniformizedKernel Q Λ x y = (if x = y then 1 else 0) + Q x y / Λ := by
    simp [uniformizedKernel, Matrix.one_apply, div_eq_inv_mul]
  refine ⟨hPos, ?_, ?_, ?_, jump_current_mgf Q π d Λ T hAnti hΛ hT, ?_⟩
  · intro x y
    by_cases hxy : x = y
    · subst y
      rw [hApply, if_pos rfl, show 1 + Q x x / Λ = (Λ + Q x x) / Λ by
        rw [add_div, div_self hΛ.ne']]
      exact div_nonneg (by linarith [hEsc x]) hΛ.le
    · rw [hApply, if_neg hxy, zero_add]
      exact div_nonneg (hOff x y hxy) hΛ.le
  · intro x
    simp only [hApply, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← Finset.sum_div, hRow x, zero_div, add_zero]
  · intro y
    simp only [hApply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hDiv : ∑ x, π x * (Q x y / Λ) = (∑ x, π x * Q x y) / Λ := by
      simp only [Finset.sum_div, mul_div_assoc]
    rw [hDiv, hStat y, zero_div, add_zero]
  · exact markov_jump_current_uncertainty_ratio Q π d Λ T hOff hRow hRev hPos hNorm hStat
      hAnti hΛ hT

end Coelestis.Nonequilibrium
