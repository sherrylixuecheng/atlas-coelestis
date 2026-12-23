import Coelestis.Nonequilibrium.FiniteMarkovGenerator

/-! Tests for `Nonequilibrium.FiniteMarkovGenerator` on the symmetric two-state chain. -/

set_option autoImplicit false

open Coelestis.Nonequilibrium Matrix Filter Topology

/-- The symmetric two-state generator with unit flip rates. -/
private noncomputable def flipQ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, -1]

private theorem flipQ_generator : IsMarkovGenerator flipQ := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [flipQ]
  · intro x
    fin_cases x <;> simp [flipQ, Fin.sum_univ_two]

private theorem flipQ_irreducible : IsIrreducibleGenerator flipQ := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    fin_cases x <;> fin_cases y <;> simp_all [flipQ]

/-- Witness: the hypotheses hold together, and the uniform law is stationary. -/
private theorem flip_uniform_stationary : (fun _ : Fin 2 => (1 / 2 : ℝ)) ᵥ* flipQ = 0 := by
  funext y
  fin_cases y <;> simp [flipQ, vecMul, dotProduct, Fin.sum_univ_two]

/-- Known answer: the stationary law given by the theorem is the uniform law. -/
example (π : Fin 2 → ℝ) (hπ : π ᵥ* flipQ = 0) (hnorm : ∑ x, π x = 1) :
    π = fun _ => 1 / 2 :=
  markov_stationary_unique flipQ flipQ_generator flipQ_irreducible _ _
    flip_uniform_stationary (by norm_num [Fin.sum_univ_two]) hπ hnorm

/-- Known answer: `h = (1, -1)` has centered corrector `g = (-1/2, 1/2)`. -/
example : flipQ *ᵥ ![-1 / 2, 1 / 2] = ![1, -1] := by
  funext x
  fin_cases x <;> norm_num [flipQ, mulVec, dotProduct, Fin.sum_univ_two]

/-- Known answer: the variance rate of `∫ h(X_s) ds` with `h = (1, -1)` is `1`. -/
example : Tendsto (fun t => markovAdditiveSecondMoment flipQ (fun _ => 1 / 2) ![1, -1] t / t)
    atTop (𝓝 1) := by
  have h := markov_additive_variance_rate flipQ flipQ_generator flipQ_irreducible
    (fun _ => 1 / 2) flip_uniform_stationary (by norm_num [Fin.sum_univ_two])
    ![1, -1] ![-1 / 2, 1 / 2] (by norm_num [dotProduct, Fin.sum_univ_two]) (by
      funext x
      fin_cases x <;> norm_num [flipQ, mulVec, dotProduct, Fin.sum_univ_two])
  convert h using 2
  norm_num [Fin.sum_univ_two]

/-- Known answer: `P(t)` rows sum to one and `P(0) = 1`. -/
example (t : ℝ) : ∑ j, markovSemigroup flipQ t 0 j = 1 :=
  markovSemigroup_row_sum flipQ flipQ_generator t 0

example : markovSemigroup flipQ 0 = 1 := markovSemigroup_zero flipQ

/-- The existence theorem applies. -/
example : ∃ π : Fin 2 → ℝ, (∀ x, 0 < π x) ∧ ∑ x, π x = 1 ∧ π ᵥ* flipQ = 0 :=
  markov_stationary_exists flipQ flipQ_generator flipQ_irreducible
