import Coelestis.Nonequilibrium.MarkovJumpUniformization

/-!
# Tests for NE-16 `MarkovJumpUniformization`

1. Biased three-state ring (clockwise rate 2, counter-clockwise rate 1, `π = 1/3`, clockwise
   current `±1`). Non-vacuity: the ring is irreducible, so
   `markov_jump_current_uncertainty_irreducible` applies without a positivity hypothesis.
   Known answer: the current is a difference of independent Poisson counts of rates 2 and 1, so
   `E[e^{θ J_T}] = exp(T (2 (e^θ - 1) + (e^{-θ} - 1)))` (Skellam generating function).
   `jump_current_mgf` reproduces this.
2. One-way ring (rate 1 clockwise, none back), uniform `π`, same current. Every hypothesis of
   `markov_jump_current_uncertainty` except microscopic reversibility holds, and the conclusion
   fails at `T = Λ = 1`. The mean current is `1`, but `markovEntropyRate` is `0`, because each
   term carries `log (a / 0) = 0`. So `hRev` cannot be removed.

Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Coelestis.Nonequilibrium
open scoped Matrix

namespace CoelestisTest.MarkovJumpUniformization

/-- Generator of the biased ring. -/
noncomputable def ringQ : Matrix (Fin 3) (Fin 3) ℝ := !![-3, 2, 1; 1, -3, 2; 2, 1, -3]

/-- Uniform law. -/
noncomputable def ringπ : Fin 3 → ℝ := fun _ => 1 / 3

/-- Clockwise current increments. -/
noncomputable def ringD : Fin 3 → Fin 3 → ℝ := !![0, 1, -1; -1, 0, 1; 1, -1, 0]

theorem ring_off : ∀ x y : Fin 3, x ≠ y → 0 ≤ ringQ x y := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all [ringQ]

theorem ring_row : ∀ x : Fin 3, ∑ y, ringQ x y = 0 := by
  intro x
  fin_cases x <;> simp [ringQ, Fin.sum_univ_three] <;> norm_num

theorem ring_rev : ∀ x y : Fin 3, 0 < ringQ x y → 0 < ringQ y x := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [ringQ]

theorem ring_norm : ∑ x, ringπ x = 1 := by
  simp [ringπ]

theorem ring_stat : ∀ y : Fin 3, ∑ x, ringπ x * ringQ x y = 0 := by
  intro y
  fin_cases y <;> simp [ringπ, ringQ, Fin.sum_univ_three] <;> norm_num

theorem ring_anti : ∀ x y : Fin 3, ringD y x = -ringD x y := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [ringD]

/-- The ring is irreducible: every off-diagonal rate is positive. -/
theorem ring_irr : ∀ x y : Fin 3, Relation.ReflTransGen (fun a b => 0 < ringQ a b) x y := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; exact Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single ?_
    fin_cases x <;> fin_cases y <;> simp_all [ringQ]

/-- Non-vacuity: the irreducible form applies to the ring. -/
theorem ring_uncertainty_irreducible (T : ℝ) (hT : 0 ≤ T) :
    2 * jumpCurrentMean ringQ ringπ ringD 3 T ^ 2 ≤
      jumpCurrentVariance ringQ ringπ ringD 3 T * (T * markovEntropyRate ringQ ringπ) :=
  markov_jump_current_uncertainty_irreducible ringQ ringπ ringD 3 T ring_off ring_row ring_irr
    ring_rev ring_norm ring_stat ring_anti (by norm_num) hT

/-- Common row sum of the tilted ring generator. -/
noncomputable def ringRate (θ : ℝ) : ℝ := 2 * (Real.exp θ - 1) + (Real.exp (-θ) - 1)

theorem ring_kernel_one (θ : ℝ) :
    uniformizedKernel (tiltedGenerator ringQ ringD θ) 3 *ᵥ (fun _ => (1 : ℝ)) =
      (1 + ringRate θ / 3) • fun _ => (1 : ℝ) := by
  funext x
  fin_cases x <;>
    simp [uniformizedKernel, tiltedGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ringQ, ringD, Matrix.one_apply, ringRate] <;> ring

theorem ring_kernel_pow_one (θ : ℝ) (n : ℕ) :
    uniformizedKernel (tiltedGenerator ringQ ringD θ) 3 ^ n *ᵥ (fun _ => (1 : ℝ)) =
      (1 + ringRate θ / 3) ^ n • fun _ => (1 : ℝ) := by
  induction n with
  | zero => funext x; simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, ring_kernel_one, Matrix.mulVec_smul, ih, smul_smul,
      pow_succ, mul_comm]

/-- Known answer: the tilted semigroup applied to `1` is `exp(T r(θ)) · 1`. -/
theorem ring_semigroup_one (θ T : ℝ) (hT : 0 ≤ T) (i : Fin 3) :
    (markovSemigroup (tiltedGenerator ringQ ringD θ) T *ᵥ fun _ => (1 : ℝ)) i =
      Real.exp (T * ringRate θ) := by
  set c : ℝ := 1 + ringRate θ / 3
  have hRow : HasSum (fun n : ℕ =>
      (ProbabilityTheory.poissonMeasure (Real.toNNReal (3 * T))).real {n} * c ^ n)
      ((markovSemigroup (tiltedGenerator ringQ ringD θ) T *ᵥ fun _ => (1 : ℝ)) i) := by
    have h := hasSum_sum fun j (_ : j ∈ Finset.univ) =>
      uniformized_semigroup_hasSum (tiltedGenerator ringQ ringD θ) 3 T (by norm_num) hT i j
    convert h using 1
    · funext n
      have hn := congrFun (ring_kernel_pow_one θ n) i
      simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] at hn
      rw [← Finset.mul_sum, hn]
    · simp [Matrix.mulVec, dotProduct]
  have hExp : HasSum (fun n : ℕ =>
      (ProbabilityTheory.poissonMeasure (Real.toNNReal (3 * T))).real {n} * c ^ n)
      (Real.exp (T * ringRate θ)) := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (3 * T * c)).mul_left
      (Real.exp (-(3 * T)))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
    have hArg : -(3 * T) + 3 * T * c = T * ringRate θ := by simp only [c]; ring
    rw [hArg] at h
    convert h using 1
    funext n
    rw [ProbabilityTheory.poissonMeasure_real_singleton,
      Real.coe_toNNReal _ (by positivity), smul_eq_mul, mul_pow]
    field_simp
    ring
  exact hRow.unique hExp

/-- Known answer: the Skellam generating function of the ring current. -/
theorem ring_mgf (θ T : ℝ) (hT : 0 ≤ T) :
    jumpCurrentExpect ringQ ringπ ringD 3 T (fun s => Real.exp (θ * s)) =
      Real.exp (T * (2 * (Real.exp θ - 1) + (Real.exp (-θ) - 1))) := by
  rw [jump_current_mgf ringQ ringπ ringD 3 T ring_anti (by norm_num) hT θ, dotProduct]
  simp only [ring_semigroup_one θ T hT, ringπ, ringRate, Fin.sum_univ_three]
  ring

/-! ### Counterexample: microscopic reversibility is needed -/

/-- One-way ring: rate 1 clockwise, no reverse jumps. -/
noncomputable def oneWayQ : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 1, 0; 0, -1, 1; 1, 0, -1]

theorem oneWay_off : ∀ x y : Fin 3, x ≠ y → 0 ≤ oneWayQ x y := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all [oneWayQ]

theorem oneWay_row : ∀ x : Fin 3, ∑ y, oneWayQ x y = 0 := by
  intro x
  fin_cases x <;> simp [oneWayQ, Fin.sum_univ_three]

theorem oneWay_stat : ∀ y : Fin 3, ∑ x, ringπ x * oneWayQ x y = 0 := by
  intro y
  fin_cases y <;> simp [ringπ, oneWayQ, Fin.sum_univ_three]

theorem oneWay_not_rev : ¬ ∀ x y : Fin 3, 0 < oneWayQ x y → 0 < oneWayQ y x := by
  intro h
  have := h 0 1 (by simp [oneWayQ])
  simp [oneWayQ] at this

theorem oneWay_mean : jumpCurrentMean oneWayQ ringπ ringD 1 1 = 1 := by
  rw [jumpCurrentMean, jump_current_mean_formula oneWayQ ringπ ringD 1 1 oneWay_row oneWay_stat
    ring_anti (by norm_num) (by norm_num)]
  simp [oneWayQ, ringπ, ringD, Fin.sum_univ_three]
  norm_num

theorem oneWay_entropy : markovEntropyRate oneWayQ ringπ = 0 := by
  simp [markovEntropyRate, oneWayQ, ringπ, Fin.sum_univ_three]

/-- Without `hRev` the conclusion of `markov_jump_current_uncertainty` fails. -/
theorem oneWay_uncertainty_fails :
    ¬ (2 * jumpCurrentMean oneWayQ ringπ ringD 1 1 ^ 2 ≤
      jumpCurrentVariance oneWayQ ringπ ringD 1 1 * (1 * markovEntropyRate oneWayQ ringπ)) := by
  rw [oneWay_mean, oneWay_entropy]
  norm_num

end CoelestisTest.MarkovJumpUniformization
