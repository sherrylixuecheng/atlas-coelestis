import Coelestis.Nonequilibrium.MarkovJumpCurrentUncertainty

/-!
# Tests for NE-16 `MarkovJumpCurrentUncertainty`: the biased three-state ring

States `Fin 3` on a ring; clockwise rate 2, counter-clockwise rate 1; uniform stationary law
`π = 1/3`; the current counts clockwise jumps `+1` and counter-clockwise jumps `-1`.

Known answers. The current is the difference of two independent Poisson counts of rates 2 and 1,
so its mean is `T` and its variance is `(2 + 1) T = 3 T`; the entropy production rate is
`3 · (1/3) (2 log 2 + log (1/2)) = log 2`. The definitions reproduce these values (the variance
through the uniformized second-moment series at `Λ = 3`), and the hypotheses of
`markov_jump_current_uncertainty` hold together, giving `2 T² ≤ 3 T · T log 2`.

Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Coelestis.Nonequilibrium
open scoped Matrix

namespace CoelestisTest.MarkovJumpCurrentUncertainty

/-- Generator of the biased ring. -/
noncomputable def ringQ : Matrix (Fin 3) (Fin 3) ℝ := !![-3, 2, 1; 1, -3, 2; 2, 1, -3]

/-- Uniform stationary law. -/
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

theorem ring_pos : ∀ x : Fin 3, 0 < ringπ x := fun _ => by norm_num [ringπ]

theorem ring_norm : ∑ x, ringπ x = 1 := by
  simp [ringπ]

theorem ring_stat : ∀ y : Fin 3, ∑ x, ringπ x * ringQ x y = 0 := by
  intro y
  fin_cases y <;> simp [ringπ, ringQ, Fin.sum_univ_three] <;> norm_num

theorem ring_anti : ∀ x y : Fin 3, ringD y x = -ringD x y := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [ringD]

/-- Known answer: mean current `T`. -/
theorem ring_mean (T : ℝ) (hT : 0 ≤ T) : jumpCurrentMean ringQ ringπ ringD 3 T = T := by
  rw [jumpCurrentMean, jump_current_mean_formula ringQ ringπ ringD 3 T ring_row ring_stat
    ring_anti (by norm_num) hT]
  simp [ringQ, ringπ, ringD, Fin.sum_univ_three]
  norm_num

/-- Known answer: entropy production rate `log 2`. -/
theorem ring_entropy : markovEntropyRate ringQ ringπ = Real.log 2 := by
  simp [markovEntropyRate, ringQ, ringπ, Fin.sum_univ_three]
  norm_num
  have hHalf : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [hHalf]
  ring

/-- `B 1 = 1`: every state has unit net clockwise rate. -/
theorem ring_flux_one : currentFlux ringQ ringD *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  funext x
  fin_cases x <;> simp [currentFlux, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ringQ, ringD]
    <;> norm_num

theorem ring_correlation_succ (j : ℕ) : currentCorrelation ringQ ringπ ringD (j + 1) = 0 := by
  have hQ1 : ringQ *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    funext x
    simpa [Matrix.mulVec, dotProduct] using ring_row x
  rw [currentCorrelation, ring_flux_one, pow_succ, ← Matrix.mulVec_mulVec, hQ1,
    Matrix.mulVec_zero, dotProduct_zero]

theorem ring_correlation_zero : currentCorrelation ringQ ringπ ringD 0 = 1 := by
  rw [currentCorrelation, ring_flux_one, pow_zero, Matrix.one_mulVec]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, currentFlux, ringQ, ringD, ringπ]
  norm_num

/-- Known answer: variance `3 T`, from the uniformized second-moment series. -/
theorem ring_variance (T : ℝ) (hT : 0 ≤ T) :
    jumpCurrentVariance ringQ ringπ ringD 3 T = 3 * T := by
  have hSecond : jumpCurrentExpect ringQ ringπ ringD 3 T (fun s => s ^ 2) =
      T * ∑ x, ∑ y, ringπ x * ringQ x y * ringD x y ^ 2 +
        2 * ∑' j : ℕ, T ^ (j + 2) / (j + 2).factorial *
          currentCorrelation ringQ ringπ ringD j :=
    (jump_current_second_moment_hasSum ringQ ringπ ringD 3 T ring_row ring_stat ring_anti
      (by norm_num) hT).tsum_eq
  have hSeries : ∑' j : ℕ, T ^ (j + 2) / (j + 2).factorial *
      currentCorrelation ringQ ringπ ringD j = T ^ 2 / 2 := by
    rw [tsum_eq_single 0 fun j hj => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [ring_correlation_succ k, mul_zero]]
    rw [ring_correlation_zero]
    norm_num
  have hQuad : ∑ x, ∑ y, ringπ x * ringQ x y * ringD x y ^ 2 = 3 := by
    simp [ringQ, ringπ, ringD, Fin.sum_univ_three]; norm_num
  rw [jumpCurrentVariance, hSecond, hSeries, hQuad, ring_mean T hT]
  ring

/-- Non-vacuity witness: all hypotheses of the headline hold for the biased ring, and the
bound becomes `2 T² ≤ 3 T · T log 2`. -/
theorem ring_uncertainty (T : ℝ) (hT : 0 ≤ T) : 2 * T ^ 2 ≤ 3 * T * (T * Real.log 2) := by
  have h := markov_jump_current_uncertainty ringQ ringπ ringD 3 T ring_off ring_row ring_rev
    ring_pos ring_norm ring_stat ring_anti (by norm_num) hT
  rwa [ring_mean T hT, ring_variance T hT, ring_entropy] at h

end CoelestisTest.MarkovJumpCurrentUncertainty
