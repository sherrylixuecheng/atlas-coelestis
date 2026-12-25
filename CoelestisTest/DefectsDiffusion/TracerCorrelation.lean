import Coelestis.DefectsDiffusion.TracerCorrelation
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for DD-10 · Tracer correlation factor

The model admits alternating correlation at successive lags. With parameter −1/2,
the three-jump factor is 1/2 by direct evaluation, and the limiting formula gives 1/3.
With zero positive-lag correlations the factor is one.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion

/-- A nonzero and negative parameter satisfies the geometric model assumptions. -/
example : ∃ lag : ℕ → ℝ,
    (∀ k : ℕ, lag (k + 1) = (-1 / 2 : ℝ) ^ (k + 1)) ∧ |(-1 / 2 : ℝ)| < 1 :=
  ⟨fun k => (-1 / 2 : ℝ) ^ k, fun _ => rfl, by norm_num⟩

/-- The finite factor counts two first-lag pairs and one second-lag pair. -/
example : finiteTracerCorrelationFactor (fun k => (-1 / 2 : ℝ) ^ k) 3 = 1 / 2 := by
  norm_num [finiteTracerCorrelationFactor, Finset.sum_range_succ]

/-- Zero lag correlations recover the uncorrelated normalization. -/
example : tracerCorrelationFactor (fun _ => 0) = 1 := by
  simp [tracerCorrelationFactor]

/-- The infinite factor is reduced by negative successive-jump correlation. -/
example : tracerCorrelationFactor (fun k => (-1 / 2 : ℝ) ^ k) = 1 / 3 := by
  rw [(tracerCorrelationFactor_eq_of_geometric _ (-1 / 2) (fun _ => rfl) (by norm_num)).2]
  norm_num

end Coelestis.DefectsDiffusion.Test

/-!
## Tests for DD-10 · Geometric lag law from a direction chain

A one-dimensional two-direction chain: jumps `+1` and `−1`, a jump repeats its direction with
probability `3/4`, so the mean next jump is `(3/4 − 1/4) • v d = (1/2) • v d` and `ρ = 1/2`.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

/-- Two-direction transition matrix: repeat with probability `3/4`. -/
noncomputable def dd10P : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]

/-- Jump vectors `+1` and `−1` in `ℝ`. -/
def dd10V : Fin 2 → ℝ := ![1, -1]

theorem dd10Drift : ∀ d, ∑ d', dd10P d d' • dd10V d' = (1 / 2 : ℝ) • dd10V d := by
  intro d
  fin_cases d <;> norm_num [dd10P, dd10V, Fin.sum_univ_two]

theorem dd10Norm : ∀ d, ‖dd10V d‖ = 1 := by
  intro d
  fin_cases d <;> norm_num [dd10V]

theorem dd10π : ∑ d : Fin 2, (fun _ => (1 / 2 : ℝ)) d = 1 := by
  norm_num [Fin.sum_univ_two]

/-- Non-vacuity: all hypotheses hold together, and the lag-2 mean cosine is `1/4`. -/
example : markovLagCorrelation (fun _ => (1 / 2 : ℝ)) dd10P dd10V 1 2 = 1 / 4 := by
  rw [markovLagCorrelation_eq_pow _ dd10P dd10V 1 (1 / 2) dd10π dd10Norm one_ne_zero dd10Drift 2]
  norm_num

/-- Known answer: `ρ = 1/2` gives the correlation factor `(1 + 1/2)/(1 − 1/2) = 3`. -/
example : tracerCorrelationFactor (markovLagCorrelation (fun _ => (1 / 2 : ℝ)) dd10P dd10V 1) = 3 := by
  rw [(tracerCorrelationFactor_eq_of_markov_drift _ dd10P dd10V 1 (1 / 2) dd10π dd10Norm
    one_ne_zero dd10Drift (by norm_num [abs_of_pos])).2]
  norm_num

end Coelestis.DefectsDiffusion

/-!
## Tests for the drift-from-symmetry derivation (DD-10)

Witness: the one-dimensional lattice with jumps `v = (1, −1)`, symmetries `d ↦ g + d` on `Fin 2`
acting on `ℝ` by `±1`, and the invariant transition matrix with return probability `1/4`
(`P d d = 1/4`, `P d d' = 3/4` for `d ≠ d'`). Known answer: the one-step mean cosine is
`1/4 − 3/4 = −1/2`, so `f = (1 − 1/2)/(1 + 1/2) = 1/3`.
Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.DefectsDiffusion.SymmetryTest

open Coelestis.DefectsDiffusion

/-- Jump vectors of the one-dimensional lattice. -/
def v1 : Fin 2 → ℝ := ![1, -1]

/-- Invariant transition matrix with return probability `1/4`. -/
noncomputable def P1 : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, 3 / 4; 3 / 4, 1 / 4]

/-- The symmetry `g` acts on jump vectors by `+1` or `−1`. -/
noncomputable def R1 (g : Fin 2) : ℝ →ₗ[ℝ] ℝ := (if g = 0 then (1 : ℝ) else -1) • LinearMap.id

/-- Uniform initial law. -/
noncomputable def π1 : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem hv1 : ∀ g d, v1 (g + d) = R1 g (v1 d) := by
  intro g d; fin_cases g <;> fin_cases d <;> norm_num [v1, R1]

theorem hP1 : ∀ g d d', P1 (g + d) (g + d') = P1 d d' := by
  intro g d d'; fin_cases g <;> fin_cases d <;> fin_cases d' <;> simp [P1] <;> rfl

theorem hStab1 : ∀ d (w : ℝ), (∀ g : Fin 2, g + d = d → R1 g w = w) → ∃ c : ℝ, w = c • v1 d := by
  intro d w _
  refine ⟨w * v1 d, ?_⟩
  fin_cases d <;> simp [v1]

/-- Known answer: the one-step mean cosine is `−1/2`. -/
theorem c1_eq : markovLagCorrelation π1 P1 v1 1 1 = -1 / 2 := by
  simp [markovLagCorrelation, Fin.sum_univ_two, π1, P1, v1]
  norm_num

/-- Non-vacuity and known answer: every hypothesis holds and `f = 1/3`. -/
example : tracerCorrelationFactor (markovLagCorrelation π1 P1 v1 1) = 1 / 3 := by
  have h := (tracerCorrelationFactor_eq_of_symmetry π1 P1 v1 1 (fun g d => g + d) R1
    (by simp [π1, Fin.sum_univ_two]; norm_num)
    (fun d => by fin_cases d <;> simp [v1]) one_ne_zero hv1 hP1
    (fun g => (Equiv.addLeft g).bijective)
    (fun d d' => ⟨d' - d, sub_add_cancel d' d⟩) hStab1 0
    (by rw [c1_eq]; norm_num [abs_of_neg])).2
  rw [h, c1_eq]; norm_num
