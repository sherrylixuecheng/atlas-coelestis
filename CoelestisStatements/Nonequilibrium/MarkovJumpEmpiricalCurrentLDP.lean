import CoelestisStatements.Nonequilibrium.MarkovJumpCurrentAsymptoticParabola

/-!
# NE-16 · Large deviations of a stationary scalar Markov jump current

Setting: a finite irreducible continuous-time generator with reciprocal transitions,
a normalized stationary law and an antisymmetric current increment of nonzero stationary mean.
The uniformization rate is above all escape rates. The time-`T` scalar current law is the
Poisson mixture of finite path laws pushed forward under accumulated current divided by `T`.

The limit of the scaled logarithmic moment generating function is differentiable. Its
Legendre transform gives a good rate for the open- and closed-set large-deviation estimates.
Its upper bound is the dissipative parabola in Gingrich et al.,
[PRL 116, 120601 (2016)](https://arxiv.org/pdf/1512.02212), Eq. (4).

Proof sketch: the tilted semigroup has a positive simple eigenline. Normalized eigenvectors
vary continuously, and the left eigenvector identifies the derivative. Exponential tilting
gives interval bounds at each saddle point. Exponential tightness and finite subcovers
then give the closed-set upper bound. The statement concerns the scalar law at each time.

Catalogue id: NE-16. Drafted by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal Matrix Topology
open MeasureTheory Filter Set

namespace Coelestis.Nonequilibrium

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weight of one discrete path under the initial distribution and transition matrix. -/
noncomputable def markovJumpPathWeight (P : Matrix V V ℝ) (μ : V → ℝ) {n : ℕ}
    (p : Fin (n + 1) → V) : ℝ :=
  μ (p 0) * ∏ k : Fin n, P (p k.castSucc) (p k.succ)

/-- Sum of the signed increments along one discrete path. -/
noncomputable def markovJumpPathCurrent (d : V → V → ℝ) {n : ℕ}
    (p : Fin (n + 1) → V) : ℝ :=
  ∑ k : Fin n, d (p k.castSucc) (p k.succ)

/-- The law of the empirical current at time `T`, formed by Poisson mixing of the
finite path measures. An escape-rate bound ensures the path weights are probabilities. -/
noncomputable def uniformizedEmpiricalCurrentLaw (Q : Matrix V V ℝ) (μ : V → ℝ)
    (d : V → V → ℝ) (Λ T : ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ =>
    Measure.sum fun p : Fin (n + 1) → V =>
      ((ProbabilityTheory.poissonMeasure (Real.toNNReal (Λ * T)) {n}) *
        ENNReal.ofReal (markovJumpPathWeight (uniformizedKernel Q Λ) μ p)) •
        Measure.dirac (markovJumpPathCurrent d p / T)

/-- The exponential moment of the empirical-current law is the uniformized tilted moment. -/
theorem uniformized_empirical_current_lintegral_exp
    (Q : Matrix V V ℝ) (μ : V → ℝ) (d : V → V → ℝ) (Λ T θ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y)
    (hμ : ∀ x, 0 ≤ μ x) (hAnti : ∀ x y, d y x = -d x y)
    (hΛ : 0 < Λ) (hEsc : ∀ x, -Q x x ≤ Λ) (hT : 0 < T) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (θ * T * x))
      ∂(uniformizedEmpiricalCurrentLaw Q μ d Λ T)) =
      ENNReal.ofReal (jumpCurrentExpect Q μ d Λ T (fun s => Real.exp (θ * s))) := by
  sorry

theorem uniformized_empirical_current_isProbabilityMeasure
    (Q : Matrix V V ℝ) (μ : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hμ : ∀ x, 0 ≤ μ x) (hNorm : ∑ x, μ x = 1)
    (hAnti : ∀ x y, d y x = -d x y)
    (hΛ : 0 < Λ) (hEsc : ∀ x, -Q x x ≤ Λ) (hT : 0 < T) :
    IsProbabilityMeasure (uniformizedEmpiricalCurrentLaw Q μ d Λ T) := by
  sorry

/-- The actual scaled log MGF is differentiable at every real tilt. -/
theorem markov_jump_current_scaled_log_mgf_differentiable
    (Q : Matrix V V ℝ) (μ : V → ℝ) (d : V → V → ℝ) (Λ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y)
    (hIrr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hμ : ∀ x, 0 ≤ μ x) (hNorm : ∑ x, μ x = 1)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) :
    ∃ cgf : ℝ → ℝ, Differentiable ℝ cgf ∧ ∀ θ : ℝ,
      Tendsto (fun T =>
        Real.log (jumpCurrentExpect Q μ d Λ T (fun s => Real.exp (θ * s))) / T)
        atTop (𝓝 (cgf θ)) := by
  sorry

/-- The stationary scalar empirical current has open- and closed-set large-deviation bounds
with a rate function bounded above by the dissipation parabola. -/
theorem markov_jump_empirical_current_rate_parabola
    (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hIrr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x)
    (hNorm : ∑ x, π x = 1) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hEsc : ∀ x, -Q x x ≤ Λ)
    (hj : (∑ x, ∑ y, π x * Q x y * d x y) ≠ 0) :
    let j := ∑ x, ∑ y, π x * Q x y * d x y
    ∃ cgf : ℝ → ℝ,
      Differentiable ℝ cgf ∧
      (∀ θ : ℝ, Tendsto
        (fun T => Real.log (jumpCurrentExpect Q π d Λ T (fun s => Real.exp (θ * s))) / T)
        atTop (𝓝 (cgf θ))) ∧
      let I (a : ℝ) := sSup (Set.range fun θ : ℝ => θ * a - cgf θ)
      (∀ a, 0 ≤ I a ∧ I a ≤ markovEntropyRate Q π * (a - j) ^ 2 / (4 * j ^ 2)) ∧
      (∀ r : ℝ, IsCompact {a : ℝ | I a ≤ r}) ∧
      (∀ (G : Set ℝ), IsOpen G → ∀ a ∈ G, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
        ENNReal.ofReal (Real.exp (-T * (I a + ε))) ≤ uniformizedEmpiricalCurrentLaw Q π d Λ T G) ∧
      (∀ (F : Set ℝ), IsClosed F → ∀ B : ℝ, (∀ a ∈ F, B ≤ I a) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
          uniformizedEmpiricalCurrentLaw Q π d Λ T F ≤ ENNReal.ofReal (Real.exp (-T * (B - ε)))) := by
  sorry

end Coelestis.Nonequilibrium
