import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Tracer correlation factor under geometric lag correlations (DD-10)

For discrete tracer jumps of one nonzero length `a`, assume that the mean cosine between
two jumps depends only on their separation `k`. Write `cₖ` for this mean at positive lag
and let `ρ` be the mean cosine between successive jumps. The geometric model assumes
`cₖ = ρ^k` for every `k > 0` and `|ρ| < 1`. Applying this lag law to a given vacancy
mechanism and lattice requires a separate physical justification.

Expanding the mean-square displacement for `n` jumps gives `n` diagonal terms of size
`a²`. Jump `j` (counting from zero) contributes two cross terms for each of its `j`
earlier jumps, with normalized value `cₖ` for the pair at lag `k`. For `n > 0`, the
normalized mean-square displacement is therefore the average over `0 ≤ j < n` of
one plus twice the sum of `cₖ` from `k = 1` through `j`. This file starts from that
scalar pair count. The geometric-series identity gives the infinite factor and the
Cesàro theorem gives the limit of the finite factors. The diagonal contribution is
included separately, so the supplied value `c₀` is unused. The model takes `ρ` as
input and indexes observations by tracer jump count.
-/

namespace Coelestis.DefectsDiffusion

open Filter
open scoped BigOperators Topology

set_option autoImplicit false

/-- The diagonal contribution plus twice the positive-lag correlation sum. -/
noncomputable def tracerCorrelationFactor (lag : ℕ → ℝ) : ℝ :=
  1 + 2 * ∑' k : ℕ, lag (k + 1)

/-- Normalized diagonal and pair contributions for the first `n` jumps, with `n > 0`.
At `n = 0` Lean's inverse gives the auxiliary value zero. -/
noncomputable def finiteTracerCorrelationFactor (lag : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (1 + 2 * ∑ k ∈ Finset.range j, lag (k + 1))

/-- Geometric positive-lag correlations converge absolutely and give the closed-form factor. -/
theorem tracerCorrelationFactor_eq_of_geometric (lag : ℕ → ℝ) (ρ : ℝ)
    (hlag : ∀ k : ℕ, lag (k + 1) = ρ ^ (k + 1)) (hρ : |ρ| < 1) :
    Summable (fun k : ℕ => |lag (k + 1)|) ∧
      tracerCorrelationFactor lag = (1 + ρ) / (1 - ρ) := by
  have hnorm : ‖ρ‖ < 1 := by simpa [Real.norm_eq_abs] using hρ
  have hGeom : Summable (fun k : ℕ => ρ ^ (k + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_norm_lt_one hnorm)
  have hρne : 1 - ρ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hρ).2)
  refine ⟨?_, ?_⟩
  · simpa only [hlag] using hGeom.abs
  · simp only [tracerCorrelationFactor, hlag]
    rw [geom_series_succ ρ hnorm, geom_series_eq_inverse ρ hnorm, Ring.inverse_eq_inv]
    field_simp [hρne]
    ring

/-- The normalized finite-jump pair sum tends to the same factor in the geometric model. -/
theorem tendsto_finiteTracerCorrelationFactor_of_geometric (lag : ℕ → ℝ) (ρ : ℝ)
    (hlag : ∀ k : ℕ, lag (k + 1) = ρ ^ (k + 1)) (hρ : |ρ| < 1) :
    Tendsto (finiteTracerCorrelationFactor lag) atTop (𝓝 ((1 + ρ) / (1 - ρ))) := by
  obtain ⟨hSum, hFactor⟩ := tracerCorrelationFactor_eq_of_geometric lag ρ hlag hρ
  have hPartial := hSum.of_abs.hasSum.tendsto_sum_nat
  have hRows := (tendsto_const_nhds (x := (1 : ℝ))).add (hPartial.const_mul (2 : ℝ))
  rw [← hFactor]
  exact hRows.cesaro

end Coelestis.DefectsDiffusion

/-!
## DD-10 · Geometric lag law from a direction chain with proportional mean drift

Theory: tracer correlation factor `f = (1 + ⟨cos θ⟩) / (1 − ⟨cos θ⟩)` for correlated tracer jumps.

The existing DD-10 theorems (`tracerCorrelationFactor_eq_of_geometric`,
`tendsto_finiteTracerCorrelationFactor_of_geometric`) assume the geometric lag law
`cₖ = ρ^k` (`hlag`). Here that law is derived.

Setting (finite model): jump vectors take values `v d` in a real inner product space `E`, for a
finite set `D` of directions, all of length `a ≠ 0`. The jump direction sequence is a Markov
chain with initial law `π` (`∑ π = 1`) and transition matrix `P`, so the mean cosine at lag `k` is
`cₖ = (∑_{d,d'} π d (P^k) d d' ⟪v d, v d'⟫) / a²` (`markovLagCorrelation`).

Assumption (`hDrift`): the mean next jump vector, given the current direction `d`, is `ρ • v d`.
For a cubic lattice this is what point-group symmetry gives, since the only vector fixed by the
stabilizer of a jump direction is a multiple of that direction; this module takes it as an
explicit hypothesis and does not derive it from the vacancy mechanism. Under `hDrift`, `ρ` is
the mean cosine between successive jumps.

Results: `∑_{d'} (P^k) d d' • v d' = ρ^k • v d` (`markov_drift_pow`), hence `cₖ = ρ^k`
(`markovLagCorrelation_eq_pow`), and the DD-10 correlation factor and its finite-jump limit with
`hlag` discharged (`tracerCorrelationFactor_eq_of_markov_drift`,
`tendsto_finiteTracerCorrelationFactor_of_markov_drift`).

Proof sketch: induction on `k` with `P^(k+1) = P^k * P`, exchanging the two finite sums; then
pair with `v d` and use `‖v d‖ = a`.

Not covered: the non-Markov memory of an actual vacancy mechanism beyond the one-step drift
condition, derivation of `hDrift` from lattice symmetry, and the computation of `ρ` for a given
lattice.

Catalogue id: DD-10. Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.DefectsDiffusion

open Filter
open scoped BigOperators Topology

set_option autoImplicit false

/-- Mean cosine at lag `k` of a Markov chain of jump directions with initial law `π`, transition
matrix `P`, jump vectors `v` and jump length `a`. -/
noncomputable def markovLagCorrelation {D E : Type*} [Fintype D] [DecidableEq D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (π : D → ℝ) (P : Matrix D D ℝ) (v : D → E) (a : ℝ) (k : ℕ) : ℝ :=
  (∑ d, ∑ d', π d * (P ^ k) d d' * inner ℝ (v d) (v d')) / a ^ 2

/-- Proportional one-step mean drift propagates: after `k` steps the mean jump vector is
`ρ^k • v d`. -/
theorem markov_drift_pow {D E : Type*} [Fintype D] [DecidableEq D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Matrix D D ℝ) (v : D → E) (ρ : ℝ)
    (hDrift : ∀ d, ∑ d', P d d' • v d' = ρ • v d) (k : ℕ) :
    ∀ d, ∑ d', (P ^ k) d d' • v d' = ρ ^ k • v d := by
  induction k with
  | zero =>
    intro d
    simp [Matrix.one_apply, ite_smul]
  | succ k ih =>
    intro d
    calc ∑ d'', (P ^ (k + 1)) d d'' • v d''
        = ∑ d'', (∑ d', (P ^ k) d d' * P d' d'') • v d'' := by
          simp only [pow_succ, Matrix.mul_apply]
      _ = ∑ d', (P ^ k) d d' • ∑ d'', P d' d'' • v d'' := by
          simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
          exact Finset.sum_comm
      _ = ∑ d', (P ^ k) d d' • (ρ • v d') := by
          simp only [hDrift]
      _ = ρ • ∑ d', (P ^ k) d d' • v d' := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun d' _ => smul_comm _ _ _
      _ = ρ ^ (k + 1) • v d := by
          rw [ih, smul_smul, ← pow_succ']

/-- **Geometric lag law.** Under the proportional mean drift the lag-`k` mean cosine is `ρ^k`. -/
theorem markovLagCorrelation_eq_pow {D E : Type*} [Fintype D] [DecidableEq D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (π : D → ℝ) (P : Matrix D D ℝ) (v : D → E) (a ρ : ℝ)
    (hπ : ∑ d, π d = 1) (hNorm : ∀ d, ‖v d‖ = a) (ha : a ≠ 0)
    (hDrift : ∀ d, ∑ d', P d d' • v d' = ρ • v d) (k : ℕ) :
    markovLagCorrelation π P v a k = ρ ^ k := by
  unfold markovLagCorrelation
  have hRow : ∀ d, ∑ d', π d * (P ^ k) d d' * inner ℝ (v d) (v d') =
      π d * ρ ^ k * a ^ 2 := by
    intro d
    calc ∑ d', π d * (P ^ k) d d' * inner ℝ (v d) (v d')
        = π d * inner ℝ (v d) (∑ d', (P ^ k) d d' • v d') := by
          rw [inner_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d' _ => ?_
          rw [real_inner_smul_right]
          ring
      _ = π d * ρ ^ k * a ^ 2 := by
          rw [markov_drift_pow P v ρ hDrift k d, real_inner_smul_right,
            real_inner_self_eq_norm_sq, hNorm]
          ring
  simp_rw [hRow]
  rw [← Finset.sum_mul, ← Finset.sum_mul, hπ, one_mul, mul_div_assoc,
    div_self (pow_ne_zero 2 ha), mul_one]

/-- DD-10 with the lag law derived: the correlation factor of the direction chain is
`(1 + ρ) / (1 − ρ)`, with absolutely summable positive-lag correlations. -/
theorem tracerCorrelationFactor_eq_of_markov_drift {D E : Type*} [Fintype D] [DecidableEq D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (π : D → ℝ) (P : Matrix D D ℝ) (v : D → E) (a ρ : ℝ)
    (hπ : ∑ d, π d = 1) (hNorm : ∀ d, ‖v d‖ = a) (ha : a ≠ 0)
    (hDrift : ∀ d, ∑ d', P d d' • v d' = ρ • v d) (hρ : |ρ| < 1) :
    Summable (fun k : ℕ => |markovLagCorrelation π P v a (k + 1)|) ∧
      tracerCorrelationFactor (markovLagCorrelation π P v a) = (1 + ρ) / (1 - ρ) :=
  tracerCorrelationFactor_eq_of_geometric _ ρ
    (fun k => markovLagCorrelation_eq_pow π P v a ρ hπ hNorm ha hDrift (k + 1)) hρ

/-- DD-10 with the lag law derived: the finite-jump factors tend to `(1 + ρ) / (1 − ρ)`. -/
theorem tendsto_finiteTracerCorrelationFactor_of_markov_drift {D E : Type*} [Fintype D]
    [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (π : D → ℝ) (P : Matrix D D ℝ) (v : D → E) (a ρ : ℝ)
    (hπ : ∑ d, π d = 1) (hNorm : ∀ d, ‖v d‖ = a) (ha : a ≠ 0)
    (hDrift : ∀ d, ∑ d', P d d' • v d' = ρ • v d) (hρ : |ρ| < 1) :
    Tendsto (finiteTracerCorrelationFactor (markovLagCorrelation π P v a)) atTop
      (𝓝 ((1 + ρ) / (1 - ρ))) :=
  tendsto_finiteTracerCorrelationFactor_of_geometric _ ρ
    (fun k => markovLagCorrelation_eq_pow π P v a ρ hπ hNorm ha hDrift (k + 1)) hρ

end Coelestis.DefectsDiffusion

/-!
## The one-step drift condition from lattice symmetry

Here `hDrift` is derived from the symmetry of the lattice. A family of maps `act g` permutes
the jump directions and linear maps `R g` act on the jump vectors compatibly,
`v (act g d) = R g (v d)`. The transition matrix is invariant, `P (g d) (g d') = P d d'`, and the
symmetries act transitively on directions. The only vectors fixed by every symmetry that fixes
a direction `d` are multiples of `v d`. Cubic lattices have this line-stabilizer property.
Then the mean next jump `m d = ∑_{d'} P d d' v d'` is equivariant, so it is fixed by the
stabilizer of `d` and is a multiple of `v d`. Transitivity makes the factor independent of `d`
(`markov_drift_of_symmetry`). With `hDrift` derived, the factor is the one-step mean cosine
`c₁`, and `f = (1 + c₁)/(1 − c₁)` (`tracerCorrelationFactor_eq_of_symmetry`).
Not covered: the Markov property itself, a proof of the line-stabilizer property for a
specific lattice, and the value of `c₁` for a given vacancy mechanism.
Written by Claude Opus 5.5 medium (2026-12-25).
-/

namespace Coelestis.DefectsDiffusion

open Filter
open scoped BigOperators Topology

set_option autoImplicit false

/-- **Drift from symmetry.** An invariant transition matrix on a lattice whose symmetries act
transitively on jump directions and fix only the line of each direction has proportional
one-step mean drift. -/
theorem markov_drift_of_symmetry {D E G : Type*} [Fintype D] [DecidableEq D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Matrix D D ℝ) (v : D → E) (act : G → D → D) (R : G → E →ₗ[ℝ] E)
    (hv : ∀ g d, v (act g d) = R g (v d))
    (hP : ∀ g d d', P (act g d) (act g d') = P d d')
    (hBij : ∀ g, Function.Bijective (act g))
    (hTrans : ∀ d d', ∃ g, act g d = d')
    (hStab : ∀ d (w : E), (∀ g, act g d = d → R g w = w) → ∃ c : ℝ, w = c • v d)
    (d₀ : D) :
    ∃ ρ : ℝ, ∀ d, ∑ d', P d d' • v d' = ρ • v d := by
  -- the mean next jump is equivariant
  have hEquiv : ∀ g d, ∑ d', P (act g d) d' • v d' = R g (∑ d', P d d' • v d') := by
    intro g d
    rw [map_sum]
    calc ∑ d', P (act g d) d' • v d'
        = ∑ d'', P (act g d) (act g d'') • v (act g d'') :=
          ((hBij g).sum_comp (fun d' => P (act g d) d' • v d')).symm
      _ = ∑ d'', R g (P d d'' • v d'') := by
          refine Finset.sum_congr rfl fun d'' _ => ?_
          rw [hP, hv, map_smul]
  have hLine : ∀ d, ∃ c : ℝ, ∑ d', P d d' • v d' = c • v d := fun d =>
    hStab d _ fun g hg => by rw [← hEquiv, hg]
  obtain ⟨ρ, hρ⟩ := hLine d₀
  refine ⟨ρ, fun d => ?_⟩
  obtain ⟨g, rfl⟩ := hTrans d₀ d
  rw [hEquiv, hρ, map_smul, hv]

/-- **DD-10 from lattice symmetry.** For an invariant Markov chain of jump directions on a
lattice with the line-stabilizer property, the positive-lag correlations are absolutely summable
and `f = (1 + c₁)/(1 − c₁)`, where `c₁` is the one-step mean cosine and `|c₁| < 1`. -/
theorem tracerCorrelationFactor_eq_of_symmetry {D E G : Type*} [Fintype D] [DecidableEq D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (π : D → ℝ) (P : Matrix D D ℝ) (v : D → E) (a : ℝ) (act : G → D → D)
    (R : G → E →ₗ[ℝ] E)
    (hπ : ∑ d, π d = 1) (hNorm : ∀ d, ‖v d‖ = a) (ha : a ≠ 0)
    (hv : ∀ g d, v (act g d) = R g (v d))
    (hP : ∀ g d d', P (act g d) (act g d') = P d d')
    (hBij : ∀ g, Function.Bijective (act g))
    (hTrans : ∀ d d', ∃ g, act g d = d')
    (hStab : ∀ d (w : E), (∀ g, act g d = d → R g w = w) → ∃ c : ℝ, w = c • v d)
    (d₀ : D) (hρ : |markovLagCorrelation π P v a 1| < 1) :
    Summable (fun k : ℕ => |markovLagCorrelation π P v a (k + 1)|) ∧
      tracerCorrelationFactor (markovLagCorrelation π P v a) =
        (1 + markovLagCorrelation π P v a 1) / (1 - markovLagCorrelation π P v a 1) := by
  obtain ⟨ρ, hDrift⟩ := markov_drift_of_symmetry P v act R hv hP hBij hTrans hStab d₀
  have hc₁ : markovLagCorrelation π P v a 1 = ρ := by
    rw [markovLagCorrelation_eq_pow π P v a ρ hπ hNorm ha hDrift 1, pow_one]
  rw [hc₁] at hρ ⊢
  exact tracerCorrelationFactor_eq_of_markov_drift π P v a ρ hπ hNorm ha hDrift hρ

end Coelestis.DefectsDiffusion
