import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# QA-08 · Lippmann–Schwinger equation and the Born series for weak potentials (statement)

**Theory.** Lippmann and Schwinger (1950): a scattering state `ψ` at fixed energy solves the
integral equation `ψ = φ + G₀ V ψ`, where `φ` is the incoming free state, `G₀` the free resolvent
(free Green's operator) at that energy and `V` the potential. Iterating the equation gives the
Born series `ψ = ∑ₙ (G₀ V)ⁿ φ = φ + G₀ V φ + G₀ V G₀ V φ + …`; its first two terms are the first
Born approximation. For a weak potential, `‖G₀ V‖ < 1`, the Born series converges and is the
unique solution (Neumann series).

**Setting (abstract operator form).** A complex Banach space `E` (`NormedSpace ℂ E`,
`CompleteSpace E`) and bounded operators `G₀ V : E →L[ℂ] E` at one fixed energy; `G₀ * V` is the
composition `G₀ ∘ V`, and operator norms are Mathlib's.

**Assumptions** (explicit hypotheses).
* `hWeak : ‖G₀ * V‖ < 1` (weak potential).
* `hLS : ψ = φ + G₀ (V ψ)` where a solution is assumed.

**Results.**
* `bornSeries_hasSum`, `tendsto_bornPartialSum`: the Born series `∑ₙ (G₀ V)ⁿ` converges in
  operator norm.
* `one_sub_mul_bornSeries`, `bornSeries_mul_one_sub`: its sum inverts `1 − G₀ V`.
* `bornSeries_solves`, `lippmannSchwinger_unique`, `lippmannSchwinger_existsUnique`: for every
  `φ` the Lippmann–Schwinger equation has exactly one solution, `ψ = (∑ₙ (G₀ V)ⁿ) φ`.
* `hasSum_born_apply`: that solution is the sum of the vector series `∑ₙ (G₀ V)ⁿ φ`.
* `norm_bornSeries_sub_bornPartialSum_le`, `norm_lippmannSchwinger_sub_born_le`: tail bounds
  `‖G₀V‖^{N+1}/(1 − ‖G₀V‖)` (operator) and the same times `‖φ‖` (vector).
* `norm_sub_firstBorn_le`: the first Born approximation `φ + G₀ V φ` has error at most
  `‖G₀V‖²/(1 − ‖G₀V‖) · ‖φ‖`.

**Not covered here.** The construction of the free resolvent `G₀ = (E − H₀ ± i0)⁻¹` of a
Schrödinger operator and its boundedness on weighted spaces, the limiting absorption principle
(`ε → 0`), unbounded potentials, the on-shell scattering amplitude and T-matrix, and convergence
of the Born series beyond `‖G₀ V‖ < 1` (for example via the spectral radius or at high energy).
`G₀` and `V` are arbitrary bounded operators here; no physical property of them is used.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/AdvancedQuantum/LippmannSchwinger.lean` under the same names.
-/

open Filter Topology

namespace Coelestis.AdvancedQuantum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The Born series `∑ₙ (G₀ V)ⁿ` as a bounded operator (a `tsum` in operator norm; it is the
junk value `0` when the series does not converge). -/
noncomputable def bornSeries (G₀ V : E →L[ℂ] E) : E →L[ℂ] E :=
  ∑' n : ℕ, (G₀ * V) ^ n

/-- The `N`-th partial sum `∑_{n ≤ N} (G₀ V)ⁿ` of the Born series (the `N`-th Born
approximation operator). -/
def bornPartialSum (G₀ V : E →L[ℂ] E) (N : ℕ) : E →L[ℂ] E :=
  ∑ n ∈ Finset.range (N + 1), (G₀ * V) ^ n

/-- **Convergence of the Born series in operator norm.** If `‖G₀ V‖ < 1`, the series
`∑ₙ (G₀ V)ⁿ` converges in `E →L[ℂ] E` to `bornSeries G₀ V`. -/
theorem bornSeries_hasSum (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1) :
    HasSum (fun n : ℕ => (G₀ * V) ^ n) (bornSeries G₀ V) := by
  sorry

/-- The partial sums `∑_{n ≤ N} (G₀ V)ⁿ` converge in operator norm to the Born series. -/
theorem tendsto_bornPartialSum (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1) :
    Tendsto (bornPartialSum G₀ V) atTop (𝓝 (bornSeries G₀ V)) := by
  sorry

/-- The Born series is a right inverse of `1 − G₀ V`. -/
theorem one_sub_mul_bornSeries (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1) :
    (1 - G₀ * V) * bornSeries G₀ V = 1 := by
  sorry

/-- The Born series is a left inverse of `1 − G₀ V`. -/
theorem bornSeries_mul_one_sub (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1) :
    bornSeries G₀ V * (1 - G₀ * V) = 1 := by
  sorry

/-- **Existence.** `ψ = (∑ₙ (G₀ V)ⁿ) φ` solves the Lippmann–Schwinger equation
`ψ = φ + G₀ V ψ`. -/
theorem bornSeries_solves (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1) (φ : E) :
    bornSeries G₀ V φ = φ + G₀ (V (bornSeries G₀ V φ)) := by
  sorry

/-- **Uniqueness.** Every solution of `ψ = φ + G₀ V ψ` is the Born series applied to `φ`. -/
theorem lippmannSchwinger_unique (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1) (φ ψ : E)
    (hLS : ψ = φ + G₀ (V ψ)) : ψ = bornSeries G₀ V φ := by
  sorry

/-- **Lippmann–Schwinger equation for a weak potential.** If `‖G₀ V‖ < 1`, then for every
`φ` the equation `ψ = φ + G₀ V ψ` has exactly one solution. -/
theorem lippmannSchwinger_existsUnique (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1) (φ : E) :
    ∃! ψ : E, ψ = φ + G₀ (V ψ) := by
  sorry

/-- The solution of the Lippmann–Schwinger equation is the sum of the vector Born series
`∑ₙ (G₀ V)ⁿ φ`. -/
theorem hasSum_born_apply (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1) (φ ψ : E)
    (hLS : ψ = φ + G₀ (V ψ)) : HasSum (fun n : ℕ => ((G₀ * V) ^ n) φ) ψ := by
  sorry

/-- **Operator tail bound.** `‖∑ₙ (G₀V)ⁿ − ∑_{n ≤ N} (G₀V)ⁿ‖ ≤ ‖G₀V‖^{N+1}/(1 − ‖G₀V‖)`. -/
theorem norm_bornSeries_sub_bornPartialSum_le (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1)
    (N : ℕ) :
    ‖bornSeries G₀ V - bornPartialSum G₀ V N‖ ≤ ‖G₀ * V‖ ^ (N + 1) / (1 - ‖G₀ * V‖) := by
  sorry

/-- **Error of the `N`-th Born approximation.** For the solution `ψ` of `ψ = φ + G₀ V ψ`,
`‖ψ − ∑_{n ≤ N} (G₀V)ⁿ φ‖ ≤ ‖G₀V‖^{N+1}/(1 − ‖G₀V‖) · ‖φ‖`. -/
theorem norm_lippmannSchwinger_sub_born_le (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1)
    (φ ψ : E) (hLS : ψ = φ + G₀ (V ψ)) (N : ℕ) :
    ‖ψ - ∑ n ∈ Finset.range (N + 1), ((G₀ * V) ^ n) φ‖ ≤
      ‖G₀ * V‖ ^ (N + 1) / (1 - ‖G₀ * V‖) * ‖φ‖ := by
  sorry

/-- **First Born approximation.** `‖ψ − (φ + G₀ V φ)‖ ≤ ‖G₀V‖²/(1 − ‖G₀V‖) · ‖φ‖`. -/
theorem norm_sub_firstBorn_le (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1)
    (φ ψ : E) (hLS : ψ = φ + G₀ (V ψ)) :
    ‖ψ - (φ + G₀ (V φ))‖ ≤ ‖G₀ * V‖ ^ 2 / (1 - ‖G₀ * V‖) * ‖φ‖ := by
  sorry

end Coelestis.AdvancedQuantum
