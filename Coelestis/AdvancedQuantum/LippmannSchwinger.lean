import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# QA-08 · Lippmann–Schwinger equation and the Born series for weak potentials (proof)

Proofs of the statements in `CoelestisStatements/AdvancedQuantum/LippmannSchwinger.lean`, under
the same names. Catalogue id QA-08.

**Proof sketch.** Write `K = G₀ V` (composition of bounded operators). Because `E` is complete,
`E →L[ℂ] E` is a complete normed ring, so `‖K‖ < 1` makes the geometric (Neumann) series
`∑ Kⁿ` summable (Mathlib `summable_geometric_of_norm_lt_one`), and `(1 − K) ∑ Kⁿ = 1 =
(∑ Kⁿ)(1 − K)` (`mul_neg_geom_series`, `geom_series_mul_neg`). Applying the first identity to
`φ` shows that `ψ = (∑ Kⁿ) φ` solves `ψ = φ + K ψ`; applying the second to any solution `ψ`
(for which `(1 − K) ψ = φ`) shows `ψ = (∑ Kⁿ) φ`, hence uniqueness. The tail after `N` terms is
`∑ₙ K^{n+N+1}`, whose norm is at most `∑ₙ ‖K‖^{n+N+1} = ‖K‖^{N+1}/(1 − ‖K‖)`
(`norm_pow_le'`, `tsum_of_norm_bounded`); applying the tail to `φ` gives the vector bound, and
`N = 1` is the first Born approximation.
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
    HasSum (fun n : ℕ => (G₀ * V) ^ n) (bornSeries G₀ V) :=
  (summable_geometric_of_norm_lt_one hWeak).hasSum

/-- The partial sums `∑_{n ≤ N} (G₀ V)ⁿ` converge in operator norm to the Born series. -/
theorem tendsto_bornPartialSum (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1) :
    Tendsto (bornPartialSum G₀ V) atTop (𝓝 (bornSeries G₀ V)) :=
  ((bornSeries_hasSum G₀ V hWeak).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- The Born series is a right inverse of `1 − G₀ V`. -/
theorem one_sub_mul_bornSeries (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1) :
    (1 - G₀ * V) * bornSeries G₀ V = 1 :=
  mul_neg_geom_series _ hWeak

/-- The Born series is a left inverse of `1 − G₀ V`. -/
theorem bornSeries_mul_one_sub (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1) :
    bornSeries G₀ V * (1 - G₀ * V) = 1 :=
  geom_series_mul_neg _ hWeak

/-- **Existence.** `ψ = (∑ₙ (G₀ V)ⁿ) φ` solves the Lippmann–Schwinger equation
`ψ = φ + G₀ V ψ`. -/
theorem bornSeries_solves (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1) (φ : E) :
    bornSeries G₀ V φ = φ + G₀ (V (bornSeries G₀ V φ)) := by
  have h := congrArg (fun T : E →L[ℂ] E => T φ) (one_sub_mul_bornSeries G₀ V hWeak)
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] at h
  exact sub_eq_iff_eq_add.mp h

/-- **Uniqueness.** Every solution of `ψ = φ + G₀ V ψ` is the Born series applied to `φ`. -/
theorem lippmannSchwinger_unique (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1) (φ ψ : E)
    (hLS : ψ = φ + G₀ (V ψ)) : ψ = bornSeries G₀ V φ := by
  have h := congrArg (fun T : E →L[ℂ] E => T ψ) (bornSeries_mul_one_sub G₀ V hWeak)
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] at h
  have hφ : ψ - G₀ (V ψ) = φ := by rw [sub_eq_iff_eq_add]; exact hLS
  rw [hφ] at h
  exact h.symm

/-- **Lippmann–Schwinger equation for a weak potential.** If `‖G₀ V‖ < 1`, then for every
`φ` the equation `ψ = φ + G₀ V ψ` has exactly one solution. -/
theorem lippmannSchwinger_existsUnique (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1) (φ : E) :
    ∃! ψ : E, ψ = φ + G₀ (V ψ) :=
  ⟨bornSeries G₀ V φ, bornSeries_solves G₀ V hWeak φ,
    fun ψ hLS => lippmannSchwinger_unique G₀ V hWeak φ ψ hLS⟩

/-- The solution of the Lippmann–Schwinger equation is the sum of the vector Born series
`∑ₙ (G₀ V)ⁿ φ`. -/
theorem hasSum_born_apply (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1) (φ ψ : E)
    (hLS : ψ = φ + G₀ (V ψ)) : HasSum (fun n : ℕ => ((G₀ * V) ^ n) φ) ψ := by
  rw [lippmannSchwinger_unique G₀ V hWeak φ ψ hLS]
  exact (bornSeries_hasSum G₀ V hWeak).mapL (ContinuousLinearMap.apply ℂ E φ)

/-- **Operator tail bound.** `‖∑ₙ (G₀V)ⁿ − ∑_{n ≤ N} (G₀V)ⁿ‖ ≤ ‖G₀V‖^{N+1}/(1 − ‖G₀V‖)`. -/
theorem norm_bornSeries_sub_bornPartialSum_le (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1)
    (N : ℕ) :
    ‖bornSeries G₀ V - bornPartialSum G₀ V N‖ ≤ ‖G₀ * V‖ ^ (N + 1) / (1 - ‖G₀ * V‖) := by
  set K := G₀ * V
  have hsum : Summable (fun n : ℕ => K ^ n) := summable_geometric_of_norm_lt_one hWeak
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  have htail : bornSeries G₀ V - bornPartialSum G₀ V N = ∑' n : ℕ, K ^ (n + (N + 1)) := by
    rw [bornSeries, bornPartialSum, ← hsplit]; abel
  rw [htail, div_eq_mul_inv]
  have hg : HasSum (fun n : ℕ => ‖K‖ ^ (N + 1) * ‖K‖ ^ n) (‖K‖ ^ (N + 1) * (1 - ‖K‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg _) hWeak).mul_left _
  refine tsum_of_norm_bounded hg fun n => ?_
  calc ‖K ^ (n + (N + 1))‖ ≤ ‖K‖ ^ (n + (N + 1)) := norm_pow_le' _ (by omega)
    _ = ‖K‖ ^ (N + 1) * ‖K‖ ^ n := by rw [pow_add, mul_comm]

/-- **Error of the `N`-th Born approximation.** For the solution `ψ` of `ψ = φ + G₀ V ψ`,
`‖ψ − ∑_{n ≤ N} (G₀V)ⁿ φ‖ ≤ ‖G₀V‖^{N+1}/(1 − ‖G₀V‖) · ‖φ‖`. -/
theorem norm_lippmannSchwinger_sub_born_le (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1)
    (φ ψ : E) (hLS : ψ = φ + G₀ (V ψ)) (N : ℕ) :
    ‖ψ - ∑ n ∈ Finset.range (N + 1), ((G₀ * V) ^ n) φ‖ ≤
      ‖G₀ * V‖ ^ (N + 1) / (1 - ‖G₀ * V‖) * ‖φ‖ := by
  rw [lippmannSchwinger_unique G₀ V hWeak φ ψ hLS, ← sum_apply, ← bornPartialSum, ← sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_bornSeries_sub_bornPartialSum_le G₀ V hWeak N)
      (norm_nonneg _))

/-- **First Born approximation.** `‖ψ − (φ + G₀ V φ)‖ ≤ ‖G₀V‖²/(1 − ‖G₀V‖) · ‖φ‖`. -/
theorem norm_sub_firstBorn_le (G₀ V : E →L[ℂ] E) (hWeak : ‖G₀ * V‖ < 1)
    (φ ψ : E) (hLS : ψ = φ + G₀ (V ψ)) :
    ‖ψ - (φ + G₀ (V φ))‖ ≤ ‖G₀ * V‖ ^ 2 / (1 - ‖G₀ * V‖) * ‖φ‖ := by
  have h := norm_lippmannSchwinger_sub_born_le G₀ V hWeak φ ψ hLS 1
  simpa [Finset.sum_range_succ, pow_one] using h

end Coelestis.AdvancedQuantum
