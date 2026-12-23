import CoelestisStatements.CriticalPhenomena.IsingPositiveEigenpair

/-!
# CP-05 · A uniform finite-height error for the Ising torus

A change of the target row changes only the vertical bonds. Hence the
columns of every positive power are comparable by the same factor,
independent of height. Averaging the comparison with a Perron vector
bounds the trace in both directions without a dimension prefactor.
-/

set_option autoImplicit false
open Matrix
open CondensedMatter (IsingModel)
namespace Coelestis.CriticalPhenomena

theorem ising_trace_column_bound {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (v : ι → ℝ) (r D : ℝ)
    (ht : ∀ i j, 0 ≤ T i j) (hv : ∀ i, 0 < v i) (he : T *ᵥ v = r • v)
    (hc : ∀ i j k, T i j ≤ D * T i k) (h : ℕ) :
    r^(h+1) ≤ D * trace (T^(h+1)) ∧ trace (T^(h+1)) ≤ D * r^(h+1) := by
  sorry

theorem ising_target_row_ratio (w : ℕ) (K : ℝ) (a b c : Fin (w+1) → Bool) :
    isingTorusTransfer w K a b ≤
      Real.exp (2 * |K| * ((w:ℝ)+1)) * isingTorusTransfer w K a c := by
  sorry

noncomputable def isingPeriodicPressure (w h : ℕ) (K : ℝ) : ℝ :=
  Real.log (isingTorusPartition w h K) / ((h:ℝ)+1) / ((w:ℝ)+1)

theorem ising_uniform_strip_error (w : ℕ) (K : ℝ) :
    ∃ p : ℝ, ∀ h : ℕ,
      |isingPeriodicPressure w h K - p| ≤ 2 * |K| / ((h:ℝ)+1) := by
  sorry

end Coelestis.CriticalPhenomena
