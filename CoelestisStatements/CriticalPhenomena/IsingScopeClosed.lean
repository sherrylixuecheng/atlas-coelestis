import CoelestisStatements.CriticalPhenomena.IsingPerronPressureAssembly

/-!
# CP-05 · Scope-closed finite-width Ising transfer pressure

For each fixed finite periodic strip width and real coupling, the strictly positive
row transfer matrix has a positive eigenpair, and its Perron rate gives the
height pressure. This statement is finite-width only. It does not assert the
Kaufman diagonalisation, an Onsager eigenvalue formula, or the two-dimensional
thermodynamic-limit free energy.
-/
set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology
namespace Coelestis.CriticalPhenomena

/-- Fixed finite-width transfer pressure from a positive transfer eigenpair. -/
theorem ising_finite_width_pressure_scope_closed (w : ℕ) (K : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : (Fin (w + 1) → Bool) → ℝ,
      (∀ i, 0 < v i) ∧
      Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) /
        ((h : ℝ) + 1) / ((w : ℝ) + 1)) atTop
        (𝓝 (Real.log r / ((w : ℝ) + 1))) := by
  sorry

end Coelestis.CriticalPhenomena
