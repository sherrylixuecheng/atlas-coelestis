import CoelestisStatements.CriticalPhenomena.IsingPerronPressureAssembly

/-!
# CP-107 (part of CP-05) · Scope-closed finite-width Ising transfer pressure

For each fixed finite periodic strip width and real coupling, the strictly positive
row transfer matrix has a positive eigenpair `T v = r v` with `r > 0` and every
entry of `v` positive, and the logarithm of that same eigenvalue `r` gives the
height pressure. The eigen-equation is part of the conclusion (CP-107, owner
decision 2026-12-22), so `r` is the Perron eigenvalue of the transfer matrix and
not merely some rate. This statement is finite-width only. It does not assert the
Kaufman diagonalisation, an Onsager eigenvalue formula, or the two-dimensional
thermodynamic-limit free energy.
-/
set_option autoImplicit false
open Matrix Filter MeasureTheory
open scoped Topology
namespace Coelestis.CriticalPhenomena

/-- Fixed finite-width transfer pressure: a positive eigenpair `(r, v)` of the
periodic transfer matrix whose eigenvalue `r` is the height pressure rate. -/
theorem ising_finite_width_pressure_scope_closed (w : ℕ) (K : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : (Fin (w + 1) → Bool) → ℝ,
      (∀ i, 0 < v i) ∧ isingTorusTransfer w K *ᵥ v = r • v ∧
      Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) /
        ((h : ℝ) + 1) / ((w : ℝ) + 1)) atTop
        (𝓝 (Real.log r / ((w : ℝ) + 1))) := by
  sorry

end Coelestis.CriticalPhenomena
