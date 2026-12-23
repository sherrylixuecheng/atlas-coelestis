import Coelestis.CriticalPhenomena.IsingPerronPressureAssembly

/-!
# CP-107 (part of CP-05) · Scope-closed finite-width Ising transfer pressure

The result assembles only the finite-width positive transfer eigenpair and the
height limit, and states the eigen-equation `T v = r v` for the same `r` that
gives the limit (CP-107, owner decision 2026-12-22). Width is fixed and finite, the transfer entries are strictly
positive, and the periodic spin sum is represented by its transfer trace. No
outer-width limit or Onsager formula is included.
-/
set_option autoImplicit false
open Matrix Filter MeasureTheory
open scoped Topology
namespace Coelestis.CriticalPhenomena

/-- At every fixed finite strip width, a positive eigenpair `(r, v)` of the
transfer matrix exists, and its eigenvalue `r` controls the periodic Ising
pressure as height tends to infinity. -/
theorem ising_finite_width_pressure_scope_closed (w : ℕ) (K : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : (Fin (w + 1) → Bool) → ℝ,
      (∀ i, 0 < v i) ∧ isingTorusTransfer w K *ᵥ v = r • v ∧
      Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) /
        ((h : ℝ) + 1) / ((w : ℝ) + 1)) atTop
        (𝓝 (Real.log r / ((w : ℝ) + 1))) := by
  obtain ⟨r, hr, v, hv, he⟩ := ising_transfer_positive_eigenpair w K
  exact ⟨r, hr, v, hv, he, isingStrip_pressure w K r v hr hv he⟩

end Coelestis.CriticalPhenomena
