import Coelestis.CriticalPhenomena.IsingScopeClosed

/-! Substantive witnesses for the finite-width CP-05 scope. -/
namespace Coelestis.CriticalPhenomena

example (w : ℕ) (K : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : (Fin (w + 1) → Bool) → ℝ,
      (∀ i, 0 < v i) := by
  exact ising_transfer_positive_eigenpair w K

example : isingTransferSymmetric 0 0 (fun _ => false) (fun _ => false) = 1 := by
  simp [isingTransferSymmetric, isingTransferDiagonal]

example (w : ℕ) (K : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : (Fin (w + 1) → Bool) → ℝ,
      (∀ i, 0 < v i) ∧
      Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) /
        ((h : ℝ) + 1) / ((w : ℝ) + 1)) atTop
        (𝓝 (Real.log r / ((w : ℝ) + 1))) := by
  exact ising_finite_width_pressure_scope_closed w K

example (w : ℕ) (K : ℝ) :
    ∃ p : ℕ → ℝ, ∀ h : ℕ, p h =
      Real.log (isingTorusPartition w h K) / ((h : ℝ) + 1) / ((w : ℝ) + 1) := by
  exact ⟨fun h => Real.log (isingTorusPartition w h K) / ((h : ℝ) + 1) / ((w : ℝ) + 1),
    fun _ => rfl⟩

end Coelestis.CriticalPhenomena
