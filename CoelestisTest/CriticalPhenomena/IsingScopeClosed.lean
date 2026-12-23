import Coelestis.CriticalPhenomena.IsingScopeClosed

/-! Substantive witnesses for the finite-width CP-05 scope (CP-107). -/
namespace Coelestis.CriticalPhenomena
open Matrix Filter Topology

example (w : ℕ) (K : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : (Fin (w + 1) → Bool) → ℝ,
      (∀ i, 0 < v i) := by
  rcases ising_transfer_positive_eigenpair w K with ⟨r, hr, v, hv, _⟩
  exact ⟨r, hr, v, hv⟩

example : isingTransferSymmetric 0 0 (fun _ => false) (fun _ => false) = 1 := by
  simp [isingTransferSymmetric, isingTransferDiagonal]

/-- Known answer: at zero coupling every transfer entry is `1`, so the constant
vector is a positive eigenvector with eigenvalue `2 ^ (w + 1)`, the number of
row configurations. This witnesses the eigen-equation conjunct with a positive
vector and a positive eigenvalue. -/
example (w : ℕ) :
    isingTorusTransfer w 0 *ᵥ (fun _ => (1 : ℝ)) = ((2 : ℝ) ^ (w + 1)) • (fun _ => (1 : ℝ)) := by
  ext a
  simp [isingTorusTransfer, Matrix.mulVec, dotProduct]

/-- At zero coupling the scope-closed eigenvalue is pinned to `2 ^ (w + 1)`:
the eigen-equation with a positive eigenvector forces it. -/
example (w : ℕ) (r : ℝ) (v : (Fin (w + 1) → Bool) → ℝ) (hv : ∀ i, 0 < v i)
    (he : isingTorusTransfer w 0 *ᵥ v = r • v) : r = (2 : ℝ) ^ (w + 1) := by
  have hrow : ∀ a, r * v a = ∑ b, v b := by
    intro a
    have := congrFun he a
    simpa [isingTorusTransfer, Matrix.mulVec, dotProduct, eq_comm] using this
  have hsum : r * ∑ a, v a = (2 : ℝ) ^ (w + 1) * ∑ b, v b := by
    rw [Finset.mul_sum]
    simp [hrow]
  have hpos : 0 < ∑ b, v b := Finset.sum_pos (fun b _ => hv b) Finset.univ_nonempty
  exact mul_right_cancel₀ hpos.ne' hsum

example (w : ℕ) (K : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : (Fin (w + 1) → Bool) → ℝ,
      (∀ i, 0 < v i) ∧ isingTorusTransfer w K *ᵥ v = r • v ∧
      Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) /
        ((h : ℝ) + 1) / ((w : ℝ) + 1)) atTop
        (𝓝 (Real.log r / ((w : ℝ) + 1))) := by
  rcases ising_finite_width_pressure_scope_closed w K with ⟨r, hr, v, hv, he, hlim⟩
  exact ⟨r, hr, v, hv, he, hlim⟩

example (w : ℕ) (K : ℝ) :
    ∃ p : ℕ → ℝ, ∀ h : ℕ, p h =
      Real.log (isingTorusPartition w h K) / ((h : ℝ) + 1) / ((w : ℝ) + 1) := by
  exact ⟨fun h => Real.log (isingTorusPartition w h K) / ((h : ℝ) + 1) / ((w : ℝ) + 1),
    fun _ => rfl⟩

end Coelestis.CriticalPhenomena
