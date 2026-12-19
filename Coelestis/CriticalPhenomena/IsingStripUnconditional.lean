import Coelestis.CriticalPhenomena.IsingStripPressure
import Coelestis.CriticalPhenomena.IsingPositiveEigenpair

/-!
# CP-05 · Existence of the strip-pressure function

For each fixed cyclic width the positive eigenpair gives a height limit
of the actual periodic spin partition function. At zero coupling its
eigenvalue is the number of row configurations. The positive-coupling
finite-width spectral evaluation and the joint thermodynamic limit
require further arguments.
-/

set_option autoImplicit false
open Filter Matrix
open scoped Topology

namespace Coelestis.CriticalPhenomena

theorem ising_strip_pressure_exists (w : ℕ) (K : ℝ) :
    ∃ p : ℝ,
      Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) / ((h : ℝ) + 1) /
        ((w : ℝ) + 1)) atTop (𝓝 p) := by
  obtain ⟨r, hr, v, hv, he⟩ := ising_transfer_positive_eigenpair w K
  exact ⟨_, isingStrip_pressure w K r v hr hv he⟩

theorem ising_strip_pressure_zero_coupling (w : ℕ) :
    Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h 0) / ((h : ℝ) + 1) /
      ((w : ℝ) + 1)) atTop (𝓝 (Real.log 2)) := by
  have hv : ∀ _ : Fin (w + 1) → Bool, 0 < (1 : ℝ) := fun _ => zero_lt_one
  have hr : 0 < (2 : ℝ) ^ (w + 1) := by positivity
  have he : isingTorusTransfer w 0 *ᵥ (fun _ => (1 : ℝ)) =
      ((2 : ℝ) ^ (w + 1)) • (fun _ => (1 : ℝ)) := by
    ext i
    simp [isingTorusTransfer, Matrix.mulVec, dotProduct, Fintype.card_fun]
  have h := isingStrip_pressure w 0 ((2 : ℝ) ^ (w + 1)) (fun _ => 1) hr hv he
  have hp : Real.log ((2 : ℝ) ^ (w + 1)) / ((w : ℝ) + 1) = Real.log 2 := by
    rw [Real.log_pow]
    push_cast
    exact mul_div_cancel_left₀ _ (by positivity : (w : ℝ) + 1 ≠ 0)
  rwa [hp] at h

end Coelestis.CriticalPhenomena