import CoelestisStatements.CriticalPhenomena.IsingStripPressure
import CoelestisStatements.CriticalPhenomena.IsingTransferSymmetric
set_option autoImplicit false
open Filter MeasureTheory
open scoped Matrix
open scoped Topology
namespace Coelestis.CriticalPhenomena
theorem isingPerron_iterated_pressure (K : ℝ) (hK : 0 < K)
    (r : ℕ → ℝ) (v : ∀ w : ℕ, (Fin (w + 1) → Bool) → ℝ)
    (hr : ∀ w, 0 < r w) (hv : ∀ w i, 0 < v w i)
    (he : ∀ w, Matrix.mulVec (isingTorusTransfer w K) (v w) = r w • v w)
    (hspec : ∀ w : ℕ,
      Real.log (r w) =
        ((w : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (w + 1),
          onsagerDispersion K (((j : ℝ) + 1 / 2) / ((w : ℝ) + 1))) :
    ∃ pressure : ℕ → ℝ,
      (∀ w, Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) /
        ((h : ℝ) + 1) / ((w : ℝ) + 1)) atTop (𝓝 (pressure w))) ∧
      Tendsto pressure atTop (𝓝 (Real.log (2 * Real.sinh (2 * K)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t))) := by sorry

/-- A positive eigenpair of the symmetric transfer, transported through the
diagonal gauge, controls the original finite-width pressure. -/
theorem ising_finite_width_pressure_eq_symmetric_positive_rate
    (w : ℕ) (K r : ℝ) (v : (Fin (w + 1) → Bool) → ℝ)
    (hr : 0 < r) (hv : ∀ i, 0 < v i)
    (he : isingTransferSymmetric w K *ᵥ v = r • v) :
    Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) / ((h : ℝ) + 1) /
      ((w : ℝ) + 1)) atTop (𝓝 (Real.log r / ((w : ℝ) + 1))) := by
  sorry
end Coelestis.CriticalPhenomena
