import Coelestis.CriticalPhenomena.IsingStripPressure
import Coelestis.CriticalPhenomena.IsingTransferSymmetric
import Coelestis.CriticalPhenomena.IsingPositiveEigenpair

/-!
# CP-05 · Perron transfer-matrix pressure assembly

This assembly follows the human Onsager/Kaufman route: the periodic spin sum is a
transfer-matrix trace, a positive Perron eigenpair controls its long-height
exponential rate, and the supplied Onsager spectral identity controls the outer
width limit. The construction of the eigenpair and the diagonalization formula
remain explicit inputs. See Onsager's 1944 square-lattice solution.
Human route: Onsager, Phys. Rev. 65 (1944), and Kaufman's transfer-matrix
decomposition, summarized at https://arxiv.org/pdf/1103.3347.
-/

set_option autoImplicit false
open Filter MeasureTheory
open scoped Matrix
open scoped Topology
namespace Coelestis.CriticalPhenomena

/-- The transfer-matrix pressure theorem with the positive Perron eigenpair supplied
by the finite positive transfer matrix theorem. The Onsager spectral identity remains
an explicit hypothesis. -/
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
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t))) := by
  exact isingTorus_iterated_pressure K hK r v hr hv he hspec

/-- A positive eigenpair of the symmetric transfer, transported through the
diagonal gauge, controls the original finite-width pressure. -/
theorem ising_finite_width_pressure_eq_symmetric_positive_rate
    (w : ℕ) (K r : ℝ) (v : (Fin (w + 1) → Bool) → ℝ)
    (hr : 0 < r) (hv : ∀ i, 0 < v i)
    (he : isingTransferSymmetric w K *ᵥ v = r • v) :
    Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) / ((h : ℝ) + 1) /
      ((w : ℝ) + 1)) atTop (𝓝 (Real.log r / ((w : ℝ) + 1))) := by
  obtain ⟨hvGauge, heGauge⟩ := ising_transfer_eigenvector_from_symmetric w K r v hv he
  exact isingStrip_pressure w K r
    (fun i => isingTransferDiagonal w K i * v i) hr hvGauge heGauge

end Coelestis.CriticalPhenomena
