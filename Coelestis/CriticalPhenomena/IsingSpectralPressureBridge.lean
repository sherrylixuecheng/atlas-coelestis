import Coelestis.CriticalPhenomena.IsingFiniteTransferSpectrum

/-!
# CP-05 · Finite-width Ising spectral pressure bridge

This module joins two finite-width consequences of the transfer-matrix route.
An explicit finite Kaufman diagonalization identifies the periodic partition
sum with a power sum of diagonal modes, while a supplied strictly positive
eigenvector identifies its height pressure with the logarithm of the selected
eigenvalue.  The diagonalizer and the Perron eigenpair are hypotheses here.

Reference: Onsager, Phys. Rev. 65 (1944); Kaufman's construction as summarized
in https://arxiv.org/pdf/1103.3347.
-/

set_option autoImplicit false
open Matrix Filter
open scoped Topology

namespace Coelestis.CriticalPhenomena

/-- A finite-width partition has both its Kaufman spectral power sum and its
positive-eigenvalue pressure limit, when the corresponding finite hypotheses
are supplied. -/
theorem ising_finite_width_spectral_pressure_bridge
    (w h : ℕ) (K r : ℝ)
    (eigen : (Fin (w + 1) → Bool) → ℝ)
    (P Q : Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ)
    (v : (Fin (w + 1) → Bool) → ℝ)
    (hleft : P * Q = 1) (hright : Q * P = 1)
    (hdiag : Q * isingTorusTransfer w K * P = Matrix.diagonal eigen)
    (hr : 0 < r) (hv : ∀ i, 0 < v i)
    (he : isingTorusTransfer w K *ᵥ v = r • v) :
    isingTorusPartition w h K = ∑ i, eigen i ^ (h + 1) ∧
      Tendsto (fun n : ℕ => Real.log (isingTorusPartition w n K) /
        ((n : ℝ) + 1) / ((w : ℝ) + 1)) atTop
        (𝓝 (Real.log r / ((w : ℝ) + 1))) := by
  exact ⟨ising_torus_partition_eq_kaufman_spectrum w h K eigen P Q hleft hright hdiag,
    ising_finite_width_pressure_eq_positive_rate w K r v hr hv he⟩

end Coelestis.CriticalPhenomena
