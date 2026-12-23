import CoelestisStatements.CriticalPhenomena.IsingTorusTransfer
import CoelestisStatements.CriticalPhenomena.OnsagerIsingLimit
import Mathlib

/-!
# CP-05 · From the periodic spin sum to infinite strip pressure

For fixed positive width, compare every column of the strictly positive transfer
matrix with a supplied positive eigenvector. Multiplication by nonnegative powers
preserves the comparison. Summing the diagonal bounds gives the same exponential
rate for every height, without a parity restriction. The outer width limit uses
the explicit Onsager spectral identity as a hypothesis. Neither construction of
the eigenpair nor diagonalization is assumed to follow from a finite-size test.
-/

open Matrix Filter MeasureTheory
open scoped Topology
set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- The transfer eigenvalue determines the height limit of the actual spin partition sum. -/
theorem isingStrip_pressure (w : ℕ) (K r : ℝ) (v : (Fin (w+1) → Bool) → ℝ)
    (hr : 0 < r) (hv : ∀ i, 0 < v i) (he : isingTorusTransfer w K *ᵥ v = r • v) :
    Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) / ((h : ℝ) + 1) /
      ((w : ℝ) + 1)) atTop (𝓝 (Real.log r / ((w : ℝ) + 1))) := by
  sorry

/-- Iterated thermodynamic limit, conditional on the finite-width positive eigenpair
and the Onsager–Kaufman eigenvalue formula. -/
theorem isingTorus_iterated_pressure (K : ℝ) (hK : 0 < K) (r : ℕ → ℝ)
    (v : ∀ w : ℕ, (Fin (w+1) → Bool) → ℝ)
    (hr : ∀ w, 0 < r w) (hv : ∀ w i, 0 < v w i)
    (he : ∀ w, isingTorusTransfer w K *ᵥ v w = r w • v w)
    (hspec : ∀ w : ℕ, Real.log (r w) =
      ((w : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (w + 1),
        onsagerDispersion K (((j : ℝ) + 1 / 2) / ((w : ℝ) + 1))) :
    ∃ pressure : ℕ → ℝ,
      (∀ w, Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) /
        ((h : ℝ) + 1) / ((w : ℝ) + 1)) atTop (𝓝 (pressure w))) ∧
      Tendsto pressure atTop (𝓝 (Real.log (2 * Real.sinh (2 * K)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t))) := by
  sorry

end Coelestis.CriticalPhenomena
