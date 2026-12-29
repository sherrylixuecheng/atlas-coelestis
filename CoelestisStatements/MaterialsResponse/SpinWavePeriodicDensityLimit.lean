import CoelestisStatements.MaterialsResponse.SpinWaveBrillouinBlochLimit
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# MR-09 · Thermodynamic limit of the periodic magnon occupation sum

At fixed positive exchange J, spin S, lattice spacing a and thermal energy
T, the periodic cube of side length a(2n+1) has an odd cubic grid of
wavevectors in the first Brillouin zone. The density sums Bose occupations
of the original cosine magnon band, omits the zero mode and divides by the
physical volume. Along these odd cubes it converges to the Brillouin-zone
density with normalization (2π)⁻³.

Each grid point is the midpoint of a half-open cube. A piecewise constant
occupation on the cubes yields the exact finite sum. Off the zero mode,
the midpoint is at least one mesh width from the origin, so the cosine
bound gives a fixed integrable quadratic Bose dominator. The proof uses
dominated convergence at fixed T. The three-dimensional finite-spin
reduction to the cosine Hamiltonian is outside this statement.
-/

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology

namespace Coelestis.MaterialsResponse

local notation "K₃" => EuclideanSpace ℝ (Fin 3)

/-- A wavevector of the odd periodic cubic grid, centered about the zero mode. -/
noncomputable def spinWavePeriodicMode (a : ℝ) (n : ℕ)
    (m : Fin 3 → Fin (2 * n + 1)) : K₃ :=
  WithLp.toLp 2 (fun i => (2 * (Real.pi / a) / (2 * (n : ℝ) + 1)) * ((m i : ℕ) - (n : ℝ)))

/-- The finite-box occupation density with the zero mode omitted. -/
noncomputable def spinWavePeriodicDensity (J S a T : ℝ) (n : ℕ) : ℝ := by
  classical
  exact (∑ m ∈ Finset.univ.erase (fun _ : Fin 3 => (⟨n, by omega⟩ : Fin (2 * n + 1))),
    spinWaveBoseOccupation J S a T (spinWavePeriodicMode a n m)) /
      (a * (2 * (n : ℝ) + 1)) ^ 3

/-- The zero-mode-omitted periodic density of the actual cosine magnon band
converges to its normalized first-zone volume integral. -/
theorem spin_wave_periodic_density_tendsto (J S a T : ℝ)
    (hJ : 0 < J) (hS : 0 < S) (ha : 0 < a) (hT : 0 < T) :
    Tendsto (spinWavePeriodicDensity J S a T) atTop (𝓝 (spinWaveBrillouinDensity J S a T)) := by
  sorry

end Coelestis.MaterialsResponse
