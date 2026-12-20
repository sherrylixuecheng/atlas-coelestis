import Mathlib
import CoelestisStatements.Microstructure.CahnHilliardProjectedFlux
import CoelestisStatements.Microstructure.KohnOttoAveragedCoarsening

/-!
# MK-15 · Prescribed projected-flux coarsening bound

This is the scope-closed scalar result.  A positive energy history `E` and a
length history `L` obey the normalized interpolation `E L ≥ 1`; the prescribed
length derivative is a projection of a flux `j` against `g`, whose squared
norm is at most one on a cell of size `D`.  The energy derivative is `e` and
the projected flux is `l`.  No Cahn–Hilliard PDE, interpolation construction,
or Kohn–Otto physical derivation is asserted here.
-/
set_option autoImplicit false
namespace Coelestis.Microstructure
open MeasureTheory Set

theorem cahnHilliard_scope_closed_lower_bound {D T : ℝ} (hD : 0 ≤ D)
    (hT : 0 ≤ T) (E L e l : ℝ → ℝ) (j g : ℝ → ℝ → ℝ)
    (hEc : Continuous E)
    (hE : ∀ t ∈ Icc 0 T, 0 < E t)
    (hinterp : ∀ t ∈ Icc 0 T, 1 ≤ E t * L t)
    (hEd : ∀ t ∈ Icc 0 T, HasDerivAt E (e t) t)
    (hLd : ∀ t ∈ Icc 0 T, HasDerivAt L (l t) t)
    (hj : ∀ t ∈ Icc 0 T, Continuous (j t))
    (hg : ∀ t ∈ Icc 0 T, Continuous (g t))
    (hn : ∀ t ∈ Icc 0 T, (∫ x in (0 : ℝ)..D, g t x ^ 2) ≤ 1)
    (hproj : ∀ t ∈ Icc 0 T, l t = ∫ x in (0 : ℝ)..D, j t x * g t x)
    (hdiss : ∀ t ∈ Icc 0 T, e t = -(∫ x in (0 : ℝ)..D, j t x ^ 2))
    (hlong : 128 * L 0 ^ 3 ≤ 3 * T) :
    3 * T / 128 ≤ (∫ t in (0 : ℝ)..T, E t ^ 2) ^ 3 := by
  refine kohnOtto_time_integral_sq hT E L e l hEc hE hinterp ?_ hEd hLd hlong
  intro t ht
  rw [hproj t ht, hdiss t ht]
  exact flux_projection_sq_le hD (j t) (g t) (hj t ht) (hg t ht) (hn t ht)

end Coelestis.Microstructure
