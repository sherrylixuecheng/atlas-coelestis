import CoelestisStatements.Electromagnetism.BiotSavartNewtonPotential
import CoelestisShared.SquareBoundaryLoop

/-!
# EL-17 · Stokes' theorem for a parametrized square and Ampère's law without `hStokes`

Statements only. `magnetostatic_ampere_circulation_of_current`
(`Electromagnetism.BiotSavartNewtonPotential`) assumes Stokes' identity `hStokes` for the curl of
the Newton potential on the loop and the spanning surface. Here Stokes' theorem is stated for a
C² parametrized square `Σ : ℝ × ℝ → Space 3` (only `[0,1]²` enters) whose loop is the
counterclockwise image of the four edges (`Coelestis.Shared.squareBoundaryLoop`), with the flux
of `magnetostaticFlux` (normal `∂ₛΣ × ∂ₜΣ`). Applied to the curl of the Newton potential, it
removes `hStokes` from the Ampère circulation law for loops of this form.

Setting: `V : Space 3 → ℝ³` of class C¹; `Σ` of class C² on `ℝ²`; self-intersecting or
degenerate surfaces allowed. Not covered: piecewise-C² or C¹ surfaces, loops not presented as the
boundary of one parametrized square.

Catalogue id: EL-17.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Space Matrix MeasureTheory Set Coelestis.Shared
open scoped InnerProductSpace unitInterval Interval

/-- Stokes' theorem for a C² parametrized square: the circulation of a C¹ field `V` around the
boundary loop of `Σ : [0,1]² → Space 3` equals the flux of `curl V` through `Σ` with normal
`∂ₛΣ × ∂ₜΣ`. -/
theorem stokes_parametrizedSquare {V : Space 3 → EuclideanSpace ℝ (Fin 3)} (hV : ContDiff ℝ 1 V)
    {surface : ℝ → ℝ → Space 3} (hSurf : ContDiff ℝ 2 fun p : ℝ × ℝ => surface p.1 p.2) :
    curveIntegral (fun x => innerSL ℝ (Space.mk (V x).ofLp))
        (squareBoundaryLoop surface hSurf.continuous) =
      magnetostaticFlux (∇ ⨯ V) surface := by
  sorry

/-- Ampère's circulation law for the Biot–Savart field of a steady current (C², divergence-free,
vanishing outside a compact set `K`) around the boundary loop of a C² parametrized square lying
outside `K`. No Stokes hypothesis remains. -/
theorem magnetostatic_ampere_circulation_of_current_square (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 2 J)
    (hJ_support : ∀ x ∉ K, J x = 0) (hDiv : (∇ ⬝ J) = 0)
    {surface : ℝ → ℝ → Space 3} (hSurf : ContDiff ℝ 2 fun p : ℝ × ℝ => surface p.1 p.2)
    (hLoop : ∀ t : unitInterval, squareBoundaryLoop surface hSurf.continuous t ∉ K) :
    curveIntegral (fun x => innerSL ℝ (Space.mk (biotSavartField μ₀ K J x).ofLp))
        (squareBoundaryLoop surface hSurf.continuous) =
      μ₀ * magnetostaticFlux J surface := by
  sorry

end Coelestis.Electromagnetism
