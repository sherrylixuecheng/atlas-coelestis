import CoelestisStatements.Microstructure.CahnHilliardPrimitiveLength

/-!
# MK-15 · Spatial interpolation on a one-dimensional periodic cell

Use total energy with W(u) = (1-u²)² and gradient coefficient κ = 2.
For mean-zero profiles below energy density 1/4, the squared concentration
mass M is at least D/3. Integration by parts against either primitive
gives M² ≤ E ∫P². The primitive based at zero has ∫P² ≤ D² M,
so E D² ≥ M. The centered primitive consequently satisfies (E L)² ≥ D/27.
This uses unnormalized integrals and is not a bound for arbitrary potentials.
-/

set_option autoImplicit false
open MeasureTheory Set
open Coelestis.PhaseTransformations
namespace Coelestis.Microstructure

noncomputable def chQuarticWell (z : ℝ) : ℝ := (1 - z ^ 2) ^ 2

theorem ch_cell_projection {D B : ℝ} (hD : 0 ≤ D) (hB : 0 < B)
    (j g : ℝ → ℝ) (hj : Continuous j) (hg : Continuous g)
    (hgB : (∫ x in (0 : ℝ)..D, g x ^ 2) ≤ B) :
    (∫ x in (0 : ℝ)..D, j x * g x) ^ 2 ≤ B * ∫ x in (0 : ℝ)..D, j x ^ 2 := by
  sorry

theorem ch_cell_primitive_mass {D : ℝ} (hD : 0 < D)
    (u : ℝ → ℝ) (hu : Continuous u) :
    (∫ x in (0 : ℝ)..D, (∫ y in (0 : ℝ)..x, u y) ^ 2) ≤
      D ^ 2 * ∫ x in (0 : ℝ)..D, u x ^ 2 := by
  sorry

theorem ch_cell_interpolation_arithmetic {D E M L : ℝ} (hD : 27 ≤ D) (hE : 0 < E)
    (hL : 0 ≤ L) (hm : D / 3 ≤ M)
    (hr : M ^ 2 ≤ E * (D ^ 2 * M)) (hc : M ^ 2 ≤ E * L ^ 2) :
    1 ≤ E * L := by
  sorry

theorem ch_quartic_cell_interpolation {D : ℝ} (hD : 27 ≤ D)
    (c : ℝ → ℝ → ℝ) (t : ℝ) (hu : ContDiff ℝ 1 (c t))
    (hper : c t D = c t 0) (hmean : (∫ x in (0 : ℝ)..D, c t x) = 0)
    (hsmall : cahnHilliardEnergy chQuarticWell 2 D c t ≤ D / 4) :
    0 < cahnHilliardEnergy chQuarticWell 2 D c t ∧
      1 ≤ cahnHilliardEnergy chQuarticWell 2 D c t * chPrimitiveLength D c t := by
  sorry

end Coelestis.Microstructure
