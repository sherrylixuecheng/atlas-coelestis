import CoelestisStatements.SolidState.OrthorhombicCentering

/-!
# SS-11 · Centering of an axis-primitive monoclinic conventional cell

Use half-grid coordinates with the two oblique-plane directions first
and the unique perpendicular axis last. The conventional plane cell
contains every in-plane translation and the axis period is primitive.
The quotient is then primitive or has one center with half-integral
height and nonzero planar parity. Swapping or shearing the in-plane
basis turns each centered representative into the same basal offset.
Obtaining normalized conventional cells from arbitrary lattices is separate.
-/

set_option autoImplicit false
namespace Coelestis.SolidState

/-- Half-grid centering in an oblique plane and a perpendicular axial direction. -/
theorem monoclinic_half_grid_centering (S : Set OrthoParity) (h0 : 0 ∈ S)
    (hAdd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hPlane : ∀ x ∈ S, x.2.2 = 0 → x = 0)
    (hAxis : (0, 0, 1) ∉ S) :
    S = orthoP ∨ S = {0, (1, 0, 1)} ∨ S = {0, (0, 1, 1)} ∨
      S = {0, (1, 1, 1)} := by
  sorry

/-- Swapping or shearing the oblique-plane basis reduces the centered representatives. -/
theorem monoclinic_centering_reindex :
    (fun w : OrthoParity => (w.2.1, w.1, w.2.2)) '' {0, (0, 1, 1)} =
      ({0, (1, 0, 1)} : Set OrthoParity) ∧
    (fun w : OrthoParity => (w.1, w.2.1 + w.1, w.2.2)) '' {0, (1, 1, 1)} =
      ({0, (1, 0, 1)} : Set OrthoParity) := by
  sorry

/-- The shear on doubled integer coordinates has a unimodular inverse. -/
theorem monoclinic_integer_shear_inverse :
    Function.LeftInverse
      (fun p : ℤ × ℤ × ℤ => (p.1, p.2.1 - p.1, p.2.2))
      (fun p : ℤ × ℤ × ℤ => (p.1, p.2.1 + p.1, p.2.2)) := by
  sorry

end Coelestis.SolidState
