import Mathlib

/-!
# PS-20 · Local Gauss–Bonnet calculation in a quadrilateral chart

Use an oriented orthonormal tangent frame with first vector along the
positive x coordinate line. A and B are its connection components,
θ ∈ (0, π) the angle from the x tangent to the y tangent. The signed
turning rates along coordinate edges are A and B + ∂y θ. Stokes on
the parameter square gives the integral of the Gaussian curvature
density ∂y A − ∂x B, including the four non-right corner angles.
-/

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.SoftMatter

structure HelfrichPatch where
  A : ℝ × ℝ → ℝ
  B : ℝ × ℝ → ℝ
  Ay : ℝ × ℝ → ℝ
  Bx : ℝ × ℝ → ℝ
  θ : ℝ × ℝ → ℝ
  θy : ℝ × ℝ → ℝ

def HelfrichPatch.Regular (p : HelfrichPatch) : Prop :=
  Continuous p.A ∧ Continuous p.B ∧ Continuous p.Ay ∧ Continuous p.Bx ∧
  Continuous p.θy ∧
  (∀ x y, HasDerivAt (fun t => p.A (x,t)) (p.Ay (x,y)) y) ∧
  (∀ x y, HasDerivAt (fun t => p.B (t,y)) (p.Bx (x,y)) x) ∧
  (∀ x y, HasDerivAt (fun t => p.θ (x,t)) (p.θy (x,y)) y) ∧
  ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, p.θ (x,y) ∈ Ioo 0 Real.pi

noncomputable def HelfrichPatch.corner (p : HelfrichPatch) : Fin 4 → ℝ :=
  ![p.θ (0,0), Real.pi - p.θ (1,0), p.θ (1,1), Real.pi - p.θ (0,1)]

noncomputable def HelfrichPatch.turn (p : HelfrichPatch) : Fin 4 → ℝ → ℝ :=
  ![fun t => p.A (t,0), fun t => p.B (1,t) + p.θy (1,t),
    fun t => -p.A (1-t,1), fun t => -(p.B (0,1-t) + p.θy (0,1-t))]

noncomputable def HelfrichPatch.total (p : HelfrichPatch) : ℝ :=
  ∫ z, p.Ay z - p.Bx z ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod
    (volume.restrict (Ioc (0 : ℝ) 1)))

theorem helfrich_patch_stokes (p : HelfrichPatch) (hp : p.Regular) :
    p.total + (∑ i, ∫ t in (0 : ℝ)..1, p.turn i t) =
      (∑ i, p.corner i) - 2 * Real.pi := by
  sorry

end Coelestis.SoftMatter
