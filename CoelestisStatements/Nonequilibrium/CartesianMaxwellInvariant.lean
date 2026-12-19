import Mathlib

/-!
# NE-19 · Classification without a radial ansatz

Exchange of velocity components splits a collision invariant into its
three axis restrictions. Rotating a relative velocity between two axes
then equates their centered second differences at unrelated centers.
Twice differentiating gives one common curvature. Only the restrictions
to the axes need two derivatives. This step assumes invariance for all
elastic pairs; promoting an almost-everywhere identity and enforcing
integrability of the exponential are separate.
-/

set_option autoImplicit false
open Set Filter Topology
namespace Coelestis.Nonequilibrium

/-- Equal centered increments have equal curvature at the centers. -/
theorem collision_same_curvature (f g df dg ddf ddg : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (df x) x) (hg : ∀ x, HasDerivAt g (dg x) x)
    (hf' : ∀ x, HasDerivAt df (ddf x) x) (hg' : ∀ x, HasDerivAt dg (ddg x) x)
    (x y : ℝ) (h : ∀ t : ℝ, f (x+t) + f (x-t) - 2*f x = g (y+t) + g (y-t) - 2*g y) :
    ddf x = ddg y := by
  sorry

/-- Integrate a constant second derivative twice. -/
theorem collision_axis_quadratic (f df : ℝ → ℝ) (c : ℝ)
    (hf : ∀ x, HasDerivAt f (df x) x) (hf' : ∀ x, HasDerivAt df c x) (x : ℝ) :
    f x = f 0 + df 0 * x + c/2 * x^2 := by
  sorry

/-- Every unrestricted smooth logarithmic invariant has the affine plus
isotropic quadratic Maxwell form, including a nonzero linear drift. -/
theorem cartesian_maxwell_invariant (F : ℝ → ℝ → ℝ → ℝ)
    (dx dy dz ddx ddy ddz : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt (fun s => F s 0 0) (dx t) t)
    (hy : ∀ t, HasDerivAt (fun s => F 0 s 0) (dy t) t)
    (hz : ∀ t, HasDerivAt (fun s => F 0 0 s) (dz t) t)
    (hxx : ∀ t, HasDerivAt dx (ddx t) t) (hyy : ∀ t, HasDerivAt dy (ddy t) t)
    (hzz : ∀ t, HasDerivAt dz (ddz t) t)
    (hc : ∀ x y z u v w a b c d e f : ℝ, x+u = a+d → y+v = b+e → z+w = c+f →
      x^2+y^2+z^2+(u^2+v^2+w^2) = a^2+b^2+c^2+(d^2+e^2+f^2) →
      F x y z + F u v w = F a b c + F d e f) (x y z : ℝ) :
    F x y z = F 0 0 0 + dx 0*x + dy 0*y + dz 0*z + ddx 0/2*(x^2+y^2+z^2) := by
  sorry

end Coelestis.Nonequilibrium
