import Coelestis.Nonequilibrium.CartesianMaxwellInvariant

/-! NE-46 · Tests for `cartesian_maxwell_invariant`.

Witness: the explicit log-Maxwellian `F v = 3 + v₁ + 2 v₂ − v₃ − |v|²` (drift `(1, 2, −1)`,
curvature `−2`) satisfies every hypothesis; the theorem then returns its own formula,
and at `(1, 1, 1)` the known value `F = 2`. -/

set_option autoImplicit false
open Set Filter Topology
namespace Coelestis.Nonequilibrium

/-- Explicit additive collision invariant: mass, momentum and energy combined. -/
private def Fw (x y z : ℝ) : ℝ := 3 + x + 2 * y - z - (x * x + y * y + z * z)

private lemma quad_hasDerivAt (p q r t : ℝ) :
    HasDerivAt (fun s : ℝ => p + (q * s + r * (s * s))) (q + 2 * r * t) t :=
  ((((hasDerivAt_id' t).const_mul q).add
    (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul r)).const_add p).congr_deriv
    (by ring)

private lemma affine_hasDerivAt (q r t : ℝ) :
    HasDerivAt (fun s : ℝ => q + 2 * r * s) (2 * r) t :=
  (((hasDerivAt_id' t).const_mul (2 * r)).const_add q).congr_deriv (by ring)

private lemma Fw_hc : ∀ x y z u v w a b c d e f : ℝ, x+u = a+d → y+v = b+e → z+w = c+f →
    x^2+y^2+z^2+(u^2+v^2+w^2) = a^2+b^2+c^2+(d^2+e^2+f^2) →
    Fw x y z + Fw u v w = Fw a b c + Fw d e f := by
  intro x y z u v w a b c d e f h1 h2 h3 h4
  unfold Fw
  linear_combination h1 + 2 * h2 - h3 - h4

example (x y z : ℝ) :
    Fw x y z = Fw 0 0 0 + (1 + 2 * (-1) * 0) * x + (2 + 2 * (-1) * 0) * y +
      (-1 + 2 * (-1) * 0) * z + (2 * (-1)) / 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  refine cartesian_maxwell_invariant Fw
    (fun t => 1 + 2 * (-1) * t) (fun t => 2 + 2 * (-1) * t) (fun t => -1 + 2 * (-1) * t)
    (fun _ => 2 * (-1)) (fun _ => 2 * (-1)) (fun _ => 2 * (-1)) ?_ ?_ ?_ ?_ ?_ ?_ Fw_hc x y z
  · intro t
    have e : (fun s => Fw s 0 0) = fun s : ℝ => 3 + (1 * s + (-1) * (s * s)) := by
      funext s; simp only [Fw]; ring
    rw [e]; exact quad_hasDerivAt 3 1 (-1) t
  · intro t
    have e : (fun s => Fw 0 s 0) = fun s : ℝ => 3 + (2 * s + (-1) * (s * s)) := by
      funext s; simp only [Fw]; ring
    rw [e]; exact quad_hasDerivAt 3 2 (-1) t
  · intro t
    have e : (fun s => Fw 0 0 s) = fun s : ℝ => 3 + ((-1) * s + (-1) * (s * s)) := by
      funext s; simp only [Fw]; ring
    rw [e]; exact quad_hasDerivAt 3 (-1) (-1) t
  · exact fun t => affine_hasDerivAt 1 (-1) t
  · exact fun t => affine_hasDerivAt 2 (-1) t
  · exact fun t => affine_hasDerivAt (-1) (-1) t

-- Known answer at `(1, 1, 1)`.
example : Fw 1 1 1 = 2 := by norm_num [Fw]

-- Energy and momentum conservation make the drift-plus-quadratic combination additive.
example (x y z u v w a b c d e f : ℝ)
    (h : x+u = a+d) (he : x^2+y^2+z^2+(u^2+v^2+w^2) = a^2+b^2+c^2+(d^2+e^2+f^2)) :
    (x - (x^2+y^2+z^2)) + (u - (u^2+v^2+w^2)) =
      (a - (a^2+b^2+c^2)) + (d - (d^2+e^2+f^2)) := by linarith

end Coelestis.Nonequilibrium
