import Coelestis.Surface.WulffVariationRigidity

set_option autoImplicit false

open Coelestis.Surface

example : (fun _ : ℝ => (2 : ℝ)) 3 = (fun _ : ℝ => (2 : ℝ)) 0 + 0 * 3 :=
  wulff_variation_rigidity _ 0 (concaveOn_const 2 (convex_Ici 0))
    (hasDerivAt_const (0 : ℝ) (2 : ℝ)).hasDerivWithinAt
    (fun _ _ => by simp) 3 (by norm_num)

/-- A non-constant witness: the affine profile `f t = 1 + t` with slope `m = 1` is concave,
has right derivative `1` at `0` and meets its affine lower bound, so all hypotheses hold
with a nonzero slope. -/
example : (fun t : ℝ => 1 + t) 3 = (fun t : ℝ => 1 + t) 0 + 1 * 3 :=
  wulff_variation_rigidity (fun t : ℝ => 1 + t) 1
    ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => by
      simp only [smul_eq_mul]
      nlinarith [hab]⟩
    ((hasDerivAt_id' (0 : ℝ)).const_add 1).hasDerivWithinAt
    (fun t _ => by simp) 3 (by norm_num)
