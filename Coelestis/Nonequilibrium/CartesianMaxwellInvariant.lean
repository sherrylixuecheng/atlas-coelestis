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
private lemma collision_same_curvature (f g df dg ddf ddg : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (df x) x) (hg : ∀ x, HasDerivAt g (dg x) x)
    (hf' : ∀ x, HasDerivAt df (ddf x) x) (hg' : ∀ x, HasDerivAt dg (ddg x) x)
    (x y : ℝ) (h : ∀ t : ℝ, f (x+t) + f (x-t) - 2*f x = g (y+t) + g (y-t) - 2*g y) :
    ddf x = ddg y := by
  let centered (u : ℝ → ℝ) (a t : ℝ) := u (a + t) + u (a - t) - 2 * u a
  have centerDerivative (u du : ℝ → ℝ) (hu : ∀ z, HasDerivAt u (du z) z) (a : ℝ) :
      deriv (centered u a) = fun t => du (a + t) - du (a - t) := by
    funext t
    have plus := (hu (a + t)).comp t ((hasDerivAt_id t).const_add a)
    have minus := (hu (a - t)).comp t ((hasDerivAt_id t).const_sub a)
    have ht : HasDerivAt (centered u a) (du (a + t) - du (a - t)) t := by
      simpa [centered, Function.comp_def, sub_eq_add_neg] using (plus.add minus).sub_const (2 * u a)
    exact ht.deriv
  have centerSecondDerivative (u du ddu : ℝ → ℝ)
      (hu : ∀ z, HasDerivAt u (du z) z) (hdu : ∀ z, HasDerivAt du (ddu z) z) (a : ℝ) :
      deriv (deriv (centered u a)) 0 = 2 * ddu a := by
    rw [centerDerivative u du hu a]
    have plus := (hdu (a + 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add a)
    have minus := (hdu (a - 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_sub a)
    have ht : HasDerivAt (fun t => du (a + t) - du (a - t)) (2 * ddu a) 0 := by
      simpa [Function.comp_def, Pi.sub_apply, two_mul] using! plus.sub minus
    exact ht.deriv
  have hcentered : centered f x = centered g y := funext h
  have hcurvature := congrArg (fun u : ℝ → ℝ => deriv (deriv u) 0) hcentered
  change deriv (deriv (centered f x)) 0 = deriv (deriv (centered g y)) 0 at hcurvature
  rw [centerSecondDerivative f df ddf hf hf' x, centerSecondDerivative g dg ddg hg hg' y]
    at hcurvature
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hcurvature

/-- Integrate a constant second derivative twice. -/
private lemma collision_axis_quadratic (f df : ℝ → ℝ) (c : ℝ)
    (hf : ∀ x, HasDerivAt f (df x) x) (hf' : ∀ x, HasDerivAt df c x) (x : ℝ) :
    f x = f 0 + df 0 * x + c/2 * x^2 := by
  let q (t : ℝ) := f 0 + df 0 * t + c / 2 * t ^ 2
  have zeroDerivativeConstant (u : ℝ → ℝ) (hu : ∀ t, HasDerivAt u 0 t) :
      ∀ t, u t = u 0 :=
    fun t => is_const_of_deriv_eq_zero (fun z => (hu z).differentiableAt)
      (fun z => (hu z).deriv) t 0
  have slopeDifference (t : ℝ) : HasDerivAt (fun z => df z - (df 0 + c * z)) 0 t := by
    have haffine := ((hasDerivAt_id t).const_mul c).const_add (df 0)
    simpa [Pi.sub_apply] using! (hf' t).sub haffine
  have slope (t : ℝ) : df t = df 0 + c * t := by
    have h := zeroDerivativeConstant _ slopeDifference t
    simp only [mul_zero, add_zero, sub_self] at h
    exact sub_eq_zero.mp h
  have qDerivative (t : ℝ) : HasDerivAt q (df t) t := by
    rw [slope t]
    convert (((hasDerivAt_id t).const_mul (df 0)).const_add (f 0)).add
      (((hasDerivAt_id t).pow 2).const_mul (c / 2)) using 1
    · rfl
    · simp
      ring
  have residual (t : ℝ) : HasDerivAt (fun z => f z - q z) 0 t := by
    simpa only [Pi.sub_apply, sub_self] using! (hf t).sub (qDerivative t)
  have hzero : f 0 - q 0 = 0 := by simp [q]
  have h := (zeroDerivativeConstant _ residual x).trans hzero
  exact sub_eq_zero.mp h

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
  let X (a : ℝ) := F a 0 0 - F 0 0 0
  let Y (b : ℝ) := F 0 b 0 - F 0 0 0
  let Z (c : ℝ) := F 0 0 c - F 0 0 0
  have split (a b c : ℝ) : F a b c = F 0 0 0 + X a + Y b + Z c := by
    have cutX := hc a b c 0 0 0 a 0 0 0 b c (by ring) (by ring) (by ring) (by ring)
    have cutY := hc 0 b c 0 0 0 0 b 0 0 0 c (by ring) (by ring) (by ring) (by ring)
    dsimp [X, Y, Z]
    linear_combination cutX + cutY
  have curvatureXY (a b : ℝ) : ddx a = ddy b := by
    apply collision_same_curvature _ _ _ _ _ _ hx hy hxx hyy a b
    intro t
    have swap := hc (a + t) b 0 (a - t) b 0 a (b + t) 0 a (b - t) 0
      (by ring) (by ring) (by ring) (by ring)
    rw [split (a + t) b 0, split (a - t) b 0,
      split a (b + t) 0, split a (b - t) 0] at swap
    dsimp [X, Y, Z] at swap
    linear_combination swap
  have curvatureXZ (a c : ℝ) : ddx a = ddz c := by
    apply collision_same_curvature _ _ _ _ _ _ hx hz hxx hzz a c
    intro t
    have swap := hc (a + t) 0 c (a - t) 0 c a 0 (c + t) a 0 (c - t)
      (by ring) (by ring) (by ring) (by ring)
    rw [split (a + t) 0 c, split (a - t) 0 c,
      split a 0 (c + t), split a 0 (c - t)] at swap
    dsimp [X, Y, Z] at swap
    linear_combination swap
  have curvatureX (a : ℝ) : ddx a = ddx 0 :=
    (curvatureXY a 0).trans (curvatureXY 0 0).symm
  have formulaX := collision_axis_quadratic _ _ (ddx 0) hx
    (fun t => by simpa only [curvatureX t] using hxx t) x
  have formulaY := collision_axis_quadratic _ _ (ddx 0) hy
    (fun t => by simpa only [← curvatureXY 0 t] using hyy t) y
  have formulaZ := collision_axis_quadratic _ _ (ddx 0) hz
    (fun t => by simpa only [← curvatureXZ 0 t] using hzz t) z
  calc
    F x y z = F 0 0 0 + X x + Y y + Z z := split x y z
    _ = _ := by
      dsimp [X, Y, Z]
      rw [formulaX, formulaY, formulaZ]
      ring

end Coelestis.Nonequilibrium
