import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# London penetration into a superconducting half-space (CD-18)

Assume the planar, static London equation B'' = B / λ² on x ≥ 0, with
λ > 0 and the field tending to zero in the bulk. The two integrating
factors give the growing and decaying modes. Bulk decay eliminates
the growing mode and the surface value fixes the other coefficient.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Filter Set
open scoped Topology

/-- The half-space field is uniquely determined by its surface value and bulk decay. -/
theorem london_halfspace_decay (B D : ℝ → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hB : ∀ x ≥ 0, HasDerivAt B (D x) x)
    (hD : ∀ x ≥ 0, HasDerivAt D (B x / lam ^ 2) x)
    (hbulk : Tendsto B atTop (𝓝 0)) :
    ∀ x ≥ 0, B x = B 0 * Real.exp (-x / lam) := by
  let F (s x : ℝ) := Real.exp (-(s * x) / lam) * (B x + s * lam * D x)
  have hconstant (s : ℝ) (hs : s ^ 2 = 1) (x : ℝ) (hx : 0 ≤ x) :
      F s x = B 0 + s * lam * D 0 := by
    have hderiv (y : ℝ) (hy : 0 ≤ y) : HasDerivAt (F s) 0 y := by
      have he : HasDerivAt (fun z => Real.exp (-(s * z) / lam))
          (Real.exp (-(s * y) / lam) * (-s / lam)) y := by
        simpa only [id_eq, Pi.neg_apply, mul_one] using
          (((hasDerivAt_id y).const_mul s).neg.div_const lam).exp
      have hb : HasDerivAt (fun z => B z + s * lam * D z)
          (D y + s * lam * (B y / lam ^ 2)) y :=
        (hB y hy).add ((hD y hy).const_mul (s * lam))
      have hh := he.mul hb
      have hz : Real.exp (-(s * y) / lam) * (-s / lam) * (B y + s * lam * D y) +
          Real.exp (-(s * y) / lam) * (D y + s * lam * (B y / lam ^ 2)) = 0 := by
        have hne := ne_of_gt hlam
        generalize Real.exp (-(s * y) / lam) = e
        field_simp
        linear_combination -lam * e * D y * hs
      rw [hz] at hh
      exact hh
    have hc := constant_of_has_deriv_right_zero
      (f := F s) (a := 0) (b := x)
      (fun y hy => (hderiv y hy.1).continuousAt.continuousWithinAt)
      (fun y hy => (hderiv y hy.1).hasDerivWithinAt)
      x ⟨hx, le_rfl⟩
    simpa [F] using hc
  have hmode (s : ℝ) (hs : s ^ 2 = 1) (x : ℝ) (hx : 0 ≤ x) :
      B x + s * lam * D x = (B 0 + s * lam * D 0) * Real.exp (s * x / lam) := by
    have hc := hconstant s hs x hx
    unfold F at hc
    rw [neg_div, Real.exp_neg] at hc
    calc
      _ = (Real.exp (s * x / lam) * (Real.exp (s * x / lam))⁻¹) *
          (B x + s * lam * D x) := by rw [mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul]
      _ = _ := by rw [mul_assoc, hc, mul_comm]
  have hsplit (x : ℝ) (hx : 0 ≤ x) :
      2 * B x = (B 0 + lam * D 0) * Real.exp (x / lam) +
        (B 0 - lam * D 0) * Real.exp (-x / lam) := by
    have hp := hmode 1 (by norm_num) x hx
    have hm := hmode (-1) (by norm_num) x hx
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hp hm
    linarith
  have hsmall : Tendsto (fun x : ℝ => Real.exp (-x / lam)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hlam)
    exact h.congr (fun x => by simp only [Function.comp_apply, id_eq, neg_div])
  have hsmall₂ : Tendsto (fun x : ℝ => Real.exp (-x / lam) ^ 2) atTop (𝓝 0) := by
    simpa using hsmall.pow 2
  have hleft : Tendsto (fun x : ℝ => (2 * B x) * Real.exp (-x / lam)) atTop (𝓝 0) := by
    simpa using (hbulk.const_mul 2).mul hsmall
  have hright : Tendsto
      (fun x : ℝ => (B 0 + lam * D 0) + (B 0 - lam * D 0) * Real.exp (-x / lam) ^ 2)
      atTop (𝓝 (B 0 + lam * D 0)) := by
    simpa using tendsto_const_nhds.add (hsmall₂.const_mul (B 0 - lam * D 0))
  have heq : (fun x : ℝ => (2 * B x) * Real.exp (-x / lam)) =ᶠ[atTop]
      (fun x : ℝ => (B 0 + lam * D 0) + (B 0 - lam * D 0) * Real.exp (-x / lam) ^ 2) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [hsplit x hx, add_mul, mul_assoc, ← Real.exp_add]
    rw [show x / lam + -x / lam = 0 by ring, Real.exp_zero, mul_one]
    ring
  have hzero : B 0 + lam * D 0 = 0 :=
    tendsto_nhds_unique hright (hleft.congr' heq)
  intro x hx
  have hxsplit := hsplit x hx
  rw [hzero, zero_mul, zero_add] at hxsplit
  have hcoef : B 0 - lam * D 0 = 2 * B 0 := by linarith
  rw [hcoef] at hxsplit
  linarith

end Coelestis.CondensedMatter
