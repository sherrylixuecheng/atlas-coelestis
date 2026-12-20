import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# EA-14 · Trace-free spherical Eshelby inclusion by multipole matching

The inclusion is a unit sphere in an infinite homogeneous isotropic
solid of Lamé moduli λ, μ. For a constant trace-free symmetric
eigenstrain `E`, use interior displacement `A E x` and exterior
`f(r) E x + g(r) (xᵀ E x) x`. Keep the two decaying radial powers
with `f = a/r³ + c/r⁵`, `g = b/r⁵ + d/r⁷`.

In the radial reduction of the Navier operator, a pair
`f = u/rᵖ`, `g = v/r^(p+2)` produces the coefficients in
`eshelbyShearNavierMode`. At the interface, continuity gives
`f(1)=A`, `g(1)=0`; the two reduced traction equations compare
the `E x` and `(xᵀ E x)x` components with the interior traction
`2μ(A-1) E x`. The finite matching equations determine all
five coefficients uniquely. The radial derivatives at the interface
are also verified. The derivation of the Cartesian differential
reduction, weak transmission, uniqueness among arbitrary fields,
and nonspherical ellipsoids remain open.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- The two radial Navier coefficients for the power pair `(r⁻ᵖ, r⁻⁽ᵖ⁺²⁾)`. -/
def eshelbyShearNavierMode (lam μ p u v : ℝ) : ℝ × ℝ :=
  let h := -p * u + (3 - p) * v
  (μ * (p * (p - 3) * u + 4 * v) + 2 * (lam + μ) * h,
    μ * ((p + 2) * (p - 5) * v) - (lam + μ) * (p + 2) * h)

/-- Reduced exterior equilibrium, displacement continuity and traction matching. -/
def EshelbyShearMatching (lam μ A a b c d : ℝ) : Prop :=
  let f' := -3 * a - 5 * c
  let g' := -5 * b - 7 * d
  eshelbyShearNavierMode lam μ 3 a b = (0, 0) ∧
    eshelbyShearNavierMode lam μ 5 c d = (0, 0) ∧
    a + c = A ∧ b + d = 0 ∧
    μ * (2 * A + f') = 2 * μ * (A - 1) ∧
    (lam + μ) * f' + (lam + 2 * μ) * g' = 0

/-- The radial profiles have the values and slope coefficients used in matching. -/
theorem eshelby_shear_interface_profiles (a b c d : ℝ) :
    (fun r : ℝ => a / r ^ 3 + c / r ^ 5) 1 = a + c ∧
      (fun r : ℝ => b / r ^ 5 + d / r ^ 7) 1 = b + d ∧
      HasDerivAt (fun r : ℝ => a / r ^ 3 + c / r ^ 5) (-3 * a - 5 * c) 1 ∧
      HasDerivAt (fun r : ℝ => b / r ^ 5 + d / r ^ 7) (-5 * b - 7 * d) 1 := by
  have monomial (q : ℝ) (p : ℕ) :
      HasDerivAt (fun r : ℝ => q / r ^ p) (-(p : ℝ) * q) 1 := by
    convert (hasDerivAt_const (1 : ℝ) q).fun_div ((hasDerivAt_id (1 : ℝ)).fun_pow p)
      (by norm_num) using 1 <;> simp [id] <;> ring
  refine ⟨by simp, by simp, ?_, ?_⟩
  · convert (monomial a 3).add (monomial c 5) using 1 <;> norm_num <;> ring
  · convert (monomial b 5).add (monomial d 7) using 1 <;> norm_num <;> ring

/-- The trace-free interior multiplier and the two exterior power pairs are
the unique solution of the reduced transmission system. -/
theorem eshelby_spherical_shear_matching_iff (lam μ A a b c d : ℝ)
    (hμ : 0 < μ) (hbulk : 0 < 3 * lam + 2 * μ) :
    EshelbyShearMatching lam μ A a b c d ↔
      A = 2 * (3 * lam + 8 * μ) / (15 * (lam + 2 * μ)) ∧
      a = 2 * μ / (3 * (lam + 2 * μ)) ∧ b = (lam + μ) / (lam + 2 * μ) ∧
      c = 2 * b / 5 ∧ d = -b := by
  have hpos : 0 < lam + 2 * μ := by linarith
  have hD := hpos.ne'
  unfold EshelbyShearMatching
  constructor
  · rintro ⟨hmode3, _, hdisp, hrad, ht, hn⟩
    have hf : -3 * a - 5 * c = -2 := by
      have eqn : μ * (2 * A + (-3 * a - 5 * c)) = μ * (2 * (A - 1)) := by
        linear_combination ht
      have h := mul_left_cancel₀ hμ.ne' eqn
      linarith
    have hd : d = -b := by linarith
    have hb : 2 * (lam + 2 * μ) * b = 2 * (lam + μ) := by
      rw [hf, hd] at hn
      linear_combination hn
    have hbval : b = (lam + μ) / (lam + 2 * μ) := by
      apply (eq_div_iff hD).2
      linear_combination hb / 2
    have hmode : 2 * μ * b = 3 * (lam + μ) * a := by
      have h := congrArg Prod.snd hmode3
      change μ * ((3 + 2) * (3 - 5) * b) -
        (lam + μ) * (3 + 2) * (-3 * a + (3 - 3) * b) = 0 at h
      linear_combination -h / 5
    have hac : a = 2 * μ / (3 * (lam + 2 * μ)) := by
      apply (eq_div_iff (mul_ne_zero (by norm_num) hD)).2
      have hpositive : 0 < lam + μ := by linarith
      apply mul_left_cancel₀ hpositive.ne'
      linear_combination -(lam + 2 * μ) * hmode + μ * hb
    refine ⟨?_, hac, hbval, ?_, hd⟩
    · rw [← hdisp]
      have hc : c = (2 - 3 * a) / 5 := by linarith
      rw [hc, hac]
      field_simp <;> ring
    · have hc : c = (2 - 3 * a) / 5 := by linarith
      rw [hc, hac, hbval]
      field_simp <;> ring
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hD' : lam + μ * 2 ≠ 0 := by simpa only [mul_comm μ 2] using hD
    simp only [eshelbyShearNavierMode]
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, ?_, ?_, ?_, ?_⟩ <;>
      field_simp [hD, hD'] <;> ring

/-- Under the physical positivity assumptions, the matched quadrupolar
coefficient is strictly positive. -/
theorem eshelby_spherical_shear_b_pos (lam μ A a b c d : ℝ)
    (hμ : 0 < μ) (hbulk : 0 < 3 * lam + 2 * μ)
    (hmatch : EshelbyShearMatching lam μ A a b c d) :
    0 < b := by
  have hpos : 0 < lam + 2 * μ := by linarith
  have hLam : 0 < lam + μ := by linarith
  have hb := (eshelby_spherical_shear_matching_iff lam μ A a b c d hμ hbulk).mp hmatch
  rw [hb.2.2.1]
  exact div_pos hLam hpos

end Coelestis.Elasticity
