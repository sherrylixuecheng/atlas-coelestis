import Mathlib

/-!
# CD-20 · Reconstruction from the scalar critical profile

Inside the interface, where the amplitude is between zero and one,
the radicand of the first integral is strictly positive. A solution
of the scalar equation reconstructs both first-order equations
pointwise. The scalar trajectory and its end behaviour on the
whole line still require construction.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

noncomputable def glCriticalPotential (u : ℝ) : ℝ :=
  Real.sqrt (u ^ 2 - 1 - 2 * Real.log u)

theorem gl_critical_potential_pos {u : ℝ} (hu : 0 < u) (hu₁ : u < 1) :
    0 < glCriticalPotential u := by
  have huSq : u ^ 2 < 1 := by nlinarith [mul_pos hu (sub_pos.mpr hu₁)]
  have h := Real.log_lt_sub_one_of_pos (sq_pos_of_pos hu) huSq.ne
  rw [Real.log_pow] at h
  push_cast at h
  exact Real.sqrt_pos.2 (by linarith)

theorem gl_critical_scalar_reconstruction (f : ℝ → ℝ) (x : ℝ)
    (hf₀ : 0 < f x) (hf₁ : f x < 1)
    (hf : HasDerivAt f (-(glCriticalPotential (f x) * f x) / Real.sqrt 2) x) :
    HasDerivAt (fun y => glCriticalPotential (f y)) ((1 - f x ^ 2) / Real.sqrt 2) x := by
  have ha := gl_critical_potential_pos hf₀ hf₁
  have hrad : f x ^ 2 - 1 - 2 * Real.log (f x) ≠ 0 := by
    intro hzero
    simpa [glCriticalPotential, hzero] using ha
  have hlog := (Real.hasDerivAt_log hf₀.ne').comp x hf
  have hs := (((hf.pow 2).sub_const 1).sub (hlog.const_mul 2)).sqrt hrad
  change HasDerivAt (fun y => glCriticalPotential (f y)) _ x at hs
  apply hs.congr_deriv
  simp only [Function.comp_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change
    (2 * f x * (-(glCriticalPotential (f x) * f x) / Real.sqrt 2) -
      2 * ((f x)⁻¹ * (-(glCriticalPotential (f x) * f x) / Real.sqrt 2))) /
      (2 * glCriticalPotential (f x)) = _
  have hroot : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [ha.ne', hf₀.ne', hroot] <;> ring

end Coelestis.CondensedMatter