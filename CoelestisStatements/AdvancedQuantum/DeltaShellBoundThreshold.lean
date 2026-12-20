import Mathlib

/-!
# QA-07 · Bound-state threshold of an attractive radial delta shell

A Dirichlet half-line mode with an attractive jump at a single interior
radius a is matched to a decaying exterior. The derivative jump reduces to
a strictly monotone integral equation for the binding rate. There is one
positive binding rate precisely when g a > 1, and the zero-energy
bounded profile matches precisely at g a = 1. This derives the bound-state
and threshold side of the Levinson count for a nontrivial localized
interaction. The scattering phase winding and general short-range
case remain separate.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.AdvancedQuantum

/-- Regular solution of the constant-coefficient negative-energy equation in the inner region. -/
noncomputable def deltaShellInner (κ x : ℝ) : ℝ := Real.exp (κ * x) - Real.exp (-κ * x)

/-- Exterior decaying solution normalized to match the inner value at the shell. -/
noncomputable def deltaShellOuter (a κ x : ℝ) : ℝ :=
  deltaShellInner κ a * Real.exp (-κ * (x - a))

/-- Residual of the additive derivative jump at the interior shell. -/
noncomputable def deltaShellJump (a g κ : ℝ) : ℝ :=
  deriv (deltaShellOuter a κ) a - deriv (deltaShellInner κ) a + g * deltaShellInner κ a

/-- Exponential matching reduces to the explicit binding-rate equation. -/
theorem delta_shell_jump_equation (a g κ : ℝ) :
    deltaShellJump a g κ = 0 ↔ 2 * κ = g * (1 - Real.exp (-2 * κ * a)) := by
  have hIn : HasDerivAt (deltaShellInner κ)
      (Real.exp (κ * a) * κ - Real.exp (-κ * a) * (-κ)) a := by
    change HasDerivAt ((fun y : ℝ => Real.exp (κ * y)) - fun y => Real.exp (-κ * y)) _ a
    simpa [id] using (((hasDerivAt_id a).const_mul κ).exp.sub
      ((hasDerivAt_id a).const_mul (-κ)).exp)
  have hOut : HasDerivAt (deltaShellOuter a κ) (deltaShellInner κ a * (-κ)) a := by
    change HasDerivAt (fun y => deltaShellInner κ a * Real.exp (-κ * (y - a))) _ a
    simpa [id] using
      ((((hasDerivAt_id a).sub_const a).const_mul (-κ)).exp.const_mul (deltaShellInner κ a))
  have hScale : Real.exp (-κ * a) = Real.exp (κ * a) * Real.exp (-2 * κ * a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [deltaShellJump, hOut.deriv, hIn.deriv, deltaShellInner, hScale]
  rw [show (Real.exp (κ * a) - Real.exp (κ * a) * Real.exp (-2 * κ * a)) * (-κ) -
      (Real.exp (κ * a) * κ - Real.exp (κ * a) * Real.exp (-2 * κ * a) * (-κ)) +
        g * (Real.exp (κ * a) - Real.exp (κ * a) * Real.exp (-2 * κ * a)) =
      Real.exp (κ * a) * (g * (1 - Real.exp (-2 * κ * a)) - 2 * κ) by ring]
  rw [mul_eq_zero, or_iff_right (Real.exp_pos _).ne', sub_eq_zero, eq_comm]

/-- Monotone binding function, with its zero-energy value defined by the integral. -/
noncomputable def deltaShellBinding (a κ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * a), Real.exp (-κ * x)

/-- Closed form of the binding function at nonzero binding rate. -/
theorem delta_shell_binding_eval (a κ : ℝ) (hκ : κ ≠ 0) :
    deltaShellBinding a κ = (1 - Real.exp (-2 * κ * a)) / κ := by
  let F (x : ℝ) := Real.exp (-κ * x) / (-κ)
  have hF (x : ℝ) : HasDerivAt F (Real.exp (-κ * x)) x := by
    simpa [F, id, hκ] using (((hasDerivAt_id x).const_mul (-κ)).exp.div_const (-κ))
  have hC : Continuous (fun x => Real.exp (-κ * x)) := by fun_prop
  rw [deltaShellBinding, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hF x) (hC.intervalIntegrable _ _)]
  dsimp [F]
  rw [mul_zero, Real.exp_zero, show -κ * (2 * a) = -2 * κ * a by ring]
  field_simp [hκ]
  <;> ring

/-- The strictly decreasing binding function gives one positive decay rate
above the threshold and none at or below it. -/
theorem delta_shell_positive_rate_exists_unique (a g : ℝ) (ha : 0 < a) (hg : 0 < g) :
    (∃! κ : ℝ, 0 < κ ∧ deltaShellJump a g κ = 0) ↔ 1 < g * a := by
  have hContinuous : Continuous (deltaShellBinding a) := by
    unfold deltaShellBinding
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    fun_prop
  have hStrict : StrictAnti (deltaShellBinding a) := by
    intro x y hxy
    unfold deltaShellBinding
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by positivity) (by fun_prop) (by fun_prop)
    · intro z hz
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hxy.le hz.1.le]
    · refine ⟨a, ⟨ha.le, by linarith⟩, Real.exp_lt_exp.mpr ?_⟩
      nlinarith [mul_lt_mul_of_pos_right hxy ha]
  have hZero : deltaShellBinding a 0 = 2 * a := by simp [deltaShellBinding]
  have hRoot (κ : ℝ) (hκ : 0 < κ) : deltaShellJump a g κ = 0 ↔
      deltaShellBinding a κ = 2 / g := by
    rw [delta_shell_jump_equation, delta_shell_binding_eval a κ hκ.ne']
    rw [div_eq_div_iff hκ.ne' hg.ne']
    constructor <;> intro h <;> linear_combination -h
  constructor
  · rintro ⟨κ, ⟨hκ, hMatch⟩, _⟩
    have hs := hStrict hκ
    rw [hZero, (hRoot κ hκ).mp hMatch] at hs
    have hh := (div_lt_iff₀ hg).mp hs
    nlinarith
  · intro hThreshold
    let M := g + 1
    have hM : 0 < M := by dsimp [M]; positivity
    have hTop : deltaShellBinding a M < 2 / g := by
      rw [delta_shell_binding_eval a M hM.ne']
      calc
        _ < 1 / M := div_lt_div_of_pos_right (by linarith [Real.exp_pos (-2 * M * a)]) hM
        _ ≤ 2 / g := by
          rw [div_le_div_iff₀ hM hg]
          dsimp [M]
          linarith
    have hBottom : 2 / g < deltaShellBinding a 0 := by
      rw [hZero, div_lt_iff₀ hg]
      nlinarith
    obtain ⟨κ, hκ, hEq⟩ := intermediate_value_Icc' hM.le hContinuous.continuousOn
      ⟨hTop.le, hBottom.le⟩
    have hκp : 0 < κ := by
      refine lt_of_le_of_ne hκ.1 ?_
      intro h
      subst κ
      linarith
    refine ⟨κ, ⟨hκp, (hRoot κ hκp).mpr hEq⟩, fun η hη => hStrict.injective ?_⟩
    exact ((hRoot η hη.1).mp hη.2).trans hEq.symm

/-- The zero-energy inner linear mode and exterior constant mode satisfy the
jump condition exactly at resonance. -/
theorem delta_shell_zero_energy_threshold (a g : ℝ) :
    (deriv (fun _ : ℝ => a) a - deriv (fun x : ℝ => x) a = -g * a) ↔ g * a = 1 := by
  simp only [deriv_const, deriv_id'', Pi.one_apply, zero_sub]
  constructor <;> intro h <;> linarith

end Coelestis.AdvancedQuantum
