import Coelestis.SolidElectronic.WannierStripOverlap

set_option autoImplicit false

namespace CoelestisTest.SolidElectronic

open Coelestis.SolidElectronic

example : ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ ∀ z : ℂ, |z.im| ≤ a → δ ≤ (1 : ℂ).re :=
  wannier_overlap_uniform_strip (fun _ => 1) 1 (by norm_num) continuous_const
    (fun _ => rfl) (by intro; norm_num)

/-- A non-constant periodic overlap `f z = 2 + cos (2π z)` (period `1`), with real part
`2 + cos (2π x) ≥ 1` on the real axis: the theorem gives a uniform strip of positivity. -/
example : ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ ∀ z : ℂ, |z.im| ≤ a →
    δ ≤ (2 + Complex.cos (2 * Real.pi * z)).re := by
  apply wannier_overlap_uniform_strip (fun z => 2 + Complex.cos (2 * Real.pi * z)) 1
    (by norm_num) (by fun_prop)
  · intro z
    simp only [Complex.ofReal_one]
    rw [mul_add, mul_one, Complex.cos_add_two_pi]
  · intro x
    rw [show (2 : ℂ) * Real.pi * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) by push_cast; ring,
      Complex.add_re, Complex.cos_ofReal_re]
    have := Real.neg_one_le_cos (2 * Real.pi * x)
    norm_num
    linarith

end CoelestisTest.SolidElectronic
