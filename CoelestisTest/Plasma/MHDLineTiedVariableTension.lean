import Coelestis.Plasma.MHDLineTiedVariableTension

/-! PL-10 checks. Line-tied string on `[0, 1]` with uniform tension `T = 1`,
displacement `u = x − x²` (zero at both ends), slope `du = 1 − 2x` and
tension force derivative `A = (T du)' = −2`. The energy identity holds, and
both sides equal the known value `∫₀¹ (1 − 2x)² dx = 1/3`. The no-growth
theorem is checked with vanishing tension, where a mode of positive mass
norm and zero growth rate satisfies every hypothesis. -/

set_option autoImplicit false
open MeasureTheory Set intervalIntegral

namespace Coelestis.Plasma.MHDLineTiedVariableTensionTest

theorem string_hu : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x - x ^ 2) (1 - 2 * x) x := by
  intro x
  refine ((hasDerivAt_id x).sub (hasDerivAt_pow 2 x)).congr_deriv ?_
  norm_num

theorem string_hA : ∀ x : ℝ,
    HasDerivAt (fun y : ℝ => (fun _ : ℝ => (1 : ℝ)) y * (fun y : ℝ => 1 - 2 * y) y)
      ((fun _ : ℝ => (-2 : ℝ)) x) x := by
  intro x
  have h := (((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (1 : ℝ)).const_mul (1 : ℝ)
  refine h.congr_deriv ?_
  norm_num

/-- Witness of the energy identity with nonconstant displacement. -/
theorem string_energy :
    (∫ x in (0 : ℝ)..1, -((x - x ^ 2) * -2)) = ∫ x in (0 : ℝ)..1, 1 * (1 - 2 * x) ^ 2 :=
  mhd_line_tied_tension_energy 1 (fun _ => 1) (fun x => x - x ^ 2) (fun x => 1 - 2 * x)
    (fun _ => -2) string_hu string_hA continuous_const (by fun_prop) continuous_const
    (by norm_num) (by norm_num)

/-- Known answer: the bending energy is `1/3`. -/
theorem string_energy_value : (∫ x in (0 : ℝ)..1, 1 * (1 - 2 * x) ^ 2) = 1 / 3 := by
  have hF : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => y - 2 * y ^ 2 + 4 / 3 * y ^ 3) (1 * (1 - 2 * x) ^ 2) x := by
    intro x _
    refine (((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).const_mul 2)).add
      ((hasDerivAt_pow 3 x).const_mul (4 / 3))).congr_deriv ?_
    norm_num <;> ring
  rw [integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun x : ℝ => 1 * (1 - 2 * x) ^ 2).intervalIntegrable 0 1)]
  norm_num

/-- The work done against the tension force, read through the theorem. -/
example : (∫ x in (0 : ℝ)..1, -((x - x ^ 2) * -2)) = 1 / 3 :=
  string_energy.trans string_energy_value

/-- Known answer: the mass norm of the mode with unit density is `1/30`. -/
theorem string_mass_value : (∫ x in (0 : ℝ)..1, 1 * (x - x ^ 2) ^ 2) = 1 / 30 := by
  have hF : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => y ^ 3 / 3 - y ^ 4 / 2 + y ^ 5 / 5) (1 * (x - x ^ 2) ^ 2) x := by
    intro x _
    refine ((((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 4 x).div_const 2)).add
      ((hasDerivAt_pow 5 x).div_const 5)).congr_deriv ?_
    norm_num <;> ring
  rw [integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun x : ℝ => 1 * (x - x ^ 2) ^ 2).intervalIntegrable 0 1)]
  norm_num

/-- No-growth witness with zero tension: growth rate 0, unit density, mode
`u = x − x²` of positive mass norm, force `A = 0 = growth² ρ u`. -/
example := mhd_line_tied_no_real_growth 1 0 zero_le_one (fun _ => 0) (fun _ => 1)
  (fun x => x - x ^ 2) (fun x => 1 - 2 * x) (fun _ => 0) string_hu
  (fun x => ((hasDerivAt_const x (0 : ℝ)).mul
    (((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (1 : ℝ))).congr_deriv (by norm_num))
  continuous_const (by fun_prop) continuous_const (by norm_num) (by norm_num)
  (fun _ _ => le_rfl) (lt_of_lt_of_eq (by norm_num : (0 : ℝ) < 1 / 30) string_mass_value.symm)
  (fun _ => by norm_num)

end Coelestis.Plasma.MHDLineTiedVariableTensionTest
