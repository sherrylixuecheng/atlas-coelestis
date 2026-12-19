import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# AC-16 · Polytropic Bondi sonic conditions

For steady spherical Newtonian inflow with the polytropic equation of state,
the squared sound speed is `c∞² (ρ/ρ∞)^(γ−1)`. The continuity and Bernoulli
integrals determine the differentiable sonic point and its corresponding
mass flux for `1 < γ < 5/3`. This is a local critical-point result.
Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter

namespace Coelestis.Astrophysics

/-- Polytropic sound speed squared, normalized by the state at infinity. -/
noncomputable def bondiSoundSq (γ c ρinf ρ : ℝ) : ℝ :=
  c ^ 2 * (ρ / ρinf) ^ (γ - 1)

/-- Density and velocity derivatives in the steady polytropic wind equation. -/
theorem bondi_polytropic_wind {G M γ c ρinf Mdot : ℝ} {ρ v : ℝ → ℝ}
    (hγ : 1 < γ) (hi : 0 < ρinf)
    (hCont : ∀ x > 0, 4 * Real.pi * x ^ 2 * ρ x * v x = Mdot)
    (hBern : ∀ x > 0, v x ^ 2 / 2 + bondiSoundSq γ c ρinf (ρ x) / (γ - 1)
      - G * M / x = c ^ 2 / (γ - 1))
    {r ρ' v' : ℝ} (hr : 0 < r) (hp : 0 < ρ r)
    (hρ : HasDerivAt ρ ρ' r) (hv : HasDerivAt v v' r) :
    r ^ 2 * (v r ^ 2 - bondiSoundSq γ c ρinf (ρ r)) * v' =
      v r * (2 * bondiSoundSq γ c ρinf (ρ r) * r - G * M) := by
  let a := bondiSoundSq γ c ρinf (ρ r)
  have hratio : 0 < ρ r / ρinf := div_pos hp hi
  have he : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hsd : HasDerivAt (fun x => bondiSoundSq γ c ρinf (ρ x) / (γ - 1))
      (a * (ρ' / ρ r)) r := by
    refine (((((hρ.div_const ρinf).rpow_const (p := γ - 1) (Or.inl hratio.ne')).const_mul (c ^ 2)).div_const (γ - 1))).congr_deriv ?_
    rw [show γ - 1 - 1 = (γ - 1) - (1 : ℝ) from rfl,
      Real.rpow_sub hratio, Real.rpow_one]
    dsimp [a, bondiSoundSq]
    field_simp [hi.ne', hp.ne', he]
  have hF : HasDerivAt (fun x => 4 * Real.pi * x ^ 2 * ρ x * v x)
      (4 * Real.pi * r * (2 * ρ r * v r + r * ρ' * v r + r * ρ r * v')) r :=
    (((((hasDerivAt_id' r).pow 2).const_mul (4 * Real.pi)).fun_mul hρ).fun_mul hv).congr_deriv (by dsimp; ring)
  have hF0 : HasDerivAt (fun x => 4 * Real.pi * x ^ 2 * ρ x * v x) 0 r :=
    (hasDerivAt_const r Mdot).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hr) fun x hx => hCont x hx)
  have h1 : 2 * ρ r * v r + r * ρ' * v r + r * ρ r * v' = 0 :=
    (mul_eq_zero.mp (hF.unique hF0)).resolve_left (by positivity)
  have hB : HasDerivAt (fun x => v x ^ 2 / 2 + bondiSoundSq γ c ρinf (ρ x) / (γ - 1)
      - G * M / x) (v r * v' + a * (ρ' / ρ r) + G * M / r ^ 2) r :=
    (((hv.pow 2).div_const 2).fun_add hsd |>.fun_sub
      ((hasDerivAt_const r (G * M)).fun_div (hasDerivAt_id' r) hr.ne')).congr_deriv (by ring)
  have hB0 : HasDerivAt (fun x => v x ^ 2 / 2 + bondiSoundSq γ c ρinf (ρ x) / (γ - 1)
      - G * M / x) 0 r :=
    (hasDerivAt_const r (c ^ 2 / (γ - 1))).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hr) fun x hx => hBern x hx)
  have h2 := hB.unique hB0
  have hd := div_mul_cancel₀ ρ' hp.ne'
  have hpot := div_mul_cancel₀ (G * M) (pow_ne_zero 2 hr.ne')
  generalize ρ' / ρ r = d at h2 hd
  generalize G * M / r ^ 2 = g at h2 hpot
  have h3 : ρ r * (2 * v r + r * d * v r + r * v') = 0 := by
    linear_combination h1 + r * v r * hd
  have h4 := (mul_eq_zero.mp h3).resolve_left hp.ne'
  change r ^ 2 * (v r ^ 2 - a) * v' = _
  change _ = v r * (2 * a * r - G * M)
  linear_combination r ^ 2 * v r * h2 - a * r * h4 - v r * hpot

/-- The polytropic sonic radius, density and inflow rate of any differentiable
solution that reaches the positive sound speed. -/
theorem bondi_polytropic_sonic {G M γ c ρinf Mdot : ℝ} {ρ v : ℝ → ℝ}
    (hγ : 1 < γ) (hγmax : γ < 5 / 3) (hc : 0 < c) (hi : 0 < ρinf)
    (hCont : ∀ x > 0, 4 * Real.pi * x ^ 2 * ρ x * v x = Mdot)
    (hBern : ∀ x > 0, v x ^ 2 / 2 + bondiSoundSq γ c ρinf (ρ x) / (γ - 1)
      - G * M / x = c ^ 2 / (γ - 1))
    {r ρ' v' : ℝ} (hr : 0 < r) (hp : 0 < ρ r) (hvpos : 0 < v r)
    (hρ : HasDerivAt ρ ρ' r) (hv : HasDerivAt v v' r)
    (hSonic : v r ^ 2 = bondiSoundSq γ c ρinf (ρ r)) :
    let b := 2 / (5 - 3 * γ)
    r = G * M / (2 * (b * c ^ 2)) ∧
      ρ r = ρinf * b ^ (1 / (γ - 1)) ∧
      Mdot = 4 * Real.pi * (b ^ (1 / (γ - 1)) / (4 * b ^ 2) * Real.sqrt b)
        * G ^ 2 * M ^ 2 * ρinf / c ^ 3 := by
  let b := 2 / (5 - 3 * γ)
  have hb : 0 < b := div_pos two_pos (by linarith)
  have hγne : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hw := bondi_polytropic_wind hγ hi hCont hBern hr hp hρ hv
  rw [← hSonic, sub_self, mul_zero, zero_mul, eq_comm, mul_eq_zero] at hw
  have hw' := hw.resolve_left hvpos.ne'
  have hpot : G * M / r = 2 * v r ^ 2 := by
    apply (div_eq_iff hr.ne').mpr
    linarith
  have hber := hBern r hr
  rw [← hSonic, hpot] at hber
  field_simp [hγne] at hber
  have hvSq : v r ^ 2 = b * c ^ 2 := by
    change v r ^ 2 = 2 / (5 - 3 * γ) * c ^ 2
    rw [div_mul_eq_mul_div, eq_div_iff (show 5 - 3 * γ ≠ 0 from (show 0 < 5 - 3 * γ by linarith).ne')]
    linear_combination hber
  have hrs : r = G * M / (2 * (b * c ^ 2)) := by
    apply (eq_div_iff (by positivity)).mpr
    rw [← hvSq]
    nlinarith only [hw']
  have hpow : (ρ r / ρinf) ^ (γ - 1) = b := by
    have he := hSonic.symm.trans hvSq
    unfold bondiSoundSq at he
    exact mul_left_cancel₀ (pow_ne_zero 2 hc.ne') (he.trans (mul_comm _ _))
  have hden : ρ r = ρinf * b ^ (1 / (γ - 1)) := by
    have hh := congrArg (fun z : ℝ => z ^ (1 / (γ - 1))) hpow
    rw [← Real.rpow_mul (div_pos hp hi).le,
      show (γ - 1) * (1 / (γ - 1)) = 1 by field_simp, Real.rpow_one] at hh
    exact ((div_eq_iff hi.ne').mp hh).trans (mul_comm _ _)
  have hvEq : v r = Real.sqrt b * c := by
    have hh : (Real.sqrt b * c) ^ 2 = b * c ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hb.le]
    nlinarith [mul_nonneg (Real.sqrt_nonneg b) hc.le,
      mul_nonneg (sub_nonneg.mpr hvpos.le) (by positivity : 0 ≤ Real.sqrt b * c)]
  change r = G * M / (2 * (b * c ^ 2)) ∧ ρ r = ρinf * b ^ (1 / (γ - 1)) ∧
    Mdot = 4 * Real.pi * (b ^ (1 / (γ - 1)) / (4 * b ^ 2) * Real.sqrt b) * G ^ 2 * M ^ 2 * ρinf / c ^ 3
  refine ⟨hrs, hden, ?_⟩
  calc
    Mdot = 4 * Real.pi * r ^ 2 * ρ r * v r := (hCont r hr).symm
    _ = _ := by
      rw [hden, hvEq, hrs]
      field_simp [hb.ne', hc.ne']
      ring

end Coelestis.Astrophysics
