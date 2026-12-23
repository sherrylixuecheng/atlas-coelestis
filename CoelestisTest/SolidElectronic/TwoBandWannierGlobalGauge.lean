import Coelestis.SolidElectronic.TwoBandWannierGlobalGauge

/-!
# BS-10 · Tests for the global two-band Wannier gauge

Non-vacuity: the real symmetric rank-one projector `½ [[1, 1], [1, 1]]` is idempotent with
trace one, so `twoBand_wannier_gauge_unit` applies; the constant entire periodic model
`a = 1`, `b = 0` is real on the real axis with positive discriminant, so
`twoBand_wannier_global_exponential` applies. Known answers: when one column of the
projector vanishes the gauge is still normalized, and the gauge of `½ [[1, 1], [1, 1]]`
has first component `(1 + i)/2`.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidElectronic

/-- Known answer: the gauge stays normalized when the first column vanishes. -/
example :
    ∑ i, ‖twoBandWannierGauge (!![(0 : ℂ), 0; 0, 1]) i‖ ^ 2 = 1 := by
  simp [Fin.sum_univ_two, twoBandWannierGauge, Complex.norm_I]

/-- Known answer: the first component of the gauge of the rank-one projector. -/
example : twoBandWannierGauge !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2] 0 =
    1 / 2 + Complex.I * (1 / 2) := by
  simp [twoBandWannierGauge]

/-- Non-vacuity: a real symmetric idempotent of trace one; the theorem normalizes its gauge. -/
example : ∑ i, ‖twoBandWannierGauge !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2] i‖ ^ 2 = 1 :=
  twoBand_wannier_gauge_unit _
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [Matrix.trace, Fin.sum_univ_two])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp)
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)

/-- Non-vacuity: the constant gapped model satisfies all hypotheses of the global theorem. -/
example := twoBand_wannier_global_exponential (fun _ => 1) (fun _ => 0)
  (differentiable_const _) (differentiable_const _) (fun _ => rfl) (fun _ => rfl)
  (fun _ => ⟨by simp, by simp⟩) (fun _ => by simp)

/-- A dispersing real symmetric model: `a ≡ 2`, `b(z) = cos z` (entire, `2π`-periodic, real on
the real axis) with discriminant `4 + cos² x > 0`. The global exponential gauge theorem applies. -/
example := twoBand_wannier_global_exponential (fun _ => 2) Complex.cos
  (differentiable_const _) Complex.differentiable_cos (fun _ => rfl) Complex.cos_periodic
  (fun x => ⟨by simp, Complex.cos_ofReal_im x⟩)
  (fun x => by
    rw [← Complex.ofReal_cos]
    simp [sq, Complex.mul_re]
    nlinarith [mul_self_nonneg (Real.cos x)])

end Coelestis.SolidElectronic
