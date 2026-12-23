import Coelestis.Microstructure.GrooveEnergyDifferentiation

/-! # Zero difference of two identical groove solutions. -/
set_option autoImplicit false
namespace Coelestis.Microstructure

open MeasureTheory Set

example : HasDerivAt (fun _ : ℝ => ∫ x in Ioi (0 : ℝ), (0 : ℝ) ^ 2) 0 1 := by
  simpa using groove_energy_differentiation (fun _ _ => 0) (fun _ _ => 0) 1 1
    (by norm_num) (by simp) (by intros; fun_prop) (by fun_prop)
    (by intros; simpa using hasDerivAt_const _ (0 : ℝ))
    ⟨1 / 2, fun _ => 0, by norm_num, by norm_num, by simp, by simp⟩

/-! Non-degenerate instance: the decaying profile `u(s, x) = e^{-(s+x)}` with `u₄ = u`
(the fourth `x`-derivative of `e^{-x}`) solves `∂ₛu = -B u₄` for `B = 1`.
Known answer: `E(s) = ∫₀^∞ u² = e^{-2s}/2`, so `E'(1) = -e^{-2}`. -/

private lemma groove_sq (s x : ℝ) :
    Real.exp (-(s + x)) * Real.exp (-(s + x)) = Real.exp (-(2 * s)) * Real.exp (-2 * x) := by
  rw [← Real.exp_add, ← Real.exp_add]
  ring_nf

private lemma groove_L2 : IntegrableOn (fun x => Real.exp (-(1 + x)) ^ 2) (Ioi 0) := by
  refine IntegrableOn.congr_fun (f := fun x => Real.exp (-(2 * 1)) * Real.exp (-2 * x))
    ?_ (fun x _ => ?_) measurableSet_Ioi
  · exact (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul _
  · simp only [sq, groove_sq]

example : HasDerivAt (fun s => ∫ x in Ioi (0 : ℝ), Real.exp (-(s + x)) ^ 2)
    (-2 * 1 * (∫ x in Ioi (0 : ℝ), Real.exp (-(1 + x)) * Real.exp (-(1 + x)))) 1 :=
  groove_energy_differentiation (fun s x => Real.exp (-(s + x)))
    (fun s x => Real.exp (-(s + x))) 1 1 one_pos groove_L2
    (fun s _ => (by fun_prop : Continuous fun x => Real.exp (-(s + x))).aestronglyMeasurable)
    ((by fun_prop : Continuous fun x => Real.exp (-(1 + x))).aestronglyMeasurable)
    (fun s _ x _ => by simpa using ((hasDerivAt_id s).add_const x).neg.exp)
    ⟨1 / 2, fun x => 2 * Real.exp (-x), by norm_num, by norm_num,
      (integrableOn_exp_neg_Ioi 0).const_mul 2, by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx s hs
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        have hx0 : 0 < x := hx
        have hle : Real.exp (-(s + x)) * Real.exp (-(s + x)) ≤ Real.exp (-x) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have hnn : 0 ≤ Real.exp (-(s + x)) * Real.exp (-(s + x)) := by positivity
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith⟩

-- Known answer for the derivative delivered by the theorem.
example : -2 * 1 * (∫ x in Ioi (0 : ℝ), Real.exp (-(1 + x)) * Real.exp (-(1 + x))) =
    -Real.exp (-2) := by
  simp_rw [groove_sq]
  rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
  norm_num
  ring

end Coelestis.Microstructure
