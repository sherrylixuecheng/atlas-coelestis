import Coelestis.QuantumFieldTheory.SpacelikeAnalyticContinuation

open Set Filter Topology
namespace Coelestis.QuantumFieldTheory

example : EqOn (fun z : ℂ => z) id univ := by
  apply equal_time_scalar_continuation analyticOnNhd_id analyticOnNhd_id
    isPreconnected_univ (mem_univ _)
  intro r _
  rfl

/-- Non-identity representatives on the disc `|z| < 2`: `exp (2z)` and `exp z · exp z`
agree on the spacelike ray, hence on the whole disc, in particular at `z = i`. The conclusion
also follows from `Complex.exp_add`; the example witnesses the hypotheses for non-identity
analytic functions on a bounded disc. -/
example : Complex.exp (2 * Complex.I) = Complex.exp Complex.I * Complex.exp Complex.I := by
  have hU : IsOpen (Metric.ball (0 : ℂ) 2) := Metric.isOpen_ball
  have h := equal_time_scalar_continuation (U := Metric.ball (0 : ℂ) 2)
    (F := fun z => Complex.exp (2 * z)) (G := fun z => Complex.exp z * Complex.exp z)
    ((by fun_prop : Differentiable ℂ fun z : ℂ => Complex.exp (2 * z)).differentiableOn
      |>.analyticOnNhd hU)
    ((by fun_prop : Differentiable ℂ fun z : ℂ => Complex.exp z * Complex.exp z).differentiableOn
      |>.analyticOnNhd hU)
    (convex_ball _ _).isPreconnected
    (by rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_one]; norm_num)
    (fun r _ => by simp only [← Complex.exp_add, two_mul])
  exact h (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_I]; norm_num)

end Coelestis.QuantumFieldTheory
