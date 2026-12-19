import Coelestis.Nonequilibrium.CramerChernoff

namespace Coelestis.Nonequilibrium.Test

open MeasureTheory ProbabilityTheory

/-- A one-sample constant distribution has all exponential moments and attains the bound
at zero tilt when the threshold equals its constant value. -/
example :
    (Measure.dirac (0 : ℝ)).real {_ω : ℝ | (Fintype.card Unit : ℝ) * 2 ≤
      ∑ _i : Unit, (2 : ℝ)} = 1 ∧
    (Measure.dirac (0 : ℝ)).real {_ω : ℝ | (Fintype.card Unit : ℝ) * 2 ≤
      ∑ _i : Unit, (2 : ℝ)} ≤ 1 := by
  constructor
  · norm_num [Measure.real]
  · have h :=
      cramer_chernoff_upper (Measure.dirac (0 : ℝ)) (fun (_ : Unit) (_ : ℝ) => 2) () 2 0
        (fun _ => measurable_const) iIndepFun.of_subsingleton
        (fun _ => IdentDistrib.refl measurable_const.aemeasurable)
        (by simp) le_rfl
    simpa only [cgf_zero, sub_zero, zero_mul, mul_zero, Real.exp_zero] using h

end Coelestis.Nonequilibrium.Test
