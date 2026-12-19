import Coelestis.Nonequilibrium.CramerChernoffProduct

set_option autoImplicit false
namespace Coelestis.Nonequilibrium

open MeasureTheory ProbabilityTheory

example : Real.exp ((0 : ℝ) * (cgf (fun _ : Unit => 0) (Measure.dirac ()) 2 - 2)) = 1 := by simp

example : Integrable (fun _ : Unit => Real.exp ((2 : ℝ) * 0)) (Measure.dirac ()) :=
  integrable_const _

end Coelestis.Nonequilibrium
