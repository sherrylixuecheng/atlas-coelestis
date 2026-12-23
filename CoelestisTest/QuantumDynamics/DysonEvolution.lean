import Coelestis.QuantumDynamics.DysonEvolution

/-! QD-11 · A varying generator and its initial condition. -/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

example : dysonEvolution (fun s : ℝ => s) 0 = 1 :=
  dysonEvolution_zero _

example : HasDerivAt (dysonEvolution (fun s : ℝ => s))
    (dysonEvolution (fun s : ℝ => s) 1) 1 := by
  have h := dysonEvolution_hasDerivAt (fun s : ℝ => s) continuous_id 2 2
    (by norm_num) (by
      intro s hs
      simpa [Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2)
    1 (by constructor <;> norm_num)
  simpa [one_mul] using h

example : dysonEvolution (fun s : ℝ => s) 0 = 1 ∧
    HasDerivAt (dysonEvolution (fun s : ℝ => s))
      (dysonEvolution (fun s : ℝ => s) 1) 1 := by
  simpa [one_mul] using dysonEvolution_initial_and_ode (fun s : ℝ => s) continuous_id 2 2
    (by norm_num) (by
      intro s hs
      simpa [Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2)
    1 (by constructor <;> norm_num)

end Coelestis.QuantumDynamics
