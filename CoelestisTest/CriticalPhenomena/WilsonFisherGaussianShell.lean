import Coelestis.CriticalPhenomena.WilsonFisherGaussianShell

/-!
# CP-16 · A one-mode check of the Gaussian shell contribution

At unit momentum, zero bare mass, `u = 6` and `φ = 1`, the stiffness increases
from 1 to 4. The Gaussian partition ratio is 1/2 and the negative logarithm
is `log 2`.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

example : ∀ i : Unit,
    0 < ((fun _ : Unit => (1 : ℝ)) i) ^ 2 + 0 ∧
    0 < ((fun _ : Unit => (1 : ℝ)) i) ^ 2 + 0 + 6 * (1 : ℝ) ^ 2 / 2 := by
  intro i
  norm_num

example :
    -Real.log (wilsonFisherGaussianPartition (fun _ : Unit => 4) /
        wilsonFisherGaussianPartition (fun _ : Unit => 1)) = Real.log 2 := by
  have halfLog : (1 / 2 : ℝ) * Real.log 4 = Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have derived := wilsonFisher_gaussianShellLogRatio (fun _ : Unit => 1) 0 6 1
    (by intro i; norm_num) (by intro i; norm_num)
  norm_num at derived
  exact derived.trans halfLog

end Coelestis.CriticalPhenomena
