import Coelestis.Plasma.VlasovIntegratedFieldMoment
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Plasma

-- Exact accumulation of a linearly growing force envelope.
private theorem integral_linearEnvelope (t : ℝ) :
    (∫ s in (0 : ℝ)..t, 2 * s) = t ^ 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

-- This moment root grows more slowly than the nonconstant envelope.
example (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (1 + t ^ 2 / 2) ^ 2 ≤ (1 + t ^ 2) ^ 2 := by
  have hDeriv (s : ℝ) : HasDerivAt (fun r : ℝ => 1 + r ^ 2 / 2) s s := by
    convert ((hasDerivAt_pow 2 s).div_const 2).const_add 1 using 1 <;> ring
  have hRate (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      deriv (fun r : ℝ => (1 + r ^ 2 / 2) ^ 2) s ≤
        (2 : ℝ) * (2 * s) * (1 + s ^ 2 / 2) ^ (2 - 1) := by
    rw [((hDeriv s).fun_pow 2).deriv]
    have hSign : 0 ≤ s * (1 + s ^ 2 / 2) := mul_nonneg hs.1 (by positivity)
    norm_num <;> nlinarith only [hSign]
  have h := vlasov_moment_le_pow_of_integrated_rate 2 1 (fun s => 2 * s) (fun s => 1 + s ^ 2 / 2)
    (fun s => s) (by decide) (by fun_prop) (fun s _ => by positivity)
    (fun s _ => hDeriv s) hRate t ht
  simpa [integral_linearEnvelope] using h

example : (∫ s in (0 : ℝ)..(1 / 2 : ℝ), 2 * s) = 1 / 4 := by
  rw [integral_linearEnvelope]
  norm_num

end Coelestis.Plasma
