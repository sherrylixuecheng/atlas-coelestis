import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flux quantization around a superconducting ring (CD-19)

The path is parametrized on [0,L]. The real phase lift θ has equal complex
phase at the endpoints. The zero-current law on the path is θ' = 2e A / ℏ,
where A is the tangential vector potential including the path parametrization.
Integrate the law and use the period of the complex exponential.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open MeasureTheory Set

/-- The circulation is an integer multiple of h/(2e), with h = 2πℏ. -/
theorem ring_flux_quantized (θ A : ℝ → ℝ) (L e hbar : ℝ)
    (hL : 0 ≤ L) (he : 0 < e) (hhbar : 0 < hbar)
    (hA : IntervalIntegrable A volume 0 L)
    (hcurrent : ∀ x ∈ Icc 0 L, HasDerivAt θ ((2 * e / hbar) * A x) x)
    (hphase : Complex.exp ((θ L : ℂ) * Complex.I) =
      Complex.exp ((θ 0 : ℂ) * Complex.I)) :
    ∃ n : ℤ, (∫ x in (0 : ℝ)..L, A x) = n * (2 * Real.pi * hbar / (2 * e)) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hphase
  have hwind : θ L = θ 0 + n * (2 * Real.pi) := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hcurrent x (by simpa [uIcc_of_le hL] using hx))
    (hA.const_mul (2 * e / hbar))
  rw [intervalIntegral.integral_const_mul] at hFTC
  refine ⟨n, ?_⟩
  apply (mul_right_inj' (show 2 * e / hbar ≠ 0 by positivity)).mp
  rw [hFTC, hwind]
  field_simp
  ring

end Coelestis.CondensedMatter
