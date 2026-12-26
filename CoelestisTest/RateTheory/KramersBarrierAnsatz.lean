import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Coelestis.RateTheory.KramersBarrierAnsatz

/-! # Kramers' barrier ansatz: witness and known answer (RT-08.4, RT-08.5)

* Witness: `β = γ = λ = 1` and `ω_b = √2` satisfy `λ(λ + γ) = ω_b²`, and the error-function
  profile `ζ(u) = ∫₀ᵘ e^{−s²/2} ds` satisfies Kramers' profile equation by RT-08.5, so every
  hypothesis of `kramersBarrier_ansatz_stationary` holds together with a non-constant profile.
* Known answer: the Gaussian profile derivative at `u = 0` is `1`. -/

set_option autoImplicit false

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory

/-- The Gaussian `ζ'` for `β = γ = λ = 1`. -/
private noncomputable def ζ₁' (s : ℝ) : ℝ := Real.exp (-(1 * 1) * s ^ 2 / (2 * 1))

private theorem ζ₁'_continuous : Continuous ζ₁' := by
  unfold ζ₁'
  fun_prop

/-- Known answer: `ζ'(0) = 1`. -/
example : ζ₁' 0 = 1 := by
  simp [ζ₁']

/-- Witness: all hypotheses of `kramersBarrier_ansatz_stationary` hold together. -/
example (q v : ℝ) :
    v * deriv (fun q' => (fun u => ∫ s in (0 : ℝ)..u, ζ₁' s) (v - (1 + 1) * q')) q +
        Real.sqrt 2 ^ 2 * q *
          deriv (fun v' => (fun u => ∫ s in (0 : ℝ)..u, ζ₁' s) (v' - (1 + 1) * q)) v =
      -1 * v * deriv (fun v' => (fun u => ∫ s in (0 : ℝ)..u, ζ₁' s) (v' - (1 + 1) * q)) v +
        1 / 1 * deriv (deriv fun v' =>
          (fun u => ∫ s in (0 : ℝ)..u, ζ₁' s) (v' - (1 + 1) * q)) v :=
  kramersBarrier_ansatz_stationary (Real.sqrt 2) 1 1 1 one_ne_zero
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    (fun u => ∫ s in (0 : ℝ)..u, ζ₁' s) ζ₁'
    (fun u => -(1 * 1) * u / 1 * Real.exp (-(1 * 1) * u ^ 2 / (2 * 1)))
    (fun u => (ζ₁'_continuous.integral_hasStrictDerivAt 0 u).hasDerivAt)
    (fun u => (kramersProfile_gaussian 1 1 1 one_ne_zero u).1)
    (fun u => (kramersProfile_gaussian 1 1 1 one_ne_zero u).2) q v

end CoelestisTest.RateTheory
