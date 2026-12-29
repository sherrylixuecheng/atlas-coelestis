import Coelestis.AMOPhysics.FanoUnboundedCauchy

/-!
# AM-28 · An asymmetric unbounded continuum with a Lorentzian density

On the continuum `(-1, ∞)`, the density `1/(1 + u²)` is continuous and
integrable, including the right tail beyond the symmetric core `(-1, 1]`.
The negative imaginary boundary value at zero is exactly `π`.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

example :
    Tendsto (fun r : ℝ => -((∫ u in Ioi (-1 : ℝ),
      (((1 + u ^ 2)⁻¹ : ℝ) : ℂ) / ((r : ℂ) * I - u)).im)) (𝓝[>] 0) (𝓝 Real.pi) := by
  let g (u : ℝ) := (1 + u ^ 2)⁻¹
  have hg : Continuous g := (continuous_const.add (continuous_id.pow 2)).inv₀
    (fun u => by change 1 + u ^ 2 ≠ 0; positivity)
  have hcore : Ioc ((0 : ℝ) - 1) (0 + 1) ⊆ Ioi (-1) := by
    intro u hu
    change (-1 : ℝ) < u
    simpa only [zero_sub] using hu.1
  have htail : IntegrableOn g (Ioi (-1 : ℝ) \ Ioc (0 - 1) (0 + 1)) :=
    integrable_inv_one_add_sq.integrableOn
  simpa only [g, Complex.ofReal_zero, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0),
    add_zero, inv_one, mul_one] using
    fano_unbounded_cauchy_imag_limit 0 1 (Ioi (-1)) g zero_lt_one measurableSet_Ioi hcore hg htail

end Coelestis.AMOPhysics
