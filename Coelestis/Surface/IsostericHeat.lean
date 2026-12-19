import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Isosteric heat of adsorption for the Langmuir isotherm

**Theory.** The isosteric heat of adsorption is defined from an adsorption isotherm by the
Clausius–Clapeyron-type relation `q_st = R T² (∂ ln P / ∂T)_θ`, the derivative being taken along
an isostere (fixed coverage `θ`). For the Langmuir isotherm `θ = K P/(1 + K P)` with an
equilibrium constant of van 't Hoff form `K(T) = K₀ exp(q/(R T))`, the isostere is
`P(T) = θ/((1 − θ) K(T))`, and the isosteric heat equals the constant `q` at every coverage and
temperature.

**Setting and assumptions.** Ideal Langmuir adsorption (identical independent sites, no lateral
interactions); a temperature-independent pre-exponential factor `K₀ > 0` and adsorption energy
`q`; gas constant `R > 0`, temperature `T > 0`, coverage `0 < θ < 1`, pressure `P ≥ 0`. These
are explicit hypotheses.

**Version.** Langmuir with constant `q` and constant `K₀`. The isostere is identified exactly
(`langmuir_isostere_iff`), and the definition `R T² d ln P/dT` along it is evaluated
(`isosteric_heat_langmuir`): it is `q`, independent of `θ` and `T`.

**Proof sketch.** On the isostere `ln P = ln θ − ln(1 − θ) − ln K₀ − q/(R T)`, whose
`T`-derivative is `q/(R T²)`.

**Not covered.** Thermodynamic derivation of the Clausius–Clapeyron relation for adsorption
(the identification of `q_st` with a differential enthalpy), temperature-dependent `K₀`
(e.g. `T^(−1/2)` prefactors), heterogeneous surfaces and lateral interactions (Frumkin/Temkin),
which make `q_st` depend on coverage, and non-ideal gas phases.

Direction 23 (surface science and catalysis). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Surface

open Real

/-- Langmuir coverage `θ = K P / (1 + K P)`. -/
noncomputable def langmuirCoverage (K P : ℝ) : ℝ :=
  K * P / (1 + K * P)

/-- Van 't Hoff form of the Langmuir constant, `K(T) = K₀ exp(q/(R T))`. -/
noncomputable def langmuirConstant (K₀ q R T : ℝ) : ℝ :=
  K₀ * Real.exp (q / (R * T))

/-- Pressure on the Langmuir isostere of coverage `θ` at temperature `T`,
`P(T) = θ / ((1 − θ) K(T))`. -/
noncomputable def isostericPressure (K₀ q R θ T : ℝ) : ℝ :=
  θ / ((1 - θ) * langmuirConstant K₀ q R T)

/-- **The Langmuir isostere.** At fixed temperature, a pressure `P ≥ 0` gives Langmuir coverage
`θ ∈ (0, 1)` if and only if it is the isosteric pressure `θ / ((1 − θ) K(T))`. -/
theorem langmuir_isostere_iff {K₀ q R θ T P : ℝ} (hK₀ : 0 < K₀) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hP : 0 ≤ P) :
    langmuirCoverage (langmuirConstant K₀ q R T) P = θ ↔ P = isostericPressure K₀ q R θ T := by
  unfold langmuirCoverage isostericPressure
  have hK : 0 < langmuirConstant K₀ q R T := mul_pos hK₀ (Real.exp_pos _)
  set K := langmuirConstant K₀ q R T
  have hD : 0 < 1 + K * P := by positivity
  have h1θ : 0 < 1 - θ := by linarith
  rw [div_eq_iff hD.ne', eq_div_iff (mul_pos h1θ hK).ne']
  constructor <;> intro h <;> linarith

/-- Along the Langmuir isostere, `d ln P/dT = q/(R T²)`. -/
theorem hasDerivAt_log_isostericPressure {K₀ q R θ T : ℝ} (hK₀ : 0 < K₀) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hR : 0 < R) (hT : 0 < T) :
    HasDerivAt (fun T => Real.log (isostericPressure K₀ q R θ T)) (q / (R * T ^ 2)) T := by
  have h1θ : 0 < 1 - θ := by linarith
  have hfun : (fun T => Real.log (isostericPressure K₀ q R θ T)) =
      fun T => (Real.log θ - Real.log (1 - θ) - Real.log K₀) - q / R * T⁻¹ := by
    funext T
    unfold isostericPressure langmuirConstant
    rw [Real.log_div hθ0.ne' (by positivity), Real.log_mul h1θ.ne' (by positivity),
      Real.log_mul hK₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [div_mul_eq_div_div, div_eq_mul_inv q]
    ring
  rw [hfun]
  have h := ((hasDerivAt_inv hT.ne').const_mul (q / R)).const_sub
    (Real.log θ - Real.log (1 - θ) - Real.log K₀)
  convert h using 1
  field_simp

/-- **Isosteric heat of the Langmuir isotherm.** For `K(T) = K₀ exp(q/(R T))`, the isosteric heat
`R T² (∂ ln P/∂T)_θ` equals `q` at every coverage `0 < θ < 1` and temperature `T > 0`. -/
theorem isosteric_heat_langmuir {K₀ q R θ T : ℝ} (hK₀ : 0 < K₀) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hR : 0 < R) (hT : 0 < T) :
    R * T ^ 2 * deriv (fun T => Real.log (isostericPressure K₀ q R θ T)) T = q := by
  rw [(hasDerivAt_log_isostericPressure hK₀ hθ0 hθ1 hR hT).deriv]
  field_simp

end Coelestis.Surface
