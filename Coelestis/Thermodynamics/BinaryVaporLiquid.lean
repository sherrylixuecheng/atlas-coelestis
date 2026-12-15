import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# TH-22 · Binary vapor–liquid coexistence

At an interior point on a differentiable binary coexistence branch, each component has
the same chemical-potential differential in both phases. The component differential
uses partial molar entropies and volumes and the composition curvature of the molar
Gibbs energy. Averaging with the mole fractions of either phase eliminates that phase's
composition differential and yields the two Gibbs–Konovalov equations.

If the liquid composition serves as local coordinate and the corresponding jump and
liquid Gibbs curvature are nonzero, equal compositions characterize a stationary
pressure at fixed temperature or a stationary temperature at fixed pressure.
In the ideal-vapor, negligible-liquid-volume approximation at fixed temperature, the
liquid Gibbs–Duhem differential gives the Duhem–Margules partial-pressure relation.
The branch and differential laws are inputs. No phase-diagram existence, stability,
or strict-extremum classification is asserted.
-/

namespace Coelestis.Thermodynamics

/-- Binary molar average with first-component mole fraction `x`. -/
noncomputable def binaryMolarAverage (x a b : ℝ) : ℝ := x * a + (1 - x) * b

/-- The Gibbs–Konovalov equations follow from matching both component differentials.
`Δsᵢ` and `Δvᵢ` denote vapor minus liquid partial molar quantities, and
`kL` and `kV` are the two fixed-temperature, fixed-pressure Gibbs curvatures. -/
theorem gibbsKonovalov {x y Δs₁ Δs₂ Δv₁ Δv₂ kL kV dx dy dT dP : ℝ}
    (hFirst : -Δs₁ * dT + Δv₁ * dP + (1 - y) * kV * dy -
      (1 - x) * kL * dx = 0)
    (hSecond : -Δs₂ * dT + Δv₂ * dP - y * kV * dy + x * kL * dx = 0) :
    (-binaryMolarAverage y Δs₁ Δs₂ * dT + binaryMolarAverage y Δv₁ Δv₂ * dP +
      (x - y) * kL * dx = 0) ∧
    (-binaryMolarAverage x Δs₁ Δs₂ * dT + binaryMolarAverage x Δv₁ Δv₂ * dP +
      (x - y) * kV * dy = 0) := by
  unfold binaryMolarAverage
  constructor
  · linear_combination y * hFirst + (1 - y) * hSecond
  · linear_combination x * hFirst + (1 - x) * hSecond

/-- Along an isothermal branch parameterized by liquid composition, pressure is
stationary exactly at equal compositions, if the weighted volume jump and liquid
Gibbs curvature are nonzero. -/
theorem gibbsKonovalov_pressure_stationary_iff {x y Δs₁ Δs₂ Δv₁ Δv₂ kL kV dy dP : ℝ}
    (hFirst : -Δs₁ * 0 + Δv₁ * dP + (1 - y) * kV * dy -
      (1 - x) * kL * 1 = 0)
    (hSecond : -Δs₂ * 0 + Δv₂ * dP - y * kV * dy + x * kL * 1 = 0)
    (hJump : binaryMolarAverage y Δv₁ Δv₂ ≠ 0) (hCurve : kL ≠ 0) :
    dP = 0 ↔ x = y := by
  have h := (gibbsKonovalov hFirst hSecond).1
  simp only [mul_zero, zero_add, mul_one] at h
  constructor
  · intro hPressure
    rw [hPressure, mul_zero, zero_add] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hCurve)
  · intro hComposition
    rw [hComposition, sub_self, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hJump

/-- Along an isobaric branch parameterized by liquid composition, temperature is
stationary exactly at equal compositions, if the weighted entropy jump and liquid
Gibbs curvature are nonzero. -/
theorem gibbsKonovalov_temperature_stationary_iff
    {x y Δs₁ Δs₂ Δv₁ Δv₂ kL kV dy dT : ℝ}
    (hFirst : -Δs₁ * dT + Δv₁ * 0 + (1 - y) * kV * dy -
      (1 - x) * kL * 1 = 0)
    (hSecond : -Δs₂ * dT + Δv₂ * 0 - y * kV * dy + x * kL * 1 = 0)
    (hJump : binaryMolarAverage y Δs₁ Δs₂ ≠ 0) (hCurve : kL ≠ 0) :
    dT = 0 ↔ x = y := by
  have h := (gibbsKonovalov hFirst hSecond).1
  simp only [mul_zero, add_zero, mul_one] at h
  constructor
  · intro hTemperature
    rw [hTemperature, mul_zero, zero_add] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hCurve)
  · intro hComposition
    rw [hComposition, sub_self, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hJump)

/-- At fixed temperature, an ideal vapor gives the component chemical-potential
rates `RT * dpᵢ / pᵢ`. If the liquid pressure term is neglected, its Gibbs–Duhem
differential implies the Duhem–Margules relation for the positive partial pressures. -/
theorem duhemMargules {p₁ p₂ : ℝ → ℝ} {x RT standard₁ standard₂ dp₁ dp₂ dμ₁ dμ₂ : ℝ}
    (hRT : 0 < RT) (hPressure₁ : 0 < p₁ x) (hPressure₂ : 0 < p₂ x)
    (hp₁ : HasDerivAt p₁ dp₁ x) (hp₂ : HasDerivAt p₂ dp₂ x)
    (hFirst : HasDerivAt (fun t => standard₁ + RT * Real.log (p₁ t)) dμ₁ x)
    (hSecond : HasDerivAt (fun t => standard₂ + RT * Real.log (p₂ t)) dμ₂ x)
    (hLiquid : binaryMolarAverage x dμ₁ dμ₂ = 0) :
    binaryMolarAverage x (dp₁ / p₁ x) (dp₂ / p₂ x) = 0 := by
  have hμ₁ := hFirst.unique (((hp₁.log hPressure₁.ne').const_mul RT).const_add standard₁)
  have hμ₂ := hSecond.unique (((hp₂.log hPressure₂.ne').const_mul RT).const_add standard₂)
  rw [hμ₁, hμ₂] at hLiquid
  have h : RT * binaryMolarAverage x (dp₁ / p₁ x) (dp₂ / p₂ x) = 0 := by
    convert hLiquid using 1
    unfold binaryMolarAverage
    ring
  exact (mul_eq_zero.mp h).resolve_left hRT.ne'

end Coelestis.Thermodynamics
