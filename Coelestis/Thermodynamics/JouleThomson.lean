import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-!
# TH-21 · Joule–Thomson coefficient and van der Waals inversion

The local thermodynamic input in `(T,P)` coordinates is the enthalpy differential
`dH = Cₚ dT + (V − T (∂V/∂T)ₚ) dP`, from the first law and the Gibbs Maxwell
relation. The chain rule gives the coefficient on a differentiable isenthalpic
branch parametrized by pressure.

For the molar van der Waals equation, differentiate the equation of state along a
differentiable isobaric branch. At nonzero heat capacity and nonzero pressure slope
with respect to volume, the zero of the coefficient gives the exact parametric
inversion locus. The result is local and does not select a stable equilibrium phase.
-/

namespace Coelestis.Thermodynamics

/-- The temperature slope of a local isenthalpic branch, parametrized by pressure. -/
theorem jouleThomson_coefficient {H : ℝ × ℝ → ℝ} {temperature : ℝ → ℝ}
    {p μ cp v vT : ℝ}
    (hTemperature : HasDerivAt temperature μ p)
    (hEnthalpy : HasFDerivAt H
      (cp • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (v - temperature p * vT) • ContinuousLinearMap.snd ℝ ℝ ℝ) (temperature p, p))
    (hIsenthalpic : HasDerivAt (fun q => H (temperature q, q)) 0 p)
    (hCapacity : cp ≠ 0) :
    μ = (temperature p * vT - v) / cp := by
  have hPath : HasDerivAt (fun q => (temperature q, q)) (μ, 1) p :=
    hTemperature.prodMk (hasDerivAt_id p)
  have hZero : cp * μ + (v - temperature p * vT) = 0 := by
    simpa using (hEnthalpy.comp_hasDerivAt (f := fun q => (temperature q, q)) p
      hPath).unique hIsenthalpic
  apply (eq_div_iff hCapacity).2
  linarith

/-- Pressure for one mole in the van der Waals model. -/
noncomputable def vdwMolarPressure (a b R T v : ℝ) : ℝ := R * T / (v - b) - a / v ^ 2

/-- At a regular isobaric branch, the van der Waals inversion locus has the exact
parametrization by molar volume shown here. The nonzero slope is the negative
of the pressure derivative with respect to volume at fixed temperature. -/
theorem vdw_jouleThomson_inversion {a b R T cp vT : ℝ} {volume : ℝ → ℝ}
    (hb : 0 < b) (hR : 0 < R) (hv : b < volume T)
    (hCapacity : cp ≠ 0)
    (hRegular : R * T / (volume T - b) ^ 2 - 2 * a / volume T ^ 3 ≠ 0)
    (hVolume : HasDerivAt volume vT T)
    (hIsobaric : HasDerivAt (fun t => vdwMolarPressure a b R t (volume t)) 0 T) :
    (T * vT - volume T) / cp = 0 ↔
      T = 2 * a / (R * b) * (1 - b / volume T) ^ 2 ∧
      vdwMolarPressure a b R T (volume T) =
        a * (2 * volume T - 3 * b) / (b * volume T ^ 2) := by
  have hSub : volume T - b ≠ 0 := ne_of_gt (sub_pos.mpr hv)
  have hVol : volume T ≠ 0 := ne_of_gt (hb.trans hv)
  have hNumerator : HasDerivAt (fun t : ℝ => R * t) R T := by
    simpa using (hasDerivAt_id T).const_mul R
  have hFirst := hNumerator.div (hVolume.sub_const b) hSub
  have hSecond : HasDerivAt (fun t => a / volume t ^ 2)
      (-(2 * a * vT) / volume T ^ 3) T := by
    convert (hasDerivAt_const T a).div (hVolume.pow 2) (pow_ne_zero 2 hVol) using 1
    simp only [Pi.pow_apply, zero_mul, zero_sub, Nat.cast_ofNat]
    norm_num
    field_simp
  have hDerivative := (hFirst.sub hSecond).unique hIsobaric
  have hBalance :
      (R * T / (volume T - b) ^ 2 - 2 * a / volume T ^ 3) * vT =
        R / (volume T - b) := by
    field_simp at hDerivative ⊢
    nlinarith
  let slope := R * T / (volume T - b) ^ 2 - 2 * a / volume T ^ 3
  have hFactor :
      slope * (T * vT - volume T) = 2 * a / volume T ^ 2 -
        R * b * T / (volume T - b) ^ 2 := by
    calc
      slope * (T * vT - volume T) = T * (slope * vT) - slope * volume T := by ring
      _ = _ := by rw [hBalance]; dsimp [slope]; field_simp; ring
  have hTemperature :
      2 * a / volume T ^ 2 - R * b * T / (volume T - b) ^ 2 = 0 ↔
        T = 2 * a / (R * b) * (1 - b / volume T) ^ 2 := by
    have hb' := ne_of_gt hb
    have hR' := ne_of_gt hR
    constructor <;> intro h <;> field_simp at h ⊢ <;> nlinarith
  have hPressure (ht : T = 2 * a / (R * b) * (1 - b / volume T) ^ 2) :
      vdwMolarPressure a b R T (volume T) = a * (2 * volume T - 3 * b) / (b * volume T ^ 2) := by
    have hb' := ne_of_gt hb
    have hR' := ne_of_gt hR
    unfold vdwMolarPressure
    nth_rw 1 [ht]
    field_simp
    ring
  rw [div_eq_zero_iff, or_iff_left hCapacity, ← hTemperature, ← hFactor,
    mul_eq_zero, or_iff_right hRegular]
  exact ⟨fun h => ⟨h, hPressure (hTemperature.mp (by rw [← hFactor, h, mul_zero]))⟩,
    And.left⟩

end Coelestis.Thermodynamics
