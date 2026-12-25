import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic
import Coelestis.Thermodynamics.MaxwellRelations
import Mathlib.Analysis.Calculus.Deriv.Mul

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

The last section derives the enthalpy differential, and hence the coefficient,
from a Gibbs potential that is `C²` at the state.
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

/-!
## The coefficient derived from a Gibbs potential

Here the enthalpy differential, a hypothesis of `jouleThomson_coefficient`, is derived. For a
Gibbs potential `G(T, P)` that is `C²` at the state, entropy, volume, enthalpy and heat capacity
are defined from `G`: `S = −∂G/∂T`, `V = ∂G/∂P`, `H = G + T S` and `C_P = T (∂S/∂T)_P`. The chain
and product rules give `∂H/∂T = T ∂S/∂T` and `∂H/∂P = V + T ∂S/∂P`, and the Gibbs Maxwell
relation `(∂S/∂P)_T = −(∂V/∂T)_P` (`maxwell_gibbs`, TH-06) turns the second into
`V − T (∂V/∂T)_P`. On a differentiable branch `T(P)` that is isenthalpic to first order, with
`C_P ≠ 0`, solving the linear equation gives `μ = (T (∂V/∂T)_P − V) / C_P`
(`jouleThomson_coefficient_of_gibbs`). Not covered: global existence of the isenthalpic branch
and phase boundaries. Added by Claude Opus 5.5 medium (built and verified as
`Thermodynamics.TH21JouleThomsonFromGibbs`, merged into this module on 2026-12-25).
-/

set_option autoImplicit false

namespace Coelestis.Thermodynamics

open Filter
open scoped Topology

/-- Entropy `S = −(∂G/∂T)_P` of a Gibbs potential in `(T, P)` coordinates. -/
noncomputable def gibbsEntropy (G : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ := -maxwellPartial₁ G y

/-- Volume `V = (∂G/∂P)_T` of a Gibbs potential in `(T, P)` coordinates. -/
noncomputable def gibbsVolume (G : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ := maxwellPartial₂ G y

/-- Enthalpy `H = G + T S` of a Gibbs potential in `(T, P)` coordinates. -/
noncomputable def gibbsEnthalpy (G : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ := G y + y.1 * gibbsEntropy G y

/-- Isobaric heat capacity `C_P = T (∂S/∂T)_P` of a Gibbs potential. -/
noncomputable def gibbsHeatCapacity (G : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  y.1 * maxwellPartial₁ (gibbsEntropy G) y

/-- **Joule–Thomson coefficient from a `C²` Gibbs potential.** On an isenthalpic branch
`T(P)` with slope `μ`, `μ = (T (∂V/∂T)_P − V) / C_P`. -/
theorem jouleThomson_coefficient_of_gibbs {G : ℝ × ℝ → ℝ} {temperature : ℝ → ℝ} {p μ : ℝ}
    (hGibbs : ContDiffAt ℝ 2 G (temperature p, p))
    (hTemperature : HasDerivAt temperature μ p)
    (hIsenthalpic : HasDerivAt (fun q => gibbsEnthalpy G (temperature q, q)) 0 p)
    (hCapacity : gibbsHeatCapacity G (temperature p, p) ≠ 0) :
    μ = (temperature p * maxwellPartial₁ (gibbsVolume G) (temperature p, p) -
        gibbsVolume G (temperature p, p)) / gibbsHeatCapacity G (temperature p, p) := by
  have hPair : ∀ L : ℝ × ℝ →L[ℝ] ℝ, L (μ, 1) = μ * L (1, 0) + L (0, 1) := by
    intro L
    have hSplit : ((μ, 1) : ℝ × ℝ) = μ • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hSplit, map_add, map_smul, smul_eq_mul]
  have hPath : HasDerivAt (fun q => (temperature q, q)) (μ, 1) p :=
    hTemperature.prodMk (hasDerivAt_id p)
  have hFDeriv : DifferentiableAt ℝ (fderiv ℝ G) (temperature p, p) :=
    (hGibbs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hEntropyDiff : DifferentiableAt ℝ (gibbsEntropy G) (temperature p, p) := by
    show DifferentiableAt ℝ (fun y => -(fderiv ℝ G y ((1 : ℝ), (0 : ℝ)))) (temperature p, p)
    exact (hFDeriv.clm_apply (differentiableAt_const _)).neg
  have hGPath : HasDerivAt (fun q => G (temperature q, q))
      (fderiv ℝ G (temperature p, p) (μ, 1)) p :=
    (hGibbs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      (f := fun q => (temperature q, q)) p hPath
  have hSPath : HasDerivAt (fun q => gibbsEntropy G (temperature q, q))
      (fderiv ℝ (gibbsEntropy G) (temperature p, p) (μ, 1)) p :=
    hEntropyDiff.hasFDerivAt.comp_hasDerivAt (f := fun q => (temperature q, q)) p hPath
  have hHPath : HasDerivAt (fun q => gibbsEnthalpy G (temperature q, q))
      (fderiv ℝ G (temperature p, p) (μ, 1) +
        (μ * gibbsEntropy G (temperature p, p) +
          temperature p * fderiv ℝ (gibbsEntropy G) (temperature p, p) (μ, 1))) p :=
    hGPath.add (hTemperature.fun_mul hSPath)
  have hZero := (hIsenthalpic.unique hHPath).symm
  have hMaxwell : fderiv ℝ (gibbsEntropy G) (temperature p, p) ((0 : ℝ), (1 : ℝ)) =
      -maxwellPartial₁ (gibbsVolume G) (temperature p, p) :=
    maxwell_gibbs (S := gibbsEntropy G) (V := gibbsVolume G) hGibbs
      (Filter.Eventually.of_forall fun y => by simp [gibbsEntropy])
      (Filter.Eventually.of_forall fun _ => rfl)
  have hS10 : gibbsEntropy G (temperature p, p) =
      -(fderiv ℝ G (temperature p, p) ((1 : ℝ), (0 : ℝ))) := rfl
  have hV01 : gibbsVolume G (temperature p, p) =
      fderiv ℝ G (temperature p, p) ((0 : ℝ), (1 : ℝ)) := rfl
  have hCp : gibbsHeatCapacity G (temperature p, p) =
      temperature p * fderiv ℝ (gibbsEntropy G) (temperature p, p) ((1 : ℝ), (0 : ℝ)) := rfl
  have hA := hPair (fderiv ℝ G (temperature p, p))
  have hB := hPair (fderiv ℝ (gibbsEntropy G) (temperature p, p))
  apply (eq_div_iff hCapacity).2
  linear_combination hZero - hA - μ * hS10 + hV01 - temperature p * hB + μ * hCp -
    temperature p * hMaxwell

end Coelestis.Thermodynamics
