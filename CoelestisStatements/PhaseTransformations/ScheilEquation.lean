import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# PT-14 · Scheil equation for nonequilibrium solidification (statement)

**Theory.** (Scheil 1942; the Gulliver–Scheil model.) A binary alloy of nominal composition `C₀`
solidifies with a constant equilibrium partition coefficient `k > 0`. The liquid is completely
mixed (uniform composition `C_l`), there is no diffusion in the solid, and the interface is in
local equilibrium, so the solid forming at solid fraction `f = f_s` has composition
`C_s = k C_l(f)`. Solute rejected into the liquid when `df` of solid forms raises the composition
of the remaining liquid `1 − f`: `(C_l − C_s) df = (1 − f) dC_l`. With `C_l(0) = C₀` the unique
solution is `C_l(f) = C₀ (1 − f)^(k − 1)`, hence the **Scheil equation**
`C_s(f) = k C₀ (1 − f)^(k − 1)`.

**Setting.** Real numbers; `f ∈ [0, 1)`; real powers `Real.rpow` of `1 − f > 0`. The differential
solute balance is the **model hypothesis**: a liquid-composition curve `C_l : ℝ → ℝ` is a solution
when it is continuous on `[0, 1)`, differentiable on `(0, 1)` with
`C_l(f) − k C_l(f) = (1 − f) C_l'(f)` there, and `C_l(0) = C₀` (`IsScheilSolution`). The local
equilibrium `C_s = k C_l` is the definition of the solid composition used in the conclusion.
No sign condition on `k` or `C₀` is needed for existence, uniqueness and conservation
(physically `0 < k`); `k < 1` and `C₀ > 0` are explicit hypotheses of the divergence result.

**Results.**
* existence: `C₀ (1 − f)^(k − 1)` satisfies the balance on `f < 1` (`scheilLiquid_isScheilSolution`);
* uniqueness: every solution equals it on `[0, 1)` (`eq_scheilLiquid_of_isScheilSolution`),
  proved by the mean value theorem applied to `C_l(f) (1 − f)^(1 − k)`, whose derivative vanishes;
* Scheil equation: `k C_l(f) = k C₀ (1 − f)^(k − 1)` (`solid_eq_scheil_of_isScheilSolution`);
* solute conservation: `∫₀^f k C_l + (1 − f) C_l(f) = C₀` for `f ∈ [0, 1)`
  (`integral_solid_add_liquid_eq`), which pins the model to the nominal composition;
* for `k < 1` and `C₀ > 0`, `C_l(f) → ∞` as `f → 1⁻` in the idealised model
  (`tendsto_scheilLiquid_atTop`).

**Not covered here.** Back-diffusion in the solid (Brody–Flemings, Clyne–Kurz), finite liquid
diffusion and boundary layers (Burton–Prim–Slichter), interface undercooling and kinetics,
composition-dependent `k`, multicomponent alloys, and the eutectic reaction itself.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/PhaseTransformations/ScheilEquation.lean` under the same names.

Catalogue id: PT-14.
-/

namespace Coelestis.PhaseTransformations

open Real Set Filter Topology intervalIntegral

/-- Scheil liquid composition `C₀ (1 − f)^(k − 1)` at solid fraction `f`. -/
noncomputable def scheilLiquid (C₀ k f : ℝ) : ℝ := C₀ * (1 - f) ^ (k - 1)

/-- Scheil solid composition `k C₀ (1 − f)^(k − 1)` at solid fraction `f`. -/
noncomputable def scheilSolid (C₀ k f : ℝ) : ℝ := k * C₀ * (1 - f) ^ (k - 1)

/-- Model hypothesis of Scheil solidification: the liquid composition `C_l` starts at `C₀`, is
continuous on `[0, 1)`, differentiable on `(0, 1)`, and obeys the solute balance
`(C_l − k C_l) df = (1 − f) dC_l` (complete liquid mixing, no solid diffusion, local
equilibrium `C_s = k C_l`). -/
structure IsScheilSolution (k C₀ : ℝ) (Cl : ℝ → ℝ) : Prop where
  initial : Cl 0 = C₀
  continuousOn : ContinuousOn Cl (Ico 0 1)
  differentiableAt : ∀ f ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ Cl f
  balance : ∀ f ∈ Ioo (0 : ℝ) 1, Cl f - k * Cl f = (1 - f) * deriv Cl f

/-- Derivative of the Scheil liquid composition: `C_l' = (1 − k) C_l / (1 − f)` for `f < 1`. -/
theorem hasDerivAt_scheilLiquid (C₀ k : ℝ) {f : ℝ} (hf : f < 1) :
    HasDerivAt (scheilLiquid C₀ k) ((1 - k) * scheilLiquid C₀ k f / (1 - f)) f := by
  sorry

/-- Existence: `C₀ (1 − f)^(k − 1)` is a solution of the Scheil model. -/
theorem scheilLiquid_isScheilSolution (C₀ k : ℝ) :
    IsScheilSolution k C₀ (scheilLiquid C₀ k) := by
  sorry

/-- Uniqueness: every solution of the Scheil model equals `C₀ (1 − f)^(k − 1)` on `[0, 1)`. -/
theorem eq_scheilLiquid_of_isScheilSolution {k C₀ : ℝ} {Cl : ℝ → ℝ}
    (hSol : IsScheilSolution k C₀ Cl) {f : ℝ} (hf : f ∈ Ico (0 : ℝ) 1) :
    Cl f = scheilLiquid C₀ k f := by
  sorry

/-- **Scheil equation.** For any solution of the Scheil model, the solid forming at solid
fraction `f ∈ [0, 1)` has composition `C_s = k C_l(f) = k C₀ (1 − f)^(k − 1)`. -/
theorem solid_eq_scheil_of_isScheilSolution {k C₀ : ℝ} {Cl : ℝ → ℝ}
    (hSol : IsScheilSolution k C₀ Cl) {f : ℝ} (hf : f ∈ Ico (0 : ℝ) 1) :
    k * Cl f = scheilSolid C₀ k f := by
  sorry

/-- Solute conservation: for a solution of the Scheil model, the solute in the solid formed up
to `f` plus the solute in the remaining liquid equals the nominal composition,
`∫₀^f k C_l + (1 − f) C_l(f) = C₀` for `f ∈ [0, 1)`. -/
theorem integral_solid_add_liquid_eq {k C₀ : ℝ} {Cl : ℝ → ℝ}
    (hSol : IsScheilSolution k C₀ Cl) {f : ℝ} (hf : f ∈ Ico (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..f, k * Cl x) + (1 - f) * Cl f = C₀ := by
  sorry

/-- For `k < 1` and `C₀ > 0` the Scheil liquid composition diverges as `f → 1⁻`:
the last liquid becomes arbitrarily enriched in the idealised model. -/
theorem tendsto_scheilLiquid_atTop {C₀ k : ℝ} (hC₀ : 0 < C₀) (hk : k < 1) :
    Tendsto (scheilLiquid C₀ k) (𝓝[<] 1) atTop := by
  sorry

end Coelestis.PhaseTransformations
