import CoelestisStatements.Microstructure.KohnOttoTorusLengthDerivative

/-!
# MK-15 · Kohn–Otto interpolation and coarsening bound for a general mean `m ∈ (-1, 1)`

Setting as in `KohnOttoTorusCoarsening`: the unit torus `𝕋ᵈ` with Haar probability measure, a
continuous field `u` with continuous gradient field `γ`, energy
`E = ∫ (ε²/2 |γ|² + (1-u²)²/2)` (`chTorusEnergy`) and length `L = ‖u‖_{Ḣ⁻¹}`
(`torusHMinusOneNorm`). Here the mean `m = ∫ u` is any number with `|m| < 1`; write
`δ = 1 - |m| ∈ (0, 1]`.

Results.
* `torusHMinusOneNorm_sub_const`: `‖u - c‖_{Ḣ⁻¹} = ‖u‖_{Ḣ⁻¹}` (constants have no nonzero Fourier
  modes; derived from the Fourier coefficients of a partial derivative).
* `chTorus_energy_length_interpolation_mean`: if `∫ u = m`, `|m| < 1` and `E ≤ δ³/208`, then
  `ε² δ⁴ ≤ 139392 d³ (E L)²`, i.e. `E L ≥ c(d) δ² ε` (Kohn–Otto's `E·L ≳ 1` for a general mean;
  the constant depends on `m` through `δ`).
* `chTorus_coarsening_mean`: with the dissipation inequality `(dL/dt)² ≤ -dE/dt` (hypothesis, as in
  `chTorus_coarsening`), `(∫₀ᵀ E²)³ ≥ 3 κ⁴ T / 128` with `κ = ε δ² / (374 d²)` once
  `128 L(0)³ ≤ 3 κ T`.
* `chTorus_coarsening_cahnHilliard_mean`: the same bound for smooth Cahn–Hilliard solutions with
  initial mean `m`; the dissipation identity, conservation of the mean, the `Ḣ⁻¹` velocity and the
  differentiability of `L(t)` are all derived (`KohnOttoTorusDissipation`,
  `KohnOttoTorusLengthDerivative`).

Proof sketch. As for the mean-zero case, with `w = u/(1+u²)` and its box average `w_ℓ`. The
pointwise mass inequality becomes `(z - m) z/(1+z²) ≥ δ/4 - 12 δ⁻² (1-z²)²` (two cases: near the
wells `z² ≈ 1` the product is at least `9δ/16`; away from them the penalty dominates). The pairing
`∫ (u - m) w_ℓ` is bounded by Parseval exactly as before, applied to the mean-zero field `u - m`,
and `‖u - m‖_{Ḣ⁻¹} = ‖u‖_{Ḣ⁻¹}`. The smallness `E ≤ δ³/208` absorbs the penalty, and optimising
`ℓ, λ` gives the interpolation. The coarsening step is the rescaling and the scalar ODE lemma
of MK-25, with the new constant `κ`. The translation, mollifier and Parseval steps are the public
helpers of `KohnOttoTorusCoarsening` (`mollifier_L1`, `mollifier_pairing`, …).

Constant states `u ≡ m` have `L = 0` and `E = (1-m²)²/2 > δ³/208`, so some smallness depending on
`m` is necessary.

Time domain: the solution hypotheses here quantify over all `t : ℝ`, so these results cover
eternal solutions only (the Cahn–Hilliard equation is not backward-solvable). The headline
finite-time versions, with every hypothesis required on `[0, T]` only and one-sided time
derivatives at the endpoints, are in `KohnOttoTorusFiniteTime`.

Not covered: existence and regularity of Cahn–Hilliard solutions; general potentials and
mobilities; Kohn–Otto's constants (ours are explicit but not optimised).

Catalogue id: MK-15. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set
open scoped ComplexConjugate

noncomputable section

namespace Coelestis.Microstructure

local instance haarSpace_kohnOttoTorusGeneralMean :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance haarIsAddHaar_kohnOttoTorusGeneralMean :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance haarIsProb_kohnOttoTorusGeneralMean :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type} [Fintype d]

/-! ### Constants are invisible to the `Ḣ⁻¹` norm -/

/-- Subtracting a constant does not change the `Ḣ⁻¹` norm. -/
theorem torusHMinusOneNorm_sub_const (u : UnitAddTorus d → ℝ) (hu : Continuous u) (c : ℝ) :
    torusHMinusOneNorm (fun y => u y - c) = torusHMinusOneNorm u := by
  sorry

/-! ### Interpolation and coarsening for a general mean -/

/-- **Kohn–Otto energy–length interpolation for a general mean** `m ∈ (-1, 1)` on the `d`-torus:
`ε² (1-|m|)⁴ ≤ 139392 d³ (E L)²` when `E ≤ (1-|m|)³/208`. -/
theorem chTorus_energy_length_interpolation_mean [Nonempty d] {ε m : ℝ} (hε : 0 < ε)
    (hm : |m| < 1) (u : UnitAddTorus d → ℝ) (γ : UnitAddTorus d → d → ℝ)
    (hu : Continuous u) (hγ : Continuous γ)
    (hGrad : ∀ x v : d → ℝ, HasDerivAt (fun s : ℝ => u (torusProj (x + s • v)))
      (∑ j, γ (torusProj x) j * v j) 0)
    (hMean : ∫ y, u y = m)
    (hSmall : chTorusEnergy ε u γ ≤ (1 - |m|) ^ 3 / 208) :
    ε ^ 2 * (1 - |m|) ^ 4 ≤ 139392 * (Fintype.card d : ℝ) ^ 3 *
      (chTorusEnergy ε u γ * torusHMinusOneNorm u) ^ 2 := by
  sorry

/-- **Kohn–Otto coarsening bound for a general mean** `m ∈ (-1, 1)` on the `d`-torus, given the
dissipation inequality, with `κ = ε (1-|m|)² / (374 d²)`. The derivatives are two-sided at the
endpoints and `E` is continuous on `ℝ`; `chTorus_coarsening_mean_Icc` takes derivatives within
`[0, T]` instead. -/
theorem chTorus_coarsening_mean [Nonempty d] {ε m T : ℝ} (hε : 0 < ε) (hm : |m| < 1) (hT : 0 ≤ T)
    (u : ℝ → UnitAddTorus d → ℝ) (γ : ℝ → UnitAddTorus d → d → ℝ) (e l : ℝ → ℝ)
    (hu : ∀ t ∈ Icc 0 T, Continuous (u t)) (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t))
    (hGrad : ∀ t ∈ Icc 0 T, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hMean : ∀ t ∈ Icc 0 T, ∫ y, u t y = m)
    (hEc : Continuous fun t => chTorusEnergy ε (u t) (γ t))
    (hEd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => chTorusEnergy ε (u t) (γ t)) (e t) t)
    (hLd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => torusHMinusOneNorm (u t)) (l t) t)
    (hDiss : ∀ t ∈ Icc 0 T, l t ^ 2 ≤ -e t)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ (1 - |m|) ^ 3 / 208)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  sorry

/-- **Kohn–Otto coarsening bound for smooth Cahn–Hilliard solutions of mean** `m ∈ (-1, 1)` on
the `d`-torus: the dissipation identity, mass conservation, the `Ḣ⁻¹` velocity and the
differentiability of the `Ḣ⁻¹` length are derived; existence and regularity of the solution are
hypotheses. All-time version: the solution hypotheses quantify over every `t : ℝ` (eternal
solutions); the headline finite-time version is `chTorus_coarsening_cahnHilliard_mean_Icc`. -/
theorem chTorus_coarsening_cahnHilliard_mean [DecidableEq d] [Nonempty d] {ε m T : ℝ}
    (hε : 0 < ε) (hm : |m| < 1) (hT : 0 ≤ T)
    (u w μ : ℝ → UnitAddTorus d → ℝ) (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : Continuous fun p : ℝ × UnitAddTorus d => u p.1 p.2)
    (hw : Continuous fun p : ℝ × UnitAddTorus d => w p.1 p.2)
    (hH : Continuous fun p : ℝ × UnitAddTorus d => H p.1 p.2)
    (hγ : ∀ t, Continuous (γ t)) (hμ : ∀ t, Continuous (μ t)) (hζ : ∀ t, Continuous (ζ t))
    (hM : ∀ t, Continuous (M t))
    (hTime : ∀ t y, HasDerivAt (fun s => u s y) (w t y) t)
    (hGrad : ∀ t, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hHess : ∀ t j, TorusPartial (fun y => γ t y j) (fun y => H t y j) j)
    (hGradMu : ∀ t j, TorusPartial (μ t) (fun y => ζ t y j) j)
    (hDivMu : ∀ t j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hChem : ∀ t y, μ t y = -ε ^ 2 * ∑ j, H t y j + (2 * u t y ^ 3 - 2 * u t y))
    (hCH : ∀ t y, w t y = ∑ j, M t y j)
    (hMean : ∫ y, u 0 y = m)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ (1 - |m|) ^ 3 / 208)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  sorry

end Coelestis.Microstructure
