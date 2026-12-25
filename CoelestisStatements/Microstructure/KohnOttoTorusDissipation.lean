import CoelestisStatements.Microstructure.KohnOttoTorusGradientFlow

/-!
# MK-15 · Energy dissipation of smooth Cahn–Hilliard solutions on the `d`-torus

Setting as in `KohnOttoTorusCoarsening`: the unit torus `𝕋ᵈ` with Haar probability measure,
energy `E = ∫ (ε²/2 |∇u|² + (1-u²)²/2)` (`chTorusEnergy`) and the negative Sobolev norm
`‖·‖_{Ḣ⁻¹}` (`torusHMinusOneNorm`). A coordinate partial derivative `∂ⱼ f = g` on the torus is
the derivative at `0` of `s ↦ f (y + s eⱼ)` at every point `y` (`TorusPartial`).

A smooth Cahn–Hilliard solution (constant mobility, double well `W(u) = (1-u²)²/2`) is given by
fields `u, w = ∂ₜu`, `γⱼ = ∂ⱼu`, `Hⱼ = ∂ⱼγⱼ`, the chemical potential `μ = -ε² Σⱼ Hⱼ + W'(u)`
with `W'(u) = 2u³ - 2u`, `ζⱼ = ∂ⱼμ`, `Mⱼ = ∂ⱼζⱼ`, and the equation `∂ₜu = Σⱼ Mⱼ = Δμ`.
Regularity assumptions (explicit hypotheses): `u`, `w`, `H` jointly continuous in `(t, y)`;
`γ(t)`, `μ(t)`, `ζ(t)`, `M(t)` continuous in `y`; the pointwise time derivative `∂ₜu = w`.

Results.
* `mFourierCoeff_torusPartial`: `(∂ⱼ f)^_k = 2πi kⱼ f̂_k` (difference quotients, translation
  invariance of Haar measure and dominated convergence).
* `integral_torusPartial_eq_zero`, `torus_integration_by_parts`: `∫ ∂ⱼ f = 0` (the `k = 0`
  coefficient) and `∫ (∂ⱼ f) g = -∫ f ∂ⱼ g`.
* `torusHMinusOneNorm_sq_laplacian`: `‖Σⱼ ∂ⱼ∂ⱼ μ‖²_{Ḣ⁻¹} = ∫ |∇μ|²` (Fourier coefficients and
  Parseval).
* `chTorusEnergy_hasDerivAt_cahnHilliard`: the dissipation identity
  `dE/dt = -‖∂ₜu‖²_{Ḣ⁻¹}`, derived: energy differences by integration by parts, differentiation
  under the integral (dominated convergence), `dE/dt = ∫ μ ∂ₜu = -∫ |∇μ|²`.
* `torusHMinusOneNorm_slope_tendsto`: the pointwise time derivative is also the velocity in the
  `Ḣ⁻¹` sense (`‖·‖_{Ḣ⁻¹} ≤ ‖·‖_{L²}`, dominated convergence).
* `chTorus_mean_conserved`: the mean of `u` is conserved.
* `chTorus_coarsening_cahnHilliard`: Kohn–Otto's coarsening bound for smooth Cahn–Hilliard
  solutions with zero initial mean; the only dynamical hypothesis left is differentiability of
  `L(t) = ‖u(t)‖_{Ḣ⁻¹}` on `[0, T]`.

Time domain: the solution hypotheses here quantify over all `t : ℝ`, so these results cover
eternal solutions only (the Cahn–Hilliard equation is not backward-solvable). The headline
finite-time versions, with every hypothesis required on `[0, T]` only and one-sided time
derivatives at the endpoints, are in `KohnOttoTorusFiniteTime`.

Not covered: existence and regularity of Cahn–Hilliard solutions (assumed as hypotheses);
nonzero mean; other potentials and mobilities.

Catalogue id: MK-15. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set Filter Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace Coelestis.Microstructure

local instance haarSpace_kohnOttoTorusDissipation :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance haarIsAddHaar_kohnOttoTorusDissipation :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance haarIsProb_kohnOttoTorusDissipation :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type} [Fintype d]

variable [DecidableEq d]

/-- `g` is the partial derivative of `f` along the coordinate direction `j` of the torus. -/
def TorusPartial (f g : UnitAddTorus d → ℝ) (j : d) : Prop :=
  ∀ y, HasDerivAt (fun s : ℝ => f (y + torusProj (Pi.single j s))) (g y) 0

/-- **Fourier coefficients of a partial derivative**: `(∂ⱼ f)^_k = 2πi kⱼ f̂_k`. -/
theorem mFourierCoeff_torusPartial (f g : UnitAddTorus d → ℝ) (j : d) (hf : Continuous f)
    (hg : Continuous g) (hfg : TorusPartial f g j) (k : d → ℤ) :
    mFourierCoeff (fun y => (g y : ℂ)) k =
      2 * Real.pi * Complex.I * (k j : ℂ) * mFourierCoeff (fun y => (f y : ℂ)) k := by
  sorry

/-- The integral of a coordinate partial derivative over the torus vanishes. -/
theorem integral_torusPartial_eq_zero (f g : UnitAddTorus d → ℝ) (j : d) (hf : Continuous f)
    (hg : Continuous g) (hfg : TorusPartial f g j) : ∫ y, g y = 0 := by
  sorry

/-- **Integration by parts on the torus**: `∫ (∂ⱼ f) g = -∫ f (∂ⱼ g)`. -/
theorem torus_integration_by_parts (f f' g g' : UnitAddTorus d → ℝ) (j : d)
    (hf : Continuous f) (hf' : Continuous f') (hg : Continuous g) (hg' : Continuous g')
    (hff : TorusPartial f f' j) (hgg : TorusPartial g g' j) :
    ∫ y, f' y * g y = -∫ y, f y * g' y := by
  sorry

/-- `‖Δμ‖²_{Ḣ⁻¹} = ∫ |∇μ|²` on the torus, with `ζ = ∇μ` and `Mⱼ = ∂ⱼ ζⱼ`. -/
theorem torusHMinusOneNorm_sq_laplacian (μ : UnitAddTorus d → ℝ) (ζ M : UnitAddTorus d → d → ℝ)
    (hμ : Continuous μ) (hζ : Continuous ζ) (hM : Continuous M)
    (hGrad : ∀ j, TorusPartial μ (fun y => ζ y j) j)
    (hDiv : ∀ j, TorusPartial (fun y => ζ y j) (fun y => M y j) j) :
    torusHMinusOneNorm (fun y => ∑ j, M y j) ^ 2 = ∫ y, ∑ j, ζ y j ^ 2 := by
  sorry

omit [DecidableEq d] in
/-- `‖f‖_{Ḣ⁻¹} ≤ ‖f‖_{L²}` on the unit torus. -/
theorem torusHMinusOneNorm_le_sqrt_integral_sq (f : UnitAddTorus d → ℝ) (hf : Continuous f) :
    torusHMinusOneNorm f ≤ Real.sqrt (∫ y, f y ^ 2) := by
  sorry

omit [DecidableEq d] in
/-- The pointwise time derivative of a jointly `C¹` path is its velocity in the `Ḣ⁻¹` sense. -/
theorem torusHMinusOneNorm_slope_tendsto (u w : ℝ → UnitAddTorus d → ℝ) (t : ℝ)
    (hu : Continuous fun p : ℝ × UnitAddTorus d => u p.1 p.2)
    (hw : Continuous fun p : ℝ × UnitAddTorus d => w p.1 p.2)
    (hTime : ∀ s y, HasDerivAt (fun s => u s y) (w s y) s) :
    Tendsto (fun h => torusHMinusOneNorm (fun y => (u (t + h) y - u t y) / h - w t y))
      (𝓝[≠] 0) (𝓝 0) := by
  sorry

/-- **Energy dissipation identity** for smooth Cahn–Hilliard solutions on the torus:
`dE/dt = -‖∂ₜu‖²_{Ḣ⁻¹}`. All-time version (hypotheses for every `t : ℝ`); the finite-time version
is `chTorusEnergy_hasDerivWithinAt_cahnHilliard_Icc`. -/
theorem chTorusEnergy_hasDerivAt_cahnHilliard (ε : ℝ) (u w μ : ℝ → UnitAddTorus d → ℝ)
    (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : Continuous fun p : ℝ × UnitAddTorus d => u p.1 p.2)
    (hw : Continuous fun p : ℝ × UnitAddTorus d => w p.1 p.2)
    (hH : Continuous fun p : ℝ × UnitAddTorus d => H p.1 p.2)
    (hγ : ∀ t, Continuous (γ t)) (hμ : ∀ t, Continuous (μ t)) (hζ : ∀ t, Continuous (ζ t))
    (hM : ∀ t, Continuous (M t))
    (hTime : ∀ t y, HasDerivAt (fun s => u s y) (w t y) t)
    (hGradU : ∀ t j, TorusPartial (u t) (fun y => γ t y j) j)
    (hHess : ∀ t j, TorusPartial (fun y => γ t y j) (fun y => H t y j) j)
    (hGradMu : ∀ t j, TorusPartial (μ t) (fun y => ζ t y j) j)
    (hDivMu : ∀ t j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hChem : ∀ t y, μ t y = -ε ^ 2 * ∑ j, H t y j + (2 * u t y ^ 3 - 2 * u t y))
    (hCH : ∀ t y, w t y = ∑ j, M t y j) (t : ℝ) :
    HasDerivAt (fun s => chTorusEnergy ε (u s) (γ s)) (-torusHMinusOneNorm (w t) ^ 2) t := by
  sorry

/-- **Mass conservation** for smooth Cahn–Hilliard solutions on the torus. All-time version
(hypotheses for every `t : ℝ`); the finite-time version is `chTorus_mean_conserved_Icc`. -/
theorem chTorus_mean_conserved (u w : ℝ → UnitAddTorus d → ℝ) (ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : Continuous fun p : ℝ × UnitAddTorus d => u p.1 p.2)
    (hw : Continuous fun p : ℝ × UnitAddTorus d => w p.1 p.2)
    (hζ : ∀ t, Continuous (ζ t)) (hM : ∀ t, Continuous (M t))
    (hTime : ∀ t y, HasDerivAt (fun s => u s y) (w t y) t)
    (hDivMu : ∀ t j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hCH : ∀ t y, w t y = ∑ j, M t y j) (t : ℝ) :
    ∫ y, u t y = ∫ y, u 0 y := by
  sorry

/-- **Kohn–Otto coarsening bound for smooth Cahn–Hilliard solutions** on the `d`-torus: the
dissipation identity, the `Ḣ⁻¹` velocity and conservation of the zero mean are derived from the
equation; differentiability of the `Ḣ⁻¹` length on `[0, T]` is the remaining hypothesis.
All-time version: the solution hypotheses quantify over every `t : ℝ` (eternal solutions); the
headline finite-time version is `chTorus_coarsening_cahnHilliard_Icc`. -/
theorem chTorus_coarsening_cahnHilliard [Nonempty d] {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (u w μ : ℝ → UnitAddTorus d → ℝ) (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ) (l : ℝ → ℝ)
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
    (hMean : ∫ y, u 0 y = 0)
    (hLd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => torusHMinusOneNorm (u t)) (l t) t)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ 1 / 48)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  sorry

end Coelestis.Microstructure
