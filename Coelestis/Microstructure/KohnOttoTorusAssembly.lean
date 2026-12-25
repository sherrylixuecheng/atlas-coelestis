import Coelestis.Microstructure.KohnOttoTorusFiniteTime

/-!
# Kohn–Otto coarsening bound on the `d`-torus: assembly (MK-15)

Theory. Kohn and Otto (2002), Theorem 1: for the Cahn–Hilliard equation with constant mobility,
`∂ₜu = Δμ`, `μ = -ε²Δu + W'(u)`, the energy `E` and the `Ḣ⁻¹` length `L` obey the interpolation
`E L ≳ 1` and the dissipation inequality `(dL/dt)² ≤ -dE/dt`, and therefore the time-averaged
coarsening bound `(1/T) ∫₀ᵀ E² ≳ T^(-2/3)`.

This module re-exposes, under one module, the results proved in
`Coelestis.Microstructure.KohnOttoTorusCoarsening` (interpolation, coarsening from the dissipation
inequality), `…KohnOttoTorusGradientFlow` (the `Ḣ⁻¹` seminorm, dissipation from the gradient-flow
identity), `…KohnOttoTorusDissipation` (Fourier calculus on the torus, energy dissipation and mass
conservation for smooth solutions), `…KohnOttoTorusLengthDerivative` (differentiability of the
`Ḣ⁻¹` length), `…KohnOttoTorusGeneralMean` (general mean `m ∈ (-1, 1)`) and
`…KohnOttoTorusFiniteTime` (all solution hypotheses on `[0, T]` only). Each theorem below is a
wrapper with the hypotheses of the original intact; a proposition with several components is
stated as their conjunction.

Setting: the unit torus `𝕋ᵈ = (ℝ/ℤ)ᵈ` in any dimension with Haar probability measure, the double
well `(1 - u²)²/2`, constant mobility. The solution, its time derivative, chemical potential and
the spatial derivatives used are explicit functions with explicit regularity hypotheses.
The headline results are `kohnOttoTorus_coarsening_cahnHilliard` and
`kohnOttoTorus_coarsening_cahnHilliard_mean`, which assume the solution only on `[0, T]`
(forward evolution). The `…_allTime` results and MK-15.10 quantify over every `t : ℝ` and so
cover eternal solutions only.

Not covered: existence and regularity of Cahn–Hilliard solutions (they are hypotheses); other
double-well potentials; degenerate mobility; Kohn–Otto's constants (explicit, non-optimised
constants are used instead). No nonconstant Cahn–Hilliard solution is exhibited in Lean.

Catalogue id: MK-15. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set Filter
open scoped Topology ComplexConjugate

noncomputable section

namespace Coelestis.Microstructure

/-- Normalised Haar (probability) measure on `ℝ/ℤ`, as in the component modules. -/
local instance haarSpace_kohnOttoTorusAssembly :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance haarIsAddHaar_kohnOttoTorusAssembly :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance haarIsProb_kohnOttoTorusAssembly :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type} [Fintype d]

/-- MK-15.1. Kohn–Otto energy–`Ḣ⁻¹` interpolation for small-energy mean-zero fields on the
`d`-torus. -/
theorem kohnOttoTorus_interpolation [Nonempty d] {ε : ℝ} (hε : 0 < ε) (u : UnitAddTorus d → ℝ)
    (γ : UnitAddTorus d → d → ℝ) (hu : Continuous u) (hγ : Continuous γ)
    (hGrad : ∀ x v : d → ℝ, HasDerivAt (fun s : ℝ => u (torusProj (x + s • v)))
      (∑ j, γ (torusProj x) j * v j) 0) (hMean : ∫ y, u y = 0)
    (hSmall : chTorusEnergy ε u γ ≤ 1 / 48) :
    ε ^ 2 ≤ 6936 * (Fintype.card d : ℝ) ^ 3 *
      (chTorusEnergy ε u γ * torusHMinusOneNorm u) ^ 2 :=
  chTorus_energy_length_interpolation (ε := ε) (hε := hε) (u := u) (γ := γ) (hu := hu) (hγ := hγ)
    (hGrad := hGrad) (hMean := hMean) (hSmall := hSmall)

/-- MK-15.2. Kohn–Otto time-averaged coarsening bound on the `d`-torus, given the dissipation
inequality (two-sided derivatives, zero mean). -/
theorem kohnOttoTorus_coarsening_of_dissipation [Nonempty d] {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (u : ℝ → UnitAddTorus d → ℝ) (γ : ℝ → UnitAddTorus d → d → ℝ) (e l : ℝ → ℝ)
    (hu : ∀ t ∈ Icc 0 T, Continuous (u t)) (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t))
    (hGrad : ∀ t ∈ Icc 0 T, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hMean : ∀ t ∈ Icc 0 T, ∫ y, u t y = 0)
    (hEc : Continuous fun t => chTorusEnergy ε (u t) (γ t))
    (hEd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => chTorusEnergy ε (u t) (γ t)) (e t) t)
    (hLd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => torusHMinusOneNorm (u t)) (l t) t)
    (hDiss : ∀ t ∈ Icc 0 T, l t ^ 2 ≤ -e t) (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ 1 / 48)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 :=
  chTorus_coarsening (ε := ε) (T := T) (hε := hε) (hT := hT) (u := u) (γ := γ) (e := e) (l := l)
    (hu := hu) (hγ := hγ) (hGrad := hGrad) (hMean := hMean) (hEc := hEc) (hEd := hEd) (hLd := hLd)
    (hDiss := hDiss) (hSmall := hSmall) (hLong := hLong)

/-- MK-15.3. The `Ḣ⁻¹` seminorm on the torus: homogeneity and the triangle inequality for continuous
fields. -/
theorem kohnOttoTorus_hMinusOne_seminorm :
    (∀ (f : UnitAddTorus d → ℝ) (_ : Continuous f) (c : ℝ),
      torusHMinusOneNorm (fun y => c * f y) = |c| * torusHMinusOneNorm f) ∧
    (∀ (f g : UnitAddTorus d → ℝ) (_ : Continuous f) (_ : Continuous g),
      torusHMinusOneNorm (fun y => f y + g y) ≤ torusHMinusOneNorm f + torusHMinusOneNorm g) :=
  ⟨torusHMinusOneNorm_smul,
    torusHMinusOneNorm_add_le⟩

/-- MK-15.4. The derivative of the `Ḣ⁻¹` length is bounded by the `Ḣ⁻¹` norm of the velocity. -/
theorem kohnOttoTorus_length_deriv_le (u v : ℝ → UnitAddTorus d → ℝ) (t l : ℝ)
    (hu : ∀ s, Continuous (u s)) (hv : Continuous (v t))
    (hVel : Tendsto (fun h => torusHMinusOneNorm (fun y => (u (t + h) y - u t y) / h - v t y))
      (𝓝[≠] 0) (𝓝 0)) (hL : HasDerivAt (fun s => torusHMinusOneNorm (u s)) l t) :
    |l| ≤ torusHMinusOneNorm (v t) :=
  torusHMinusOneNorm_deriv_le (u := u) (v := v) (t := t) (l := l) (hu := hu) (hv := hv)
    (hVel := hVel) (hL := hL)

/-- MK-15.5. Gradient-flow dissipation inequality `(L')² ≤ -E'` from `E' = -‖∂ₜu‖²_{Ḣ⁻¹}`. -/
theorem kohnOttoTorus_gradientFlow_dissipation (u v : ℝ → UnitAddTorus d → ℝ) (t l e : ℝ)
    (hu : ∀ s, Continuous (u s)) (hv : Continuous (v t))
    (hVel : Tendsto (fun h => torusHMinusOneNorm (fun y => (u (t + h) y - u t y) / h - v t y))
      (𝓝[≠] 0) (𝓝 0)) (hL : HasDerivAt (fun s => torusHMinusOneNorm (u s)) l t)
    (hEnergy : e = -torusHMinusOneNorm (v t) ^ 2) :
    l ^ 2 ≤ -e :=
  gradientFlow_dissipation (u := u) (v := v) (t := t) (l := l) (e := e) (hu := hu) (hv := hv)
    (hVel := hVel) (hL := hL) (hEnergy := hEnergy)

/-- MK-15.6. Kohn–Otto coarsening bound on the `d`-torus from the `Ḣ⁻¹` dissipation identity. -/
theorem kohnOttoTorus_coarsening_gradientFlow [Nonempty d] {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (u v : ℝ → UnitAddTorus d → ℝ) (γ : ℝ → UnitAddTorus d → d → ℝ) (e l : ℝ → ℝ)
    (hu : ∀ s, Continuous (u s)) (hv : ∀ t ∈ Icc 0 T, Continuous (v t))
    (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t))
    (hGrad : ∀ t ∈ Icc 0 T, ∀ x w : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • w))) (∑ j, γ t (torusProj x) j * w j) 0)
    (hMean : ∀ t ∈ Icc 0 T, ∫ y, u t y = 0)
    (hVel : ∀ t ∈ Icc 0 T,
      Tendsto (fun h => torusHMinusOneNorm (fun y => (u (t + h) y - u t y) / h - v t y))
      (𝓝[≠] 0) (𝓝 0)) (hEc : Continuous fun t => chTorusEnergy ε (u t) (γ t))
    (hEd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => chTorusEnergy ε (u t) (γ t)) (e t) t)
    (hLd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => torusHMinusOneNorm (u t)) (l t) t)
    (hEnergy : ∀ t ∈ Icc 0 T, e t = -torusHMinusOneNorm (v t) ^ 2)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ 1 / 48)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 :=
  chTorus_coarsening_gradientFlow (ε := ε) (T := T) (hε := hε) (hT := hT) (u := u) (v := v) (γ := γ)
    (e := e) (l := l) (hu := hu) (hv := hv) (hγ := hγ) (hGrad := hGrad) (hMean := hMean)
    (hVel := hVel) (hEc := hEc) (hEd := hEd) (hLd := hLd) (hEnergy := hEnergy) (hSmall := hSmall)
    (hLong := hLong)

/-- MK-15.7. Fourier coefficients of a coordinate partial derivative on the torus: `(∂ⱼ f)^_k = 2πi
kⱼ f̂_k`. -/
theorem kohnOttoTorus_fourierCoeff_partial [DecidableEq d] (f g : UnitAddTorus d → ℝ) (j : d)
    (hf : Continuous f) (hg : Continuous g) (hfg : TorusPartial f g j) (k : d → ℤ) :
    mFourierCoeff (fun y => (g y : ℂ)) k =
      2 * Real.pi * Complex.I * (k j : ℂ) * mFourierCoeff (fun y => (f y : ℂ)) k :=
  mFourierCoeff_torusPartial (f := f) (g := g) (j := j) (hf := hf) (hg := hg) (hfg := hfg) (k := k)

/-- MK-15.8. Integration by parts on the torus: a coordinate partial derivative integrates to zero,
and `∫ (∂ⱼ f) g = -∫ f (∂ⱼ g)`. -/
theorem kohnOttoTorus_integration_by_parts [DecidableEq d] :
    (∀ (f g : UnitAddTorus d → ℝ) (j : d) (_ : Continuous f) (_ : Continuous g)
      (_ : TorusPartial f g j),
      ∫ y, g y = 0) ∧
    (∀ (f f' g g' : UnitAddTorus d → ℝ) (j : d) (_ : Continuous f) (_ : Continuous f')
      (_ : Continuous g) (_ : Continuous g') (_ : TorusPartial f f' j) (_ : TorusPartial g g' j),
      ∫ y, f' y * g y = -∫ y, f y * g' y) :=
  ⟨integral_torusPartial_eq_zero,
    torus_integration_by_parts⟩

/-- MK-15.9. The `Ḣ⁻¹` norm of a Laplacian equals the Dirichlet energy: `‖Δμ‖²_{Ḣ⁻¹} = ∫ |∇μ|²`. -/
theorem kohnOttoTorus_hMinusOne_laplacian [DecidableEq d] (μ : UnitAddTorus d → ℝ)
    (ζ M : UnitAddTorus d → d → ℝ) (hμ : Continuous μ) (hζ : Continuous ζ) (hM : Continuous M)
    (hGrad : ∀ j, TorusPartial μ (fun y => ζ y j) j)
    (hDiv : ∀ j, TorusPartial (fun y => ζ y j) (fun y => M y j) j) :
    torusHMinusOneNorm (fun y => ∑ j, M y j) ^ 2 = ∫ y, ∑ j, ζ y j ^ 2 :=
  torusHMinusOneNorm_sq_laplacian (μ := μ) (ζ := ζ) (M := M) (hμ := hμ) (hζ := hζ) (hM := hM)
    (hGrad := hGrad) (hDiv := hDiv)

/-- MK-15.10. The pointwise time derivative is the `Ḣ⁻¹` velocity: `‖f‖_{Ḣ⁻¹} ≤ ‖f‖_{L²}`, and
difference quotients of a jointly `C¹` path converge in `Ḣ⁻¹` (all-time hypotheses). -/
theorem kohnOttoTorus_hMinusOne_velocity :
    (∀ (f : UnitAddTorus d → ℝ) (_ : Continuous f),
      torusHMinusOneNorm f ≤ Real.sqrt (∫ y, f y ^ 2)) ∧
    (∀ (u w : ℝ → UnitAddTorus d → ℝ) (t : ℝ)
      (_ : Continuous fun p : ℝ × UnitAddTorus d => u p.1 p.2)
      (_ : Continuous fun p : ℝ × UnitAddTorus d => w p.1 p.2)
      (_ : ∀ s y, HasDerivAt (fun s => u s y) (w s y) s),
      Tendsto (fun h => torusHMinusOneNorm (fun y => (u (t + h) y - u t y) / h - w t y))
        (𝓝[≠] 0) (𝓝 0)) :=
  ⟨torusHMinusOneNorm_le_sqrt_integral_sq,
    torusHMinusOneNorm_slope_tendsto⟩

/-- MK-15.11. Energy dissipation identity `dE/dt = -‖∂ₜu‖²_{Ḣ⁻¹}` for smooth Cahn–Hilliard solutions
(all-time hypotheses). -/
theorem kohnOttoTorus_energy_dissipation_allTime [DecidableEq d] (ε : ℝ)
    (u w μ : ℝ → UnitAddTorus d → ℝ) (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : Continuous fun p : ℝ × UnitAddTorus d => u p.1 p.2)
    (hw : Continuous fun p : ℝ × UnitAddTorus d => w p.1 p.2)
    (hH : Continuous fun p : ℝ × UnitAddTorus d => H p.1 p.2) (hγ : ∀ t, Continuous (γ t))
    (hμ : ∀ t, Continuous (μ t)) (hζ : ∀ t, Continuous (ζ t)) (hM : ∀ t, Continuous (M t))
    (hTime : ∀ t y, HasDerivAt (fun s => u s y) (w t y) t)
    (hGradU : ∀ t j, TorusPartial (u t) (fun y => γ t y j) j)
    (hHess : ∀ t j, TorusPartial (fun y => γ t y j) (fun y => H t y j) j)
    (hGradMu : ∀ t j, TorusPartial (μ t) (fun y => ζ t y j) j)
    (hDivMu : ∀ t j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hChem : ∀ t y, μ t y = -ε ^ 2 * ∑ j, H t y j + (2 * u t y ^ 3 - 2 * u t y))
    (hCH : ∀ t y, w t y = ∑ j, M t y j) (t : ℝ) :
    HasDerivAt (fun s => chTorusEnergy ε (u s) (γ s)) (-torusHMinusOneNorm (w t) ^ 2) t :=
  chTorusEnergy_hasDerivAt_cahnHilliard (ε := ε) (u := u) (w := w) (μ := μ) (γ := γ) (H := H)
    (ζ := ζ) (M := M) (hu := hu) (hw := hw) (hH := hH) (hγ := hγ) (hμ := hμ) (hζ := hζ) (hM := hM)
    (hTime := hTime) (hGradU := hGradU) (hHess := hHess) (hGradMu := hGradMu) (hDivMu := hDivMu)
    (hChem := hChem) (hCH := hCH) (t := t)

/-- MK-15.12. Mass conservation for smooth Cahn–Hilliard solutions (all-time hypotheses). -/
theorem kohnOttoTorus_mass_conserved_allTime [DecidableEq d] (u w : ℝ → UnitAddTorus d → ℝ)
    (ζ M : ℝ → UnitAddTorus d → d → ℝ) (hu : Continuous fun p : ℝ × UnitAddTorus d => u p.1 p.2)
    (hw : Continuous fun p : ℝ × UnitAddTorus d => w p.1 p.2) (hζ : ∀ t, Continuous (ζ t))
    (hM : ∀ t, Continuous (M t)) (hTime : ∀ t y, HasDerivAt (fun s => u s y) (w t y) t)
    (hDivMu : ∀ t j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hCH : ∀ t y, w t y = ∑ j, M t y j) (t : ℝ) :
    ∫ y, u t y = ∫ y, u 0 y :=
  chTorus_mean_conserved (u := u) (w := w) (ζ := ζ) (M := M) (hu := hu) (hw := hw) (hζ := hζ)
    (hM := hM) (hTime := hTime) (hDivMu := hDivMu) (hCH := hCH) (t := t)

/-- MK-15.13. Kohn–Otto coarsening bound for smooth Cahn–Hilliard solutions with zero mean, given
differentiability of the `Ḣ⁻¹` length (all-time hypotheses). -/
theorem kohnOttoTorus_coarsening_cahnHilliard_of_length [DecidableEq d] [Nonempty d] {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 ≤ T) (u w μ : ℝ → UnitAddTorus d → ℝ)
    (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ) (l : ℝ → ℝ)
    (hu : Continuous fun p : ℝ × UnitAddTorus d => u p.1 p.2)
    (hw : Continuous fun p : ℝ × UnitAddTorus d => w p.1 p.2)
    (hH : Continuous fun p : ℝ × UnitAddTorus d => H p.1 p.2) (hγ : ∀ t, Continuous (γ t))
    (hμ : ∀ t, Continuous (μ t)) (hζ : ∀ t, Continuous (ζ t)) (hM : ∀ t, Continuous (M t))
    (hTime : ∀ t y, HasDerivAt (fun s => u s y) (w t y) t)
    (hGrad : ∀ t, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hHess : ∀ t j, TorusPartial (fun y => γ t y j) (fun y => H t y j) j)
    (hGradMu : ∀ t j, TorusPartial (μ t) (fun y => ζ t y j) j)
    (hDivMu : ∀ t j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hChem : ∀ t y, μ t y = -ε ^ 2 * ∑ j, H t y j + (2 * u t y ^ 3 - 2 * u t y))
    (hCH : ∀ t y, w t y = ∑ j, M t y j) (hMean : ∫ y, u 0 y = 0)
    (hLd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => torusHMinusOneNorm (u t)) (l t) t)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ 1 / 48)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 :=
  chTorus_coarsening_cahnHilliard (ε := ε) (T := T) (hε := hε) (hT := hT) (u := u) (w := w) (μ := μ)
    (γ := γ) (H := H) (ζ := ζ) (M := M) (l := l) (hu := hu) (hw := hw) (hH := hH) (hγ := hγ)
    (hμ := hμ) (hζ := hζ) (hM := hM) (hTime := hTime) (hGrad := hGrad) (hHess := hHess)
    (hGradMu := hGradMu) (hDivMu := hDivMu) (hChem := hChem) (hCH := hCH) (hMean := hMean)
    (hLd := hLd) (hSmall := hSmall) (hLong := hLong)

/-- MK-15.14. Quadratic expansion of the `Ḣ⁻¹` norm: `‖f + h g‖² = ‖f‖² + 2h⟨f, g⟩ + h²‖g‖²`. -/
theorem kohnOttoTorus_hMinusOne_sq_expansion (f g : UnitAddTorus d → ℝ) (hf : Continuous f)
    (hg : Continuous g) (h : ℝ) :
    torusHMinusOneNorm (fun y => f y + h * g y) ^ 2 =
      torusHMinusOneNorm f ^ 2 + 2 * h * torusHMinusOneInner f g +
      h ^ 2 * torusHMinusOneNorm g ^ 2 :=
  torusHMinusOneNorm_sq_add_smul (f := f) (g := g) (hf := hf) (hg := hg) (h := h)

/-- MK-15.15. Differentiability of the `Ḣ⁻¹` length along a path with an `Ḣ⁻¹` velocity, where the
length is nonzero. -/
theorem kohnOttoTorus_length_hasDerivAt (u v : ℝ → UnitAddTorus d → ℝ) (t : ℝ)
    (hu : ∀ s, Continuous (u s)) (hv : Continuous (v t))
    (hVel : Tendsto (fun h => torusHMinusOneNorm (fun y => (u (t + h) y - u t y) / h - v t y))
      (𝓝[≠] 0) (𝓝 0)) (hpos : torusHMinusOneNorm (u t) ≠ 0) :
    HasDerivAt (fun s => torusHMinusOneNorm (u s))
      (torusHMinusOneInner (u t) (v t) / torusHMinusOneNorm (u t)) t :=
  torusHMinusOneNorm_hasDerivAt (u := u) (v := v) (t := t) (hu := hu) (hv := hv) (hVel := hVel)
    (hpos := hpos)

/-- MK-15.16. Kohn–Otto coarsening bound for smooth Cahn–Hilliard solutions with zero mean, length
derivative derived (all-time hypotheses: eternal solutions). -/
theorem kohnOttoTorus_coarsening_cahnHilliard_allTime [DecidableEq d] [Nonempty d] {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 ≤ T) (u w μ : ℝ → UnitAddTorus d → ℝ)
    (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : Continuous fun p : ℝ × UnitAddTorus d => u p.1 p.2)
    (hw : Continuous fun p : ℝ × UnitAddTorus d => w p.1 p.2)
    (hH : Continuous fun p : ℝ × UnitAddTorus d => H p.1 p.2) (hγ : ∀ t, Continuous (γ t))
    (hμ : ∀ t, Continuous (μ t)) (hζ : ∀ t, Continuous (ζ t)) (hM : ∀ t, Continuous (M t))
    (hTime : ∀ t y, HasDerivAt (fun s => u s y) (w t y) t)
    (hGrad : ∀ t, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hHess : ∀ t j, TorusPartial (fun y => γ t y j) (fun y => H t y j) j)
    (hGradMu : ∀ t j, TorusPartial (μ t) (fun y => ζ t y j) j)
    (hDivMu : ∀ t j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hChem : ∀ t y, μ t y = -ε ^ 2 * ∑ j, H t y j + (2 * u t y ^ 3 - 2 * u t y))
    (hCH : ∀ t y, w t y = ∑ j, M t y j) (hMean : ∫ y, u 0 y = 0)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ 1 / 48)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 :=
  chTorus_coarsening_cahnHilliard_smooth (ε := ε) (T := T) (hε := hε) (hT := hT) (u := u) (w := w)
    (μ := μ) (γ := γ) (H := H) (ζ := ζ) (M := M) (hu := hu) (hw := hw) (hH := hH) (hγ := hγ)
    (hμ := hμ) (hζ := hζ) (hM := hM) (hTime := hTime) (hGrad := hGrad) (hHess := hHess)
    (hGradMu := hGradMu) (hDivMu := hDivMu) (hChem := hChem) (hCH := hCH) (hMean := hMean)
    (hSmall := hSmall) (hLong := hLong)

/-- MK-15.17. Constants are invisible to the `Ḣ⁻¹` norm. -/
theorem kohnOttoTorus_hMinusOne_sub_const (u : UnitAddTorus d → ℝ) (hu : Continuous u) (c : ℝ) :
    torusHMinusOneNorm (fun y => u y - c) = torusHMinusOneNorm u :=
  torusHMinusOneNorm_sub_const (u := u) (hu := hu) (c := c)

/-- MK-15.18. Kohn–Otto energy–`Ḣ⁻¹` interpolation for a general mean `m ∈ (-1, 1)`. -/
theorem kohnOttoTorus_interpolation_mean [Nonempty d] {ε m : ℝ} (hε : 0 < ε) (hm : |m| < 1)
    (u : UnitAddTorus d → ℝ) (γ : UnitAddTorus d → d → ℝ) (hu : Continuous u) (hγ : Continuous γ)
    (hGrad : ∀ x v : d → ℝ, HasDerivAt (fun s : ℝ => u (torusProj (x + s • v)))
      (∑ j, γ (torusProj x) j * v j) 0) (hMean : ∫ y, u y = m)
    (hSmall : chTorusEnergy ε u γ ≤ (1 - |m|) ^ 3 / 208) :
    ε ^ 2 * (1 - |m|) ^ 4 ≤ 139392 * (Fintype.card d : ℝ) ^ 3 *
      (chTorusEnergy ε u γ * torusHMinusOneNorm u) ^ 2 :=
  chTorus_energy_length_interpolation_mean (ε := ε) (m := m) (hε := hε) (hm := hm) (u := u) (γ := γ)
    (hu := hu) (hγ := hγ) (hGrad := hGrad) (hMean := hMean) (hSmall := hSmall)

/-- MK-15.19. Kohn–Otto coarsening bound for a general mean, given the dissipation inequality
(two-sided derivatives). -/
theorem kohnOttoTorus_coarsening_mean_of_dissipation [Nonempty d] {ε m T : ℝ} (hε : 0 < ε)
    (hm : |m| < 1) (hT : 0 ≤ T) (u : ℝ → UnitAddTorus d → ℝ) (γ : ℝ → UnitAddTorus d → d → ℝ)
    (e l : ℝ → ℝ) (hu : ∀ t ∈ Icc 0 T, Continuous (u t)) (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t))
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
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 :=
  chTorus_coarsening_mean (ε := ε) (m := m) (T := T) (hε := hε) (hm := hm) (hT := hT) (u := u)
    (γ := γ) (e := e) (l := l) (hu := hu) (hγ := hγ) (hGrad := hGrad) (hMean := hMean) (hEc := hEc)
    (hEd := hEd) (hLd := hLd) (hDiss := hDiss) (hSmall := hSmall) (hLong := hLong)

/-- MK-15.20. Kohn–Otto coarsening bound for smooth Cahn–Hilliard solutions of mean `m ∈ (-1, 1)`
(all-time hypotheses: eternal solutions). -/
theorem kohnOttoTorus_coarsening_cahnHilliard_mean_allTime [DecidableEq d] [Nonempty d]
    {ε m T : ℝ} (hε : 0 < ε) (hm : |m| < 1) (hT : 0 ≤ T) (u w μ : ℝ → UnitAddTorus d → ℝ)
    (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : Continuous fun p : ℝ × UnitAddTorus d => u p.1 p.2)
    (hw : Continuous fun p : ℝ × UnitAddTorus d => w p.1 p.2)
    (hH : Continuous fun p : ℝ × UnitAddTorus d => H p.1 p.2) (hγ : ∀ t, Continuous (γ t))
    (hμ : ∀ t, Continuous (μ t)) (hζ : ∀ t, Continuous (ζ t)) (hM : ∀ t, Continuous (M t))
    (hTime : ∀ t y, HasDerivAt (fun s => u s y) (w t y) t)
    (hGrad : ∀ t, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hHess : ∀ t j, TorusPartial (fun y => γ t y j) (fun y => H t y j) j)
    (hGradMu : ∀ t j, TorusPartial (μ t) (fun y => ζ t y j) j)
    (hDivMu : ∀ t j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hChem : ∀ t y, μ t y = -ε ^ 2 * ∑ j, H t y j + (2 * u t y ^ 3 - 2 * u t y))
    (hCH : ∀ t y, w t y = ∑ j, M t y j) (hMean : ∫ y, u 0 y = m)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ (1 - |m|) ^ 3 / 208)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 :=
  chTorus_coarsening_cahnHilliard_mean (ε := ε) (m := m) (T := T) (hε := hε) (hm := hm) (hT := hT)
    (u := u) (w := w) (μ := μ) (γ := γ) (H := H) (ζ := ζ) (M := M) (hu := hu) (hw := hw) (hH := hH)
    (hγ := hγ) (hμ := hμ) (hζ := hζ) (hM := hM) (hTime := hTime) (hGrad := hGrad) (hHess := hHess)
    (hGradMu := hGradMu) (hDivMu := hDivMu) (hChem := hChem) (hCH := hCH) (hMean := hMean)
    (hSmall := hSmall) (hLong := hLong)

/-- MK-15.21. Kohn–Otto scalar ODE lemma on `[0, T]` (one-sided derivatives, dissipation on `(0,
T)`): the cubic estimate and the time-integral bound. -/
theorem kohnOttoTorus_scalar_ode_Icc :
    (∀ {T : ℝ} (_ : 0 ≤ T) (E L A e l : ℝ → ℝ) (_ : ∀ t ∈ Icc 0 T, 0 < E t)
      (_ : ∀ t ∈ Icc 0 T, 1 ≤ E t * L t) (_ : ∀ t ∈ Ioo 0 T, l t ^ 2 ≤ -e t)
      (_ : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (e t) (Icc 0 T) t)
      (_ : ∀ t ∈ Icc 0 T, HasDerivWithinAt L (l t) (Icc 0 T) t)
      (_ : ∀ t ∈ Icc 0 T, HasDerivWithinAt A (E t ^ 2) (Icc 0 T) t) (_ : A 0 = 0),
      L 0 ^ 3 + 3 * T / 16 ≤ (A T + L 0) ^ 3) ∧
    (∀ {T : ℝ} (_ : 0 ≤ T) (E L e l : ℝ → ℝ) (_ : ∀ t ∈ Icc 0 T, 0 < E t)
      (_ : ∀ t ∈ Icc 0 T, 1 ≤ E t * L t) (_ : ∀ t ∈ Ioo 0 T, l t ^ 2 ≤ -e t)
      (_ : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (e t) (Icc 0 T) t)
      (_ : ∀ t ∈ Icc 0 T, HasDerivWithinAt L (l t) (Icc 0 T) t) (_ : 128 * L 0 ^ 3 ≤ 3 * T),
      3 * T / 128 ≤ (∫ t in (0 : ℝ)..T, E t ^ 2) ^ 3) :=
  ⟨kohnOtto_integrated_energy_cube_Icc,
    kohnOtto_time_integral_sq_Icc⟩

/-- MK-15.22. Kohn–Otto coarsening bound on `[0, T]`, given the dissipation inequality (zero mean).
-/
theorem kohnOttoTorus_coarsening_of_dissipation_Icc [Nonempty d] {ε T : ℝ} (hε : 0 < ε)
    (hT : 0 ≤ T) (u : ℝ → UnitAddTorus d → ℝ) (γ : ℝ → UnitAddTorus d → d → ℝ) (e l : ℝ → ℝ)
    (hu : ∀ t ∈ Icc 0 T, Continuous (u t)) (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t))
    (hGrad : ∀ t ∈ Icc 0 T, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hMean : ∀ t ∈ Icc 0 T, ∫ y, u t y = 0)
    (hEd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun t => chTorusEnergy ε (u t) (γ t)) (e t) (Icc 0 T) t)
    (hLd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun t => torusHMinusOneNorm (u t)) (l t) (Icc 0 T) t)
    (hDiss : ∀ t ∈ Icc 0 T, l t ^ 2 ≤ -e t) (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ 1 / 48)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 :=
  chTorus_coarsening_Icc (ε := ε) (T := T) (hε := hε) (hT := hT) (u := u) (γ := γ) (e := e) (l := l)
    (hu := hu) (hγ := hγ) (hGrad := hGrad) (hMean := hMean) (hEd := hEd) (hLd := hLd)
    (hDiss := hDiss) (hSmall := hSmall) (hLong := hLong)

/-- MK-15.23. Kohn–Otto coarsening bound on `[0, T]`, given the dissipation inequality (mean `m`).
-/
theorem kohnOttoTorus_coarsening_mean_of_dissipation_Icc [Nonempty d] {ε m T : ℝ} (hε : 0 < ε)
    (hm : |m| < 1) (hT : 0 ≤ T) (u : ℝ → UnitAddTorus d → ℝ) (γ : ℝ → UnitAddTorus d → d → ℝ)
    (e l : ℝ → ℝ) (hu : ∀ t ∈ Icc 0 T, Continuous (u t)) (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t))
    (hGrad : ∀ t ∈ Icc 0 T, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hMean : ∀ t ∈ Icc 0 T, ∫ y, u t y = m)
    (hEd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun t => chTorusEnergy ε (u t) (γ t)) (e t) (Icc 0 T) t)
    (hLd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun t => torusHMinusOneNorm (u t)) (l t) (Icc 0 T) t)
    (hDiss : ∀ t ∈ Icc 0 T, l t ^ 2 ≤ -e t)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ (1 - |m|) ^ 3 / 208)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 :=
  chTorus_coarsening_mean_Icc (ε := ε) (m := m) (T := T) (hε := hε) (hm := hm) (hT := hT) (u := u)
    (γ := γ) (e := e) (l := l) (hu := hu) (hγ := hγ) (hGrad := hGrad) (hMean := hMean) (hEd := hEd)
    (hLd := hLd) (hDiss := hDiss) (hSmall := hSmall) (hLong := hLong)

/-- MK-15.24. Energy dissipation identity on `[0, T]` for smooth Cahn–Hilliard solutions. -/
theorem kohnOttoTorus_energy_dissipation [DecidableEq d] (ε T : ℝ)
    (u w μ : ℝ → UnitAddTorus d → ℝ) (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : ContinuousOn (fun p : ℝ × UnitAddTorus d => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw : ContinuousOn (fun p : ℝ × UnitAddTorus d => w p.1 p.2) (Icc 0 T ×ˢ univ))
    (hH : ContinuousOn (fun p : ℝ × UnitAddTorus d => H p.1 p.2) (Icc 0 T ×ˢ univ))
    (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t)) (hμ : ∀ t ∈ Icc 0 T, Continuous (μ t))
    (hζ : ∀ t ∈ Icc 0 T, Continuous (ζ t)) (hM : ∀ t ∈ Icc 0 T, Continuous (M t))
    (hTime : ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => u s y) (w t y) (Icc 0 T) t)
    (hGradU : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (u t) (fun y => γ t y j) j)
    (hHess : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (fun y => γ t y j) (fun y => H t y j) j)
    (hGradMu : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (μ t) (fun y => ζ t y j) j)
    (hDivMu : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hChem : ∀ t ∈ Icc 0 T, ∀ y, μ t y = -ε ^ 2 * ∑ j, H t y j + (2 * u t y ^ 3 - 2 * u t y))
    (hCH : ∀ t ∈ Icc 0 T, ∀ y, w t y = ∑ j, M t y j) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => chTorusEnergy ε (u s) (γ s)) (-torusHMinusOneNorm (w t) ^ 2)
      (Icc 0 T) t :=
  chTorusEnergy_hasDerivWithinAt_cahnHilliard_Icc (ε := ε) (T := T) (u := u) (w := w) (μ := μ)
    (γ := γ) (H := H) (ζ := ζ) (M := M) (hu := hu) (hw := hw) (hH := hH) (hγ := hγ) (hμ := hμ)
    (hζ := hζ) (hM := hM) (hTime := hTime) (hGradU := hGradU) (hHess := hHess) (hGradMu := hGradMu)
    (hDivMu := hDivMu) (hChem := hChem) (hCH := hCH) (t := t) (ht := ht)

/-- MK-15.25. Mass conservation on `[0, T]` for smooth Cahn–Hilliard solutions. -/
theorem kohnOttoTorus_mass_conserved [DecidableEq d] (T : ℝ) (u w : ℝ → UnitAddTorus d → ℝ)
    (ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : ContinuousOn (fun p : ℝ × UnitAddTorus d => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw : ContinuousOn (fun p : ℝ × UnitAddTorus d => w p.1 p.2) (Icc 0 T ×ˢ univ))
    (hζ : ∀ t ∈ Icc 0 T, Continuous (ζ t)) (hM : ∀ t ∈ Icc 0 T, Continuous (M t))
    (hTime : ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => u s y) (w t y) (Icc 0 T) t)
    (hDivMu : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hCH : ∀ t ∈ Icc 0 T, ∀ y, w t y = ∑ j, M t y j) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ y, u t y = ∫ y, u 0 y :=
  chTorus_mean_conserved_Icc (T := T) (u := u) (w := w) (ζ := ζ) (M := M) (hu := hu) (hw := hw)
    (hζ := hζ) (hM := hM) (hTime := hTime) (hDivMu := hDivMu) (hCH := hCH) (t := t) (ht := ht)

/-- MK-15.26. `Ḣ⁻¹` velocity and length derivative within a set: difference quotients on `[0, T]`
converge in `Ḣ⁻¹`, the length has the derivative `⟨u, v⟩/‖u‖`, and any derivative is bounded by
`‖v‖`. -/
theorem kohnOttoTorus_length_derivWithin :
    (∀ (T : ℝ) (u w : ℝ → UnitAddTorus d → ℝ) {t : ℝ} (_ : t ∈ Icc 0 T)
      (_ : ContinuousOn (fun p : ℝ × UnitAddTorus d => u p.1 p.2) (Icc 0 T ×ˢ univ))
      (_ : ContinuousOn (fun p : ℝ × UnitAddTorus d => w p.1 p.2) (Icc 0 T ×ˢ univ))
      (_ : ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => u s y) (w t y) (Icc 0 T) t),
      Tendsto (fun s => torusHMinusOneNorm (fun y => (u s y - u t y) / (s - t) - w t y))
        (𝓝[Icc 0 T \ {t}] t) (𝓝 0)) ∧
    (∀ (u v : ℝ → UnitAddTorus d → ℝ) (S : Set ℝ) {t : ℝ} (_ : ∀ s ∈ S, Continuous (u s))
      (_ : t ∈ S) (_ : Continuous (v t))
      (_ : Tendsto (fun s => torusHMinusOneNorm (fun y => (u s y - u t y) / (s - t) - v t y))
        (𝓝[S \ {t}] t) (𝓝 0)) (_ : torusHMinusOneNorm (u t) ≠ 0),
      HasDerivWithinAt (fun s => torusHMinusOneNorm (u s))
        (torusHMinusOneInner (u t) (v t) / torusHMinusOneNorm (u t)) S t) ∧
    (∀ (u v : ℝ → UnitAddTorus d → ℝ) (S : Set ℝ) {t l : ℝ} (_ : ∀ s ∈ S, Continuous (u s))
      (_ : t ∈ S) (_ : Continuous (v t))
      (_ : Tendsto (fun s => torusHMinusOneNorm (fun y => (u s y - u t y) / (s - t) - v t y))
        (𝓝[S \ {t}] t) (𝓝 0)) (_ : (𝓝[S \ {t}] t).NeBot)
      (_ : HasDerivWithinAt (fun s => torusHMinusOneNorm (u s)) l S t),
      |l| ≤ torusHMinusOneNorm (v t)) :=
  ⟨torusHMinusOneNorm_slope_tendsto_Icc,
    torusHMinusOneNorm_hasDerivWithinAt,
    torusHMinusOneNorm_derivWithin_le⟩

/-- MK-15.27. **Kohn–Otto coarsening bound for smooth Cahn–Hilliard solutions on `[0, T]`** (zero
initial mean): `(∫₀ᵀ E²)³ ≥ 3κ⁴T/128` with `κ = ε/(84 d²)` once `128 L(0)³ ≤ 3κT`. -/
theorem kohnOttoTorus_coarsening_cahnHilliard [DecidableEq d] [Nonempty d] {ε T : ℝ} (hε : 0 < ε)
    (hT : 0 ≤ T) (u w μ : ℝ → UnitAddTorus d → ℝ) (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : ContinuousOn (fun p : ℝ × UnitAddTorus d => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw : ContinuousOn (fun p : ℝ × UnitAddTorus d => w p.1 p.2) (Icc 0 T ×ˢ univ))
    (hH : ContinuousOn (fun p : ℝ × UnitAddTorus d => H p.1 p.2) (Icc 0 T ×ˢ univ))
    (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t)) (hμ : ∀ t ∈ Icc 0 T, Continuous (μ t))
    (hζ : ∀ t ∈ Icc 0 T, Continuous (ζ t)) (hM : ∀ t ∈ Icc 0 T, Continuous (M t))
    (hTime : ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => u s y) (w t y) (Icc 0 T) t)
    (hGrad : ∀ t ∈ Icc 0 T, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hHess : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (fun y => γ t y j) (fun y => H t y j) j)
    (hGradMu : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (μ t) (fun y => ζ t y j) j)
    (hDivMu : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hChem : ∀ t ∈ Icc 0 T, ∀ y, μ t y = -ε ^ 2 * ∑ j, H t y j + (2 * u t y ^ 3 - 2 * u t y))
    (hCH : ∀ t ∈ Icc 0 T, ∀ y, w t y = ∑ j, M t y j) (hMean : ∫ y, u 0 y = 0)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ 1 / 48)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 :=
  chTorus_coarsening_cahnHilliard_Icc (ε := ε) (T := T) (hε := hε) (hT := hT) (u := u) (w := w)
    (μ := μ) (γ := γ) (H := H) (ζ := ζ) (M := M) (hu := hu) (hw := hw) (hH := hH) (hγ := hγ)
    (hμ := hμ) (hζ := hζ) (hM := hM) (hTime := hTime) (hGrad := hGrad) (hHess := hHess)
    (hGradMu := hGradMu) (hDivMu := hDivMu) (hChem := hChem) (hCH := hCH) (hMean := hMean)
    (hSmall := hSmall) (hLong := hLong)

/-- MK-15.28. **Kohn–Otto coarsening bound for smooth Cahn–Hilliard solutions on `[0, T]`** (initial
mean `m ∈ (-1, 1)`): `(∫₀ᵀ E²)³ ≥ 3κ⁴T/128` with `κ = ε(1-|m|)²/(374 d²)` once `128 L(0)³ ≤ 3κT`. -/
theorem kohnOttoTorus_coarsening_cahnHilliard_mean [DecidableEq d] [Nonempty d] {ε m T : ℝ}
    (hε : 0 < ε) (hm : |m| < 1) (hT : 0 ≤ T) (u w μ : ℝ → UnitAddTorus d → ℝ)
    (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : ContinuousOn (fun p : ℝ × UnitAddTorus d => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw : ContinuousOn (fun p : ℝ × UnitAddTorus d => w p.1 p.2) (Icc 0 T ×ˢ univ))
    (hH : ContinuousOn (fun p : ℝ × UnitAddTorus d => H p.1 p.2) (Icc 0 T ×ˢ univ))
    (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t)) (hμ : ∀ t ∈ Icc 0 T, Continuous (μ t))
    (hζ : ∀ t ∈ Icc 0 T, Continuous (ζ t)) (hM : ∀ t ∈ Icc 0 T, Continuous (M t))
    (hTime : ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => u s y) (w t y) (Icc 0 T) t)
    (hGrad : ∀ t ∈ Icc 0 T, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hHess : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (fun y => γ t y j) (fun y => H t y j) j)
    (hGradMu : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (μ t) (fun y => ζ t y j) j)
    (hDivMu : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hChem : ∀ t ∈ Icc 0 T, ∀ y, μ t y = -ε ^ 2 * ∑ j, H t y j + (2 * u t y ^ 3 - 2 * u t y))
    (hCH : ∀ t ∈ Icc 0 T, ∀ y, w t y = ∑ j, M t y j) (hMean : ∫ y, u 0 y = m)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ (1 - |m|) ^ 3 / 208)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 :=
  chTorus_coarsening_cahnHilliard_mean_Icc (ε := ε) (m := m) (T := T) (hε := hε) (hm := hm)
    (hT := hT) (u := u) (w := w) (μ := μ) (γ := γ) (H := H) (ζ := ζ) (M := M) (hu := hu) (hw := hw)
    (hH := hH) (hγ := hγ) (hμ := hμ) (hζ := hζ) (hM := hM) (hTime := hTime) (hGrad := hGrad)
    (hHess := hHess) (hGradMu := hGradMu) (hDivMu := hDivMu) (hChem := hChem) (hCH := hCH)
    (hMean := hMean) (hSmall := hSmall) (hLong := hLong)

end Coelestis.Microstructure
