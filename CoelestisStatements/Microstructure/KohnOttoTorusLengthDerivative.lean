import CoelestisStatements.Microstructure.KohnOttoTorusDissipation

/-!
# MK-15 · Differentiability of the `Ḣ⁻¹` length along a path on the `d`-torus

Setting as in `KohnOttoTorusCoarsening`: the unit torus `𝕋ᵈ` with Haar probability measure and
the negative Sobolev norm `L(f) = ‖f‖_{Ḣ⁻¹}` (`torusHMinusOneNorm`), defined from the Fourier
coefficients with weight `1/(4π²|k|²)` (the `k = 0` term is zero).

Results.
* `torusHMinusOneInner`: the `Ḣ⁻¹` inner product `⟨f, g⟩ = Σ_k Re(conj f̂_k ĝ_k)/(4π²|k|²)`.
* `torusHMinusOneNorm_sq_add_smul`: for continuous `f, g` and real `h`,
  `‖f + h g‖² = ‖f‖² + 2h⟨f, g⟩ + h²‖g‖²` (termwise in Fourier space, summability from
  Parseval).
* `torusHMinusOneNorm_hasDerivAt`: if a path `t ↦ u(t)` of continuous fields has velocity `v(t)`
  in the `Ḣ⁻¹` sense at `t` and `L(u(t)) ≠ 0`, then `s ↦ L(u(s))` is differentiable at `t` with
  derivative `⟨u(t), v(t)⟩ / L(u(t))`. Proof: `s ↦ L(u(t) + (s-t) v(t))` is the square root of a
  quadratic polynomial that is positive at `s = t`, and `L(u(s))` differs from it by at most
  `|s - t| · ‖(u(s) - u(t))/(s - t) - v(t)‖_{Ḣ⁻¹} = o(s - t)` (triangle inequality).
* `chTorus_coarsening_cahnHilliard_smooth`: Kohn–Otto's coarsening bound for smooth
  Cahn–Hilliard solutions with zero initial mean, with the differentiability hypothesis on
  `L(t)` of `chTorus_coarsening_cahnHilliard` removed. `L(t) > 0` on `[0, T]` follows from the
  interpolation `E L ≥ c ε` and the monotonicity of `E` (dissipation identity), so the previous
  result applies.

Assumptions: those of `chTorus_coarsening_cahnHilliard` except the differentiability of `L`:
existence and regularity of the smooth solution are hypotheses.

Time domain: the solution hypotheses here quantify over all `t : ℝ`, so these results cover
eternal solutions only (the Cahn–Hilliard equation is not backward-solvable). The headline
finite-time versions, with every hypothesis required on `[0, T]` only and one-sided time
derivatives at the endpoints, are in `KohnOttoTorusFiniteTime`.

Not covered: existence and regularity of Cahn–Hilliard solutions; nonzero mean (see
`KohnOttoTorusGeneralMean`); other potentials and mobilities.

Catalogue id: MK-15. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set Filter
open scoped Topology ComplexConjugate

noncomputable section

namespace Coelestis.Microstructure

local instance haarSpace_kohnOttoTorusLengthDerivative :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance haarIsAddHaar_kohnOttoTorusLengthDerivative :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance haarIsProb_kohnOttoTorusLengthDerivative :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type} [Fintype d]

/-- The `Ḣ⁻¹` inner product on the unit torus, via Fourier coefficients (the `k = 0` term is
zero). -/
def torusHMinusOneInner (f g : UnitAddTorus d → ℝ) : ℝ :=
  ∑' k : d → ℤ, (conj (mFourierCoeff (fun y => (f y : ℂ)) k) *
    mFourierCoeff (fun y => (g y : ℂ)) k).re / (4 * Real.pi ^ 2 * ∑ j, ((k j : ℝ)) ^ 2)

/-- **Quadratic expansion of the `Ḣ⁻¹` norm**: `‖f + h g‖² = ‖f‖² + 2h⟨f, g⟩ + h²‖g‖²`. -/
theorem torusHMinusOneNorm_sq_add_smul (f g : UnitAddTorus d → ℝ) (hf : Continuous f)
    (hg : Continuous g) (h : ℝ) :
    torusHMinusOneNorm (fun y => f y + h * g y) ^ 2 =
      torusHMinusOneNorm f ^ 2 + 2 * h * torusHMinusOneInner f g +
        h ^ 2 * torusHMinusOneNorm g ^ 2 := by
  sorry

/-- **Differentiability of the `Ḣ⁻¹` length** along a path with an `Ḣ⁻¹` velocity, where the
length is nonzero: `d/dt ‖u(t)‖_{Ḣ⁻¹} = ⟨u(t), v(t)⟩_{Ḣ⁻¹} / ‖u(t)‖_{Ḣ⁻¹}`. -/
theorem torusHMinusOneNorm_hasDerivAt (u v : ℝ → UnitAddTorus d → ℝ) (t : ℝ)
    (hu : ∀ s, Continuous (u s)) (hv : Continuous (v t))
    (hVel : Tendsto (fun h => torusHMinusOneNorm (fun y => (u (t + h) y - u t y) / h - v t y))
      (𝓝[≠] 0) (𝓝 0))
    (hpos : torusHMinusOneNorm (u t) ≠ 0) :
    HasDerivAt (fun s => torusHMinusOneNorm (u s))
      (torusHMinusOneInner (u t) (v t) / torusHMinusOneNorm (u t)) t := by
  sorry

/-- **Kohn–Otto coarsening bound for smooth Cahn–Hilliard solutions** on the `d`-torus (zero
initial mean), with no hypothesis on the time derivative of the `Ḣ⁻¹` length: its
differentiability is derived. All-time version: the solution hypotheses quantify over every
`t : ℝ` (eternal solutions); the headline finite-time version is
`chTorus_coarsening_cahnHilliard_Icc`. -/
theorem chTorus_coarsening_cahnHilliard_smooth [DecidableEq d] [Nonempty d] {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 ≤ T)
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
    (hMean : ∫ y, u 0 y = 0)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ 1 / 48)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  sorry

end Coelestis.Microstructure
