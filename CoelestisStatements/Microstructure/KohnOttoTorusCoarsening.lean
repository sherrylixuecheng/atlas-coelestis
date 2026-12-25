import Mathlib
import CoelestisStatements.Microstructure.KohnOttoAveragedCoarsening

/-!
# MK-15 · Kohn–Otto coarsening bound for Cahn–Hilliard on the `d`-torus

Setting: the unit torus `𝕋ᵈ = (ℝ/ℤ)ᵈ` (any finite index type `d`, `d` nonempty) with its
Haar probability measure. A concentration field `u : 𝕋ᵈ → ℝ` is continuous, has mean zero and a
continuous gradient field `γ`: along every line `s ↦ x + s v` of the covering space `ℝᵈ` the
lift of `u` has derivative `∑ⱼ γⱼ vⱼ`. The free energy with interface width `ε > 0` is
`E = ∫ (ε²/2 |γ|² + (1 - u²)²/2)`; the length is the negative Sobolev norm
`L = ‖u‖_{Ḣ⁻¹} = (∑_{k ≠ 0} |û_k|² / (4π²|k|²))^{1/2}` (the `k = 0` term is zero because Lean
divides by zero to zero). The unit torus with width `ε` is Kohn and Otto's box of side `1/ε`
in their units, where their `E` is ours and their `L` is ours divided by `ε`.

Results.
* `chTorus_energy_length_interpolation`: if `E ≤ 1/48` then `ε² ≤ 6936 d³ (E L)²`, i.e.
  `E L ≥ c(d) ε` (Kohn–Otto's interpolation `E·L ≳ 1` in their units, here in any dimension).
* `chTorus_coarsening`: along a trajectory whose energy and length are differentiable with the
  dissipation inequality `(dL/dt)² ≤ -dE/dt` (explicit hypothesis), mean zero and
  `E(0) ≤ 1/48`, the time integral of `E²` obeys `(∫₀ᵀ E²)³ ≥ 3 κ⁴ T / 128` with
  `κ = ε/(84 d²)`, once `T ≥ 128 L(0)³ / (3κ)` (Theorem 1 of Kohn–Otto 2002, constant mobility:
  the time average of `E²` is at least of order `T^{-2/3}`).

Proof sketch. Interpolation: with `w = u/(1+u²)` one has `u w ≥ 1/3 - (1-u²)²` and the
Modica–Mortola bound `ε Σⱼ |∂ⱼ w| ≤ d · (energy density)`. Average `w` over translates by the
box `[-ℓ, ℓ]ᵈ` to get `w_ℓ`. The `L¹` distance `‖w - w_ℓ‖₁ ≤ ℓ Σⱼ ‖∂ⱼ w‖₁` follows from the
fundamental theorem of calculus along segments and translation invariance of Haar measure. The
pairing `∫ u w_ℓ` is bounded with Parseval (Mathlib's `hasSum_prod_mFourierCoeff`) by
`λ/2 L² + d/(8 λ ℓ²)`, using the box multiplier `∏ⱼ sin(2πkⱼℓ)/(2πkⱼℓ)`. Optimising `ℓ, λ`
gives the interpolation. Coarsening: monotonicity of `E` from the dissipation inequality, the
interpolation at every time, a rescaling `t = s/κ`, and the scalar ODE lemma
`kohnOtto_time_integral_sq` of MK-25.

Assumptions as hypotheses: regularity (continuity, gradient field), zero mean, smallness
`E ≤ 1/48`, differentiability of `E(t)` and `L(t)` (two-sided on `[0, T]`, continuity of `E`
on `ℝ`), and the dissipation inequality `(dL/dt)² ≤ -dE/dt`. The specific double well
`(1-u²)²/2` and unit mobility are fixed.

Not covered: well-posedness of the Cahn–Hilliard equation and the derivation of the dissipation
inequality from it (the `Ḣ⁻¹` gradient-flow structure); nonzero mean; general double-well
potentials; degenerate mobility; Kohn–Otto's constants.

Catalogue id: MK-15. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set
open scoped ComplexConjugate

noncomputable section

namespace Coelestis.Microstructure

/-- Normalised Haar (probability) measure on `ℝ/ℤ`, as in Mathlib's multivariate Fourier file. -/
local instance haarSpace_kohnOttoTorusCoarsening :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance haarIsAddHaar_kohnOttoTorusCoarsening :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance haarIsProb_kohnOttoTorusCoarsening :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type} [Fintype d]

/-- The covering map `ℝᵈ → 𝕋ᵈ = (ℝ/ℤ)ᵈ`. -/
def torusProj (x : d → ℝ) : UnitAddTorus d := fun i => (x i : UnitAddCircle)

/-- Cahn–Hilliard free energy on the unit torus with interface width `ε`, double well
`(1 - u²)² / 2`, and gradient field `γ`. -/
def chTorusEnergy (ε : ℝ) (u : UnitAddTorus d → ℝ) (γ : UnitAddTorus d → d → ℝ) : ℝ :=
  ∫ y, (ε ^ 2 / 2 * ∑ j, γ y j ^ 2 + (1 - u y ^ 2) ^ 2 / 2)

/-- The negative Sobolev (Ḣ⁻¹) norm on the unit torus, via Fourier coefficients. -/
def torusHMinusOneNorm (u : UnitAddTorus d → ℝ) : ℝ :=
  Real.sqrt (∑' k : d → ℤ, ‖mFourierCoeff (fun y => (u y : ℂ)) k‖ ^ 2 /
    (4 * Real.pi ^ 2 * ∑ j, ((k j : ℝ)) ^ 2))


/-- The box `[-ℓ, ℓ]ᵈ` of translation vectors. -/
def boxSet (ℓ : ℝ) : Set (d → ℝ) := Set.univ.pi fun _ => Icc (-ℓ) ℓ

/-- **Kohn–Otto energy–length interpolation** on the `d`-torus. -/
theorem chTorus_energy_length_interpolation [Nonempty d] {ε : ℝ} (hε : 0 < ε)
    (u : UnitAddTorus d → ℝ) (γ : UnitAddTorus d → d → ℝ)
    (hu : Continuous u) (hγ : Continuous γ)
    (hGrad : ∀ x v : d → ℝ, HasDerivAt (fun s : ℝ => u (torusProj (x + s • v)))
      (∑ j, γ (torusProj x) j * v j) 0)
    (hMean : ∫ y, u y = 0)
    (hSmall : chTorusEnergy ε u γ ≤ 1 / 48) :
    ε ^ 2 ≤ 6936 * (Fintype.card d : ℝ) ^ 3 *
      (chTorusEnergy ε u γ * torusHMinusOneNorm u) ^ 2 := by
  sorry

/-- **Kohn–Otto coarsening bound** (Theorem 1, constant mobility) on the `d`-torus. -/
theorem chTorus_coarsening [Nonempty d] {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (u : ℝ → UnitAddTorus d → ℝ) (γ : ℝ → UnitAddTorus d → d → ℝ) (e l : ℝ → ℝ)
    (hu : ∀ t ∈ Icc 0 T, Continuous (u t)) (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t))
    (hGrad : ∀ t ∈ Icc 0 T, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hMean : ∀ t ∈ Icc 0 T, ∫ y, u t y = 0)
    (hEc : Continuous fun t => chTorusEnergy ε (u t) (γ t))
    (hEd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => chTorusEnergy ε (u t) (γ t)) (e t) t)
    (hLd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => torusHMinusOneNorm (u t)) (l t) t)
    (hDiss : ∀ t ∈ Icc 0 T, l t ^ 2 ≤ -e t)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ 1 / 48)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  sorry

end Coelestis.Microstructure
