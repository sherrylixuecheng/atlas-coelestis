import CoelestisStatements.Microstructure.KohnOttoTorusGeneralMean

/-!
# MK-15 · Kohn–Otto coarsening for Cahn–Hilliard solutions on a finite time interval `[0, T]`

Setting as in `KohnOttoTorusCoarsening`: the unit torus `𝕋ᵈ` with Haar probability measure,
energy `E = ∫ (ε²/2 |∇u|² + (1-u²)²/2)` (`chTorusEnergy`) and length `L = ‖u‖_{Ḣ⁻¹}`
(`torusHMinusOneNorm`). A smooth Cahn–Hilliard solution (constant mobility, double well
`W(u) = (1-u²)²/2`) is given, as in `KohnOttoTorusDissipation`, by fields `u, w = ∂ₜu`,
`γⱼ = ∂ⱼu`, `Hⱼ = ∂ⱼγⱼ`, `μ = -ε² Σⱼ Hⱼ + 2u³ - 2u`, `ζⱼ = ∂ⱼμ`, `Mⱼ = ∂ⱼζⱼ` and the equation
`∂ₜu = Σⱼ Mⱼ = Δμ`.

**Time domain.** Every hypothesis on the solution is required only for `t ∈ [0, T]`:
* `u`, `w = ∂ₜu` and `H` are jointly continuous on `[0, T] × 𝕋ᵈ` (`ContinuousOn`);
* `∂ₜu = w` holds as a derivative within `[0, T]`, so it is one-sided at `t = 0` and `t = T`
  (`HasDerivWithinAt … (Icc 0 T)`);
* the spatial relations, the chemical potential and the equation hold for `t ∈ [0, T]` only.
This is the forward evolution of initial data on a finite interval. The Cahn–Hilliard equation is
not backward-solvable, so the earlier all-time theorems (`chTorus_coarsening_cahnHilliard`,
`chTorus_coarsening_cahnHilliard_smooth`, `chTorus_coarsening_cahnHilliard_mean`), whose
hypotheses quantify over all `t : ℝ`, apply only to eternal solutions; the theorems here are the
headline versions.

Results.
* `kohnOtto_integrated_energy_cube_Icc`, `kohnOtto_time_integral_sq_Icc`: the scalar ODE lemma of
  MK-25 with derivatives within `[0, T]` and the dissipation inequality only on `(0, T)`.
* `chTorus_coarsening_Icc`, `chTorus_coarsening_mean_Icc`: the abstract coarsening bounds
  (mean zero, resp. mean `m`) with derivatives of `E` and `L` within `[0, T]`; no continuity of
  `E` outside `[0, T]` is assumed.
* `chTorusEnergy_hasDerivWithinAt_cahnHilliard_Icc`: the dissipation identity
  `dE/dt = -‖∂ₜu‖²_{Ḣ⁻¹}` within `[0, T]`.
* `chTorus_mean_conserved_Icc`: conservation of the mean on `[0, T]`.
* `torusHMinusOneNorm_slope_tendsto_Icc`: `∂ₜu` is the `Ḣ⁻¹` velocity, within `[0, T]`.
* `torusHMinusOneNorm_hasDerivWithinAt`, `torusHMinusOneNorm_derivWithin_le`: derivative of the
  `Ḣ⁻¹` length within a set, and the bound `|L'| ≤ ‖v‖_{Ḣ⁻¹}`.
* `chTorus_coarsening_cahnHilliard_Icc` (zero initial mean) and
  `chTorus_coarsening_cahnHilliard_mean_Icc` (initial mean `m ∈ (-1, 1)`): **Kohn–Otto's
  coarsening bound `(∫₀ᵀ E²)³ ≥ 3κ⁴T/128` for smooth Cahn–Hilliard solutions on `[0, T]`**, with
  `κ = ε/(84 d²)`, resp. `κ = ε(1-|m|)²/(374 d²)`, once `128 L(0)³ ≤ 3κT`.

Proof sketch. The proofs of `KohnOttoTorusDissipation` and `KohnOttoTorusLengthDerivative` are
redone with slopes along the filter `𝓝[[0, T] \ {t}] t`: dominated convergence on the compact set
`[0, T] × 𝕋ᵈ`, the mean value inequality on the convex set `[0, T]`, and integration by parts
(`torus_integration_by_parts`) at each `s ∈ [0, T]`. The potential increment is written as
`W(u(s)) - W(u(t)) = (u(s) - u(t)) Q(s)` with `Q` jointly continuous. The scalar ODE lemma uses
monotonicity on `[0, T]` from continuity on `[0, T]` and derivatives in `(0, T)`; the dissipation
inequality is derived at interior times, where the slope filter is nontrivial.

Not covered: existence and regularity of Cahn–Hilliard solutions (hypotheses); other potentials and
mobilities; Kohn–Otto's constants (ours are explicit and not optimised).

Catalogue id: MK-15. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set Filter
open scoped Topology

noncomputable section

namespace Coelestis.Microstructure

local instance haarSpace_kohnOttoTorusFiniteTime :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance haarIsAddHaar_kohnOttoTorusFiniteTime :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance haarIsProb_kohnOttoTorusFiniteTime :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### Scalar ODE lemma with derivatives within `[0, T]` -/

/-- The integrated squared-energy cube bound of MK-25 with derivatives within `[0, T]` (one-sided
at the endpoints) and the dissipation inequality on `(0, T)`. -/
theorem kohnOtto_integrated_energy_cube_Icc {T : ℝ} (hT : 0 ≤ T)
    (E L A e l : ℝ → ℝ)
    (hE : ∀ t ∈ Icc 0 T, 0 < E t)
    (hinterp : ∀ t ∈ Icc 0 T, 1 ≤ E t * L t)
    (hdiss : ∀ t ∈ Ioo 0 T, l t ^ 2 ≤ -e t)
    (hEd : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (e t) (Icc 0 T) t)
    (hLd : ∀ t ∈ Icc 0 T, HasDerivWithinAt L (l t) (Icc 0 T) t)
    (hAd : ∀ t ∈ Icc 0 T, HasDerivWithinAt A (E t ^ 2) (Icc 0 T) t)
    (hA₀ : A 0 = 0) :
    L 0 ^ 3 + 3 * T / 16 ≤ (A T + L 0) ^ 3 := by
  sorry

/-- The long-time scalar estimate of MK-25 in terms of `∫₀ᵀ E²`, with derivatives within `[0, T]`
(one-sided at the endpoints), the dissipation inequality on `(0, T)` and no hypothesis on `E`
outside `[0, T]`. -/
theorem kohnOtto_time_integral_sq_Icc {T : ℝ} (hT : 0 ≤ T)
    (E L e l : ℝ → ℝ)
    (hE : ∀ t ∈ Icc 0 T, 0 < E t)
    (hinterp : ∀ t ∈ Icc 0 T, 1 ≤ E t * L t)
    (hdiss : ∀ t ∈ Ioo 0 T, l t ^ 2 ≤ -e t)
    (hEd : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (e t) (Icc 0 T) t)
    (hLd : ∀ t ∈ Icc 0 T, HasDerivWithinAt L (l t) (Icc 0 T) t)
    (hlong : 128 * L 0 ^ 3 ≤ 3 * T) :
    3 * T / 128 ≤ (∫ t in (0 : ℝ)..T, E t ^ 2) ^ 3 := by
  sorry

/-! ### Abstract coarsening bounds with derivatives within `[0, T]` -/

variable {d : Type} [Fintype d]

/-- **Kohn–Otto coarsening bound** (mean zero) on `[0, T]`: as `chTorus_coarsening`, with the
derivatives of `E` and `L` taken within `[0, T]` (one-sided at the endpoints) and no hypothesis
on `E` outside `[0, T]`. -/
theorem chTorus_coarsening_Icc [Nonempty d] {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (u : ℝ → UnitAddTorus d → ℝ) (γ : ℝ → UnitAddTorus d → d → ℝ) (e l : ℝ → ℝ)
    (hu : ∀ t ∈ Icc 0 T, Continuous (u t)) (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t))
    (hGrad : ∀ t ∈ Icc 0 T, ∀ x v : d → ℝ,
      HasDerivAt (fun s : ℝ => u t (torusProj (x + s • v))) (∑ j, γ t (torusProj x) j * v j) 0)
    (hMean : ∀ t ∈ Icc 0 T, ∫ y, u t y = 0)
    (hEd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun t => chTorusEnergy ε (u t) (γ t)) (e t) (Icc 0 T) t)
    (hLd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun t => torusHMinusOneNorm (u t)) (l t) (Icc 0 T) t)
    (hDiss : ∀ t ∈ Icc 0 T, l t ^ 2 ≤ -e t)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ 1 / 48)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  sorry

/-- **Kohn–Otto coarsening bound for a general mean** `m ∈ (-1, 1)` on `[0, T]`: as
`chTorus_coarsening_mean`, with derivatives within `[0, T]` and no hypothesis on `E` outside
`[0, T]`. -/
theorem chTorus_coarsening_mean_Icc [Nonempty d] {ε m T : ℝ} (hε : 0 < ε) (hm : |m| < 1)
    (hT : 0 ≤ T)
    (u : ℝ → UnitAddTorus d → ℝ) (γ : ℝ → UnitAddTorus d → d → ℝ) (e l : ℝ → ℝ)
    (hu : ∀ t ∈ Icc 0 T, Continuous (u t)) (hγ : ∀ t ∈ Icc 0 T, Continuous (γ t))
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
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  sorry

/-! ### Cahn–Hilliard flow on `[0, T]` -/

variable [DecidableEq d]

/-- **Energy dissipation identity on `[0, T]`** for smooth Cahn–Hilliard solutions on the torus:
`dE/dt = -‖∂ₜu‖²_{Ḣ⁻¹}` as a derivative within `[0, T]` (one-sided at the endpoints), with all
hypotheses on the solution required only for `t ∈ [0, T]`. -/
theorem chTorusEnergy_hasDerivWithinAt_cahnHilliard_Icc (ε T : ℝ) (u w μ : ℝ → UnitAddTorus d → ℝ)
    (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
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
      (Icc 0 T) t := by
  sorry

/-- **Mass conservation on `[0, T]`** for smooth Cahn–Hilliard solutions on the torus. -/
theorem chTorus_mean_conserved_Icc (T : ℝ) (u w : ℝ → UnitAddTorus d → ℝ)
    (ζ M : ℝ → UnitAddTorus d → d → ℝ)
    (hu : ContinuousOn (fun p : ℝ × UnitAddTorus d => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw : ContinuousOn (fun p : ℝ × UnitAddTorus d => w p.1 p.2) (Icc 0 T ×ˢ univ))
    (hζ : ∀ t ∈ Icc 0 T, Continuous (ζ t)) (hM : ∀ t ∈ Icc 0 T, Continuous (M t))
    (hTime : ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => u s y) (w t y) (Icc 0 T) t)
    (hDivMu : ∀ t ∈ Icc 0 T, ∀ j, TorusPartial (fun y => ζ t y j) (fun y => M t y j) j)
    (hCH : ∀ t ∈ Icc 0 T, ∀ y, w t y = ∑ j, M t y j) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ y, u t y = ∫ y, u 0 y := by
  sorry

omit [DecidableEq d] in
/-- On `[0, T]`, the pointwise time derivative of a jointly continuous path is its velocity in the
`Ḣ⁻¹` sense, along the slope filter within `[0, T]`. -/
theorem torusHMinusOneNorm_slope_tendsto_Icc (T : ℝ) (u w : ℝ → UnitAddTorus d → ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 T)
    (hu : ContinuousOn (fun p : ℝ × UnitAddTorus d => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw : ContinuousOn (fun p : ℝ × UnitAddTorus d => w p.1 p.2) (Icc 0 T ×ˢ univ))
    (hTime : ∀ t ∈ Icc 0 T, ∀ y, HasDerivWithinAt (fun s => u s y) (w t y) (Icc 0 T) t) :
    Tendsto (fun s => torusHMinusOneNorm (fun y => (u s y - u t y) / (s - t) - w t y))
      (𝓝[Icc 0 T \ {t}] t) (𝓝 0) := by
  sorry

omit [DecidableEq d] in
/-- **Derivative of the `Ḣ⁻¹` length within a set** `S`, along a path with `Ḣ⁻¹` velocity within
`S`, where the length is nonzero: `⟨u(t), v(t)⟩_{Ḣ⁻¹} / ‖u(t)‖_{Ḣ⁻¹}`. -/
theorem torusHMinusOneNorm_hasDerivWithinAt (u v : ℝ → UnitAddTorus d → ℝ) (S : Set ℝ) {t : ℝ}
    (hu : ∀ s ∈ S, Continuous (u s)) (ht : t ∈ S) (hv : Continuous (v t))
    (hVel : Tendsto (fun s => torusHMinusOneNorm (fun y => (u s y - u t y) / (s - t) - v t y))
      (𝓝[S \ {t}] t) (𝓝 0))
    (hpos : torusHMinusOneNorm (u t) ≠ 0) :
    HasDerivWithinAt (fun s => torusHMinusOneNorm (u s))
      (torusHMinusOneInner (u t) (v t) / torusHMinusOneNorm (u t)) S t := by
  sorry

omit [DecidableEq d] in
/-- The derivative within `S` of the `Ḣ⁻¹` length is bounded by the `Ḣ⁻¹` norm of the velocity,
where the slope filter `𝓝[S \ {t}] t` is nontrivial. -/
theorem torusHMinusOneNorm_derivWithin_le (u v : ℝ → UnitAddTorus d → ℝ) (S : Set ℝ) {t l : ℝ}
    (hu : ∀ s ∈ S, Continuous (u s)) (ht : t ∈ S) (hv : Continuous (v t))
    (hVel : Tendsto (fun s => torusHMinusOneNorm (fun y => (u s y - u t y) / (s - t) - v t y))
      (𝓝[S \ {t}] t) (𝓝 0))
    (hne : (𝓝[S \ {t}] t).NeBot)
    (hL : HasDerivWithinAt (fun s => torusHMinusOneNorm (u s)) l S t) :
    |l| ≤ torusHMinusOneNorm (v t) := by
  sorry

/-- **Kohn–Otto coarsening bound for smooth Cahn–Hilliard solutions on `[0, T]`** (zero initial
mean) on the `d`-torus. Every hypothesis on the solution is required only for `t ∈ [0, T]`; the
time derivative is taken within `[0, T]` (one-sided at the endpoints). The dissipation identity,
conservation of the mean, the `Ḣ⁻¹` velocity, the differentiability of `L(t)` and the dissipation
inequality are derived. -/
theorem chTorus_coarsening_cahnHilliard_Icc [Nonempty d] {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (u w μ : ℝ → UnitAddTorus d → ℝ) (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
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
    (hCH : ∀ t ∈ Icc 0 T, ∀ y, w t y = ∑ j, M t y j)
    (hMean : ∫ y, u 0 y = 0)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ 1 / 48)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε / (84 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  sorry

/-- **Kohn–Otto coarsening bound for smooth Cahn–Hilliard solutions of mean** `m ∈ (-1, 1)` **on
`[0, T]`** on the `d`-torus. Every hypothesis on the solution is required only for `t ∈ [0, T]`;
the time derivative is taken within `[0, T]` (one-sided at the endpoints). -/
theorem chTorus_coarsening_cahnHilliard_mean_Icc [Nonempty d] {ε m T : ℝ}
    (hε : 0 < ε) (hm : |m| < 1) (hT : 0 ≤ T)
    (u w μ : ℝ → UnitAddTorus d → ℝ) (γ H ζ M : ℝ → UnitAddTorus d → d → ℝ)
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
    (hCH : ∀ t ∈ Icc 0 T, ∀ y, w t y = ∑ j, M t y j)
    (hMean : ∫ y, u 0 y = m)
    (hSmall : chTorusEnergy ε (u 0) (γ 0) ≤ (1 - |m|) ^ 3 / 208)
    (hLong : 128 * torusHMinusOneNorm (u 0) ^ 3 ≤
      3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) * T) :
    3 * (ε * (1 - |m|) ^ 2 / (374 * (Fintype.card d : ℝ) ^ 2)) ^ 4 * T / 128 ≤
      (∫ t in (0 : ℝ)..T, chTorusEnergy ε (u t) (γ t) ^ 2) ^ 3 := by
  sorry

end Coelestis.Microstructure
