import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# PT-14 · Scheil equation for nonequilibrium solidification (proof)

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
  have hpos : 0 < 1 - f := sub_pos.mpr hf
  have h := (((hasDerivAt_id f).const_sub 1).rpow_const (p := k - 1)
    (Or.inl hpos.ne')).const_mul C₀
  refine h.congr_deriv ?_
  simp only [scheilLiquid, id]
  rw [rpow_sub_one hpos.ne' (k - 1)]
  field_simp
  ring

/-- Existence: `C₀ (1 − f)^(k − 1)` is a solution of the Scheil model. -/
theorem scheilLiquid_isScheilSolution (C₀ k : ℝ) :
    IsScheilSolution k C₀ (scheilLiquid C₀ k) :=
  { initial := by simp [scheilLiquid]
    continuousOn := fun f hf =>
      (hasDerivAt_scheilLiquid C₀ k hf.2).continuousAt.continuousWithinAt
    differentiableAt := fun f hf => (hasDerivAt_scheilLiquid C₀ k hf.2).differentiableAt
    balance := fun f hf => by
      have hpos : 0 < 1 - f := sub_pos.mpr hf.2
      rw [(hasDerivAt_scheilLiquid C₀ k hf.2).deriv]
      field_simp }

/-- Uniqueness: every solution of the Scheil model equals `C₀ (1 − f)^(k − 1)` on `[0, 1)`. -/
theorem eq_scheilLiquid_of_isScheilSolution {k C₀ : ℝ} {Cl : ℝ → ℝ}
    (hSol : IsScheilSolution k C₀ Cl) {f : ℝ} (hf : f ∈ Ico (0 : ℝ) 1) :
    Cl f = scheilLiquid C₀ k f := by
  -- `g(x) = C_l(x) (1 − x)^(1 − k)` is constant on `[0, 1)`.
  set g : ℝ → ℝ := fun x => Cl x * (1 - x) ^ (1 - k) with hg
  have hgDeriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 x := by
    intro x hx
    have hpos : 0 < 1 - x := sub_pos.mpr hx.2
    have hCl := (hSol.differentiableAt x hx).hasDerivAt
    have hpow := ((hasDerivAt_id x).const_sub 1).rpow_const (p := 1 - k) (Or.inl hpos.ne')
    have h := hCl.mul hpow
    refine h.congr_deriv ?_
    have hbal := hSol.balance x hx
    simp only [id]
    rw [show (1 - k - 1) = -k by ring]
    have h1 : (1 - x) ^ (1 - k) = (1 - x) * (1 - x) ^ (-k) := by
      rw [show 1 - k = 1 + -k by ring, rpow_add hpos, rpow_one]
    rw [h1]
    linear_combination (-(1 - x) ^ (-k)) * hbal
  have hgCont : ContinuousOn g (Ico 0 1) := by
    refine hSol.continuousOn.mul ?_
    refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) ?_
    intro x hx
    exact Or.inl (sub_pos.mpr hx.2).ne'
  have hconst : g f = g 0 := by
    rcases eq_or_lt_of_le hf.1 with h0 | h0
    · rw [← h0]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ => (0 : ℝ)) h0
        (hgCont.mono (Icc_subset_Ico_right hf.2))
        (fun x hx => hgDeriv x ⟨hx.1, hx.2.trans hf.2⟩)
      have hne : f - 0 ≠ 0 := by linarith
      field_simp at hslope
      linarith
  have hpos : 0 < 1 - f := sub_pos.mpr hf.2
  have hg0 : g 0 = C₀ := by simp [hg, hSol.initial]
  have hgf : Cl f * (1 - f) ^ (1 - k) = C₀ := by rw [← hg0, ← hconst]
  have hmul : (1 - f) ^ (1 - k) * (1 - f) ^ (k - 1) = 1 := by
    rw [← rpow_add hpos]; simp
  unfold scheilLiquid
  rw [← hgf, mul_assoc, hmul, mul_one]

/-- **Scheil equation.** For any solution of the Scheil model, the solid forming at solid
fraction `f ∈ [0, 1)` has composition `C_s = k C_l(f) = k C₀ (1 − f)^(k − 1)`. -/
theorem solid_eq_scheil_of_isScheilSolution {k C₀ : ℝ} {Cl : ℝ → ℝ}
    (hSol : IsScheilSolution k C₀ Cl) {f : ℝ} (hf : f ∈ Ico (0 : ℝ) 1) :
    k * Cl f = scheilSolid C₀ k f := by
  rw [eq_scheilLiquid_of_isScheilSolution hSol hf, scheilLiquid, scheilSolid, mul_assoc]

/-- Solute conservation: for a solution of the Scheil model, the solute in the solid formed up
to `f` plus the solute in the remaining liquid equals the nominal composition,
`∫₀^f k C_l + (1 − f) C_l(f) = C₀` for `f ∈ [0, 1)`. -/
theorem integral_solid_add_liquid_eq {k C₀ : ℝ} {Cl : ℝ → ℝ}
    (hSol : IsScheilSolution k C₀ Cl) {f : ℝ} (hf : f ∈ Ico (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..f, k * Cl x) + (1 - f) * Cl f = C₀ := by
  have hsub : uIcc 0 f ⊆ Ico (0 : ℝ) 1 := by
    rw [uIcc_of_le hf.1]; exact Icc_subset_Ico_right hf.2
  have hcongr : (∫ x in (0 : ℝ)..f, k * Cl x) = ∫ x in (0 : ℝ)..f, scheilSolid C₀ k x :=
    integral_congr fun x hx => solid_eq_scheil_of_isScheilSolution hSol (hsub hx)
  -- antiderivative `−C₀ (1 − x)^k` of `k C₀ (1 − x)^(k − 1)`
  have hderiv : ∀ x ∈ uIcc 0 f,
      HasDerivAt (fun y => -(C₀ * (1 - y) ^ k)) (scheilSolid C₀ k x) x := by
    intro x hx
    have hpos : 0 < 1 - x := sub_pos.mpr (hsub hx).2
    have h := ((((hasDerivAt_id x).const_sub 1).rpow_const (p := k)
      (Or.inl hpos.ne')).const_mul C₀).neg
    refine h.congr_deriv ?_
    simp only [scheilSolid, id]
    ring
  have hcont : ContinuousOn (scheilSolid C₀ k) (uIcc 0 f) := by
    intro x hx
    have hpos : 0 < 1 - x := sub_pos.mpr (hsub hx).2
    have : ContinuousAt (fun y => (1 - y) ^ (k - 1)) x :=
      ContinuousAt.rpow_const (continuousAt_const.sub continuousAt_id) (Or.inl hpos.ne')
    exact (continuousAt_const.mul this).continuousWithinAt
  rw [hcongr, integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable),
    eq_scheilLiquid_of_isScheilSolution hSol hf]
  have hpos : 0 < 1 - f := sub_pos.mpr hf.2
  have hk : (1 - f) ^ k = (1 - f) * (1 - f) ^ (k - 1) := by
    rw [rpow_sub_one hpos.ne']; field_simp
  simp only [scheilLiquid, sub_zero, one_rpow]
  rw [hk]
  ring

/-- For `k < 1` and `C₀ > 0` the Scheil liquid composition diverges as `f → 1⁻`:
the last liquid becomes arbitrarily enriched in the idealised model. -/
theorem tendsto_scheilLiquid_atTop {C₀ k : ℝ} (hC₀ : 0 < C₀) (hk : k < 1) :
    Tendsto (scheilLiquid C₀ k) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun f : ℝ => 1 - f) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun f : ℝ => 1 - f) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with f hf
      exact sub_pos.mpr (mem_Iio.mp hf)
  have h2 := (tendsto_rpow_neg_nhdsGT_zero (y := k - 1) (by linarith)).comp h1
  exact h2.const_mul_atTop hC₀

end Coelestis.PhaseTransformations
