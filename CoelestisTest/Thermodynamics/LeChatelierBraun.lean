import Coelestis.Thermodynamics.LeChatelierBraun
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the Le Chatelier–Braun module (TH-??)

**Witness.** Dissociation `A ⇌ 2B` from one mole of `A`, pressure in units of `p°`. For an
ideal-gas mixture the equilibrium extent satisfies `ξ*² = K / (K + 4p)`. The test uses the
illustrative constant `K(T) = 4T` (increasing in `T`, so the reaction is endothermic), which gives
`ξ*(T, p) = √(T / (T + p))` (`witnessExtent`).

The Gibbs function is the cubic `G(ξ, T, p) = ξ³ (T + p) − 3Tξ` (`witnessGibbs`). Its
`Δ_rG = 3(ξ² (T + p) − T) = (3/4)((K + 4p) ξ² − K)` is the ideal-gas mass-action condition with
denominators cleared: it has the same equilibrium branch and, for `0 < ξ < 1`, the same sign as
the ideal-gas `RT ln(Q/K)`, but it is a polynomial surrogate, not the ideal-gas Gibbs energy with
logarithmic mixing terms.

**Known answers at `(T, p) = (1, 3)`.** `ξ* = 1/2`; `G_ξξ = 6ξ(T + p) = 12`,
`Δ_rS = 3 − 3ξ² = 9/4`, `Δ_rV = 3ξ² = 3/4`; the theorems then give
`∂ξ*/∂T = 3/16` and `∂ξ*/∂p = −1/16`, which agree with differentiating `√(T/(T+p))` by hand.
No experimental data are used.

Catalogue id: TH-?? (proposed extension of TH-33; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.Thermodynamics.LeChatelierBraunTest

open Coelestis.Thermodynamics

/-- Cubic Gibbs function `G(ξ, T, p) = ξ³ (T + p) − 3Tξ` on states `(ξ, T, p)`. -/
private def witnessGibbs (y : ℝ × ℝ × ℝ) : ℝ :=
  y.1 * y.1 * y.1 * (y.2.1 + y.2.2) - 3 * y.2.1 * y.1

/-- Its reaction Gibbs energy `3ξ² (T + p) − 3T`, as a polynomial on states. -/
private def witnessReactionGibbs (y : ℝ × ℝ × ℝ) : ℝ :=
  3 * y.1 * y.1 * (y.2.1 + y.2.2) - 3 * y.2.1

/-- Equilibrium extent of `A ⇌ 2B` with `K(T) = 4T`: `ξ*(T, p) = √(T / (T + p))`. -/
private noncomputable def witnessExtent (T p : ℝ) : ℝ :=
  Real.sqrt (T / (T + p))

private theorem witnessGibbs_contDiff : ContDiff ℝ 2 witnessGibbs := by
  unfold witnessGibbs
  fun_prop

private theorem witnessReactionGibbs_differentiable : Differentiable ℝ witnessReactionGibbs := by
  unfold witnessReactionGibbs
  fun_prop

private theorem fderiv_apply_of_curve {f : ℝ × ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ × ℝ}
    {v : ℝ × ℝ × ℝ} {s d : ℝ} (hf : DifferentiableAt ℝ f (γ s)) (hγ : HasDerivAt γ v s)
    (hd : HasDerivAt (f ∘ γ) d s) : fderiv ℝ f (γ s) v = d :=
  (HasFDerivAt.comp_hasDerivAt (x := s) hf.hasFDerivAt hγ).unique hd

/-- Known answer: `Δ_rG = 3ξ² (T + p) − 3T` at every state. -/
private theorem witness_reactionGibbs (ξ T p : ℝ) :
    extentReactionGibbs witnessGibbs (ξ, T, p) = witnessReactionGibbs (ξ, T, p) := by
  have h0 := HasDerivAt.sub
    (HasDerivAt.mul_const
      (HasDerivAt.mul (HasDerivAt.mul (hasDerivAt_id' ξ) (hasDerivAt_id' ξ))
        (hasDerivAt_id' ξ)) (T + p))
    (HasDerivAt.const_mul (3 * T) (hasDerivAt_id' ξ))
  simp only [Pi.mul_apply] at h0
  have hd : HasDerivAt (fun ξ' : ℝ => ξ' * ξ' * ξ' * (T + p) - 3 * T * ξ')
      (3 * ξ * ξ * (T + p) - 3 * T) ξ :=
    HasDerivAt.congr_deriv h0 (by ring)
  exact fderiv_apply_of_curve (γ := fun ξ' => (ξ', T, p)) (s := ξ)
    (witnessGibbs_contDiff.differentiable (by norm_num) _)
    ((hasDerivAt_id' ξ).prodMk ((hasDerivAt_const ξ T).prodMk (hasDerivAt_const ξ p))) hd

private theorem witness_reactionGibbs_eq : extentReactionGibbs witnessGibbs = witnessReactionGibbs := by
  funext y
  obtain ⟨ξ, T, p⟩ := y
  exact witness_reactionGibbs ξ T p

/-- Known answer: `G_ξξ = 6ξ (T + p)`. -/
private theorem witness_gibbsCurvature (ξ T p : ℝ) :
    extentGibbsCurvature witnessGibbs (ξ, T, p) = 6 * ξ * (T + p) := by
  unfold extentGibbsCurvature
  rw [witness_reactionGibbs_eq]
  have h0 := HasDerivAt.sub
    (HasDerivAt.mul_const
      (HasDerivAt.mul (HasDerivAt.const_mul 3 (hasDerivAt_id' ξ)) (hasDerivAt_id' ξ)) (T + p))
    (hasDerivAt_const ξ (3 * T))
  have hd : HasDerivAt (fun ξ' : ℝ => 3 * ξ' * ξ' * (T + p) - 3 * T) (6 * ξ * (T + p)) ξ :=
    HasDerivAt.congr_deriv h0 (by ring)
  exact fderiv_apply_of_curve (γ := fun ξ' => (ξ', T, p)) (s := ξ)
    (witnessReactionGibbs_differentiable _)
    ((hasDerivAt_id' ξ).prodMk ((hasDerivAt_const ξ T).prodMk (hasDerivAt_const ξ p))) hd

/-- Known answer: `Δ_rS = −G_ξT = 3 − 3ξ²`. -/
private theorem witness_reactionEntropy (ξ T p : ℝ) :
    extentReactionEntropy witnessGibbs (ξ, T, p) = 3 - 3 * ξ * ξ := by
  unfold extentReactionEntropy
  rw [witness_reactionGibbs_eq]
  have h0 := HasDerivAt.sub
    (HasDerivAt.const_mul (3 * ξ * ξ) (HasDerivAt.add (hasDerivAt_id' T) (hasDerivAt_const T p)))
    (HasDerivAt.const_mul 3 (hasDerivAt_id' T))
  have hd : HasDerivAt (fun T' : ℝ => 3 * ξ * ξ * (T' + p) - 3 * T') (3 * ξ * ξ - 3) T :=
    HasDerivAt.congr_deriv h0 (by ring)
  have hPartial : fderiv ℝ witnessReactionGibbs (ξ, T, p) (0, 1, 0) = 3 * ξ * ξ - 3 :=
    fderiv_apply_of_curve (γ := fun T' => (ξ, T', p)) (s := T)
      (witnessReactionGibbs_differentiable _)
      ((hasDerivAt_const T ξ).prodMk ((hasDerivAt_id' T).prodMk (hasDerivAt_const T p))) hd
  rw [hPartial]
  ring

/-- Known answer: `Δ_rV = G_ξp = 3ξ²`. -/
private theorem witness_reactionVolume (ξ T p : ℝ) :
    extentReactionVolume witnessGibbs (ξ, T, p) = 3 * ξ * ξ := by
  unfold extentReactionVolume
  rw [witness_reactionGibbs_eq]
  have h0 := HasDerivAt.sub
    (HasDerivAt.const_mul (3 * ξ * ξ) (HasDerivAt.add (hasDerivAt_const p T) (hasDerivAt_id' p)))
    (hasDerivAt_const p (3 * T))
  have hd : HasDerivAt (fun p' : ℝ => 3 * ξ * ξ * (T + p') - 3 * T) (3 * ξ * ξ) p :=
    HasDerivAt.congr_deriv h0 (by ring)
  exact fderiv_apply_of_curve (γ := fun p' => (ξ, T, p')) (s := p)
    (witnessReactionGibbs_differentiable _)
    ((hasDerivAt_const p ξ).prodMk ((hasDerivAt_const p T).prodMk (hasDerivAt_id' p))) hd

/-- Known answer: `ξ*(1, 3) = √(1/4) = 1/2`. -/
private theorem witnessExtent_one_three : witnessExtent 1 3 = 1 / 2 := by
  unfold witnessExtent
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-- The branch satisfies `Δ_rG = 0` for all `T' > 0` at `p = 3`. -/
private theorem witness_equilibrium_temperature :
    ∀ᶠ T' in 𝓝 (1 : ℝ), extentReactionGibbs witnessGibbs (witnessExtent T' 3, T', 3) = 0 := by
  filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with T' hT'
  have hDen : T' + 3 ≠ 0 := (show (0 : ℝ) < T' + 3 by linarith).ne'
  have hSq : witnessExtent T' 3 * witnessExtent T' 3 = T' / (T' + 3) :=
    Real.mul_self_sqrt (div_nonneg hT'.le (by linarith))
  have hCancel : T' / (T' + 3) * (T' + 3) = T' := div_mul_cancel₀ T' hDen
  rw [witness_reactionGibbs]
  show 3 * witnessExtent T' 3 * witnessExtent T' 3 * (T' + 3) - 3 * T' = 0
  linear_combination 3 * (T' + 3) * hSq + 3 * hCancel

/-- The branch satisfies `Δ_rG = 0` for all `p' > 0` at `T = 1`. -/
private theorem witness_equilibrium_pressure :
    ∀ᶠ p' in 𝓝 (3 : ℝ), extentReactionGibbs witnessGibbs (witnessExtent 1 p', 1, p') = 0 := by
  filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 3 by norm_num)] with p' hp'
  have hDen : 1 + p' ≠ 0 := (show (0 : ℝ) < 1 + p' by linarith).ne'
  have hSq : witnessExtent 1 p' * witnessExtent 1 p' = 1 / (1 + p') :=
    Real.mul_self_sqrt (div_nonneg zero_le_one (by linarith))
  have hCancel : 1 / (1 + p') * (1 + p') = 1 := div_mul_cancel₀ 1 hDen
  rw [witness_reactionGibbs]
  show 3 * witnessExtent 1 p' * witnessExtent 1 p' * (1 + p') - 3 * 1 = 0
  linear_combination 3 * (1 + p') * hSq + 3 * hCancel

private theorem witness_branch_temperature :
    ∃ d : ℝ, HasDerivAt (fun T => witnessExtent T 3) d 1 :=
  ⟨_, ((hasDerivAt_id' (1 : ℝ)).fun_div ((hasDerivAt_id' (1 : ℝ)).add_const 3)
    (by norm_num)).sqrt (by norm_num)⟩

private theorem witness_branch_pressure :
    ∃ d : ℝ, HasDerivAt (fun p => witnessExtent 1 p) d 3 :=
  ⟨_, ((hasDerivAt_const (3 : ℝ) (1 : ℝ)).fun_div ((hasDerivAt_id' (3 : ℝ)).const_add 1)
    (by norm_num)).sqrt (by norm_num)⟩

private theorem witness_convex : 0 < extentGibbsCurvature witnessGibbs (witnessExtent 1 3, 1, 3) := by
  rw [witness_gibbsCurvature, witnessExtent_one_three]
  norm_num

/-- Non-vacuity and known answer in temperature: `∂ξ*/∂T = 3/16` at `(1, 3)`. -/
private theorem witness_extent_deriv_temperature :
    deriv (fun T => witnessExtent T 3) 1 = 3 / 16 := by
  obtain ⟨d, hd⟩ := witness_branch_temperature
  rw [hd.deriv, leChatelier_extent_deriv_temperature (ξs := witnessExtent) (T := 1) (p := 3)
    witnessGibbs_contDiff.contDiffAt hd witness_equilibrium_temperature witness_convex,
    witnessExtent_one_three, witness_reactionEntropy, witness_gibbsCurvature]
  norm_num

/-- Non-vacuity and known answer in pressure: `∂ξ*/∂p = −1/16` at `(1, 3)`. -/
private theorem witness_extent_deriv_pressure :
    deriv (fun p => witnessExtent 1 p) 3 = -1 / 16 := by
  obtain ⟨d, hd⟩ := witness_branch_pressure
  rw [hd.deriv, leChatelier_extent_deriv_pressure (ξs := witnessExtent) (T := 1) (p := 3)
    witnessGibbs_contDiff.contDiffAt hd witness_equilibrium_pressure witness_convex,
    witnessExtent_one_three, witness_reactionVolume, witness_gibbsCurvature]
  norm_num

/-- Non-vacuity of the sign statements: the endothermic witness has `Δ_rH = 9/4 > 0` and its
extent increases with `T`; `Δ_rV = 3/4 > 0` and its extent decreases with `p`. -/
example : SignType.sign (deriv (fun T => witnessExtent T 3) 1) =
    SignType.sign (extentReactionEnthalpy witnessGibbs (witnessExtent 1 3, 1, 3)) := by
  obtain ⟨d, hd⟩ := witness_branch_temperature
  rw [hd.deriv]
  exact leChatelier_sign_extent_deriv_temperature (ξs := witnessExtent) (T := 1) (p := 3)
    one_pos witnessGibbs_contDiff.contDiffAt hd witness_equilibrium_temperature witness_convex

example : SignType.sign (deriv (fun p => witnessExtent 1 p) 3) =
    -SignType.sign (extentReactionVolume witnessGibbs (witnessExtent 1 3, 1, 3)) := by
  obtain ⟨d, hd⟩ := witness_branch_pressure
  rw [hd.deriv]
  exact leChatelier_sign_extent_deriv_pressure (ξs := witnessExtent) (T := 1) (p := 3)
    witnessGibbs_contDiff.contDiffAt hd witness_equilibrium_pressure witness_convex

end Coelestis.Thermodynamics.LeChatelierBraunTest
