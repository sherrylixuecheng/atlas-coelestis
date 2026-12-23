import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Basic.Sign.Basic

/-!
# TH-48 · Le Chatelier–Braun shift of one chemical equilibrium (TH-??)

**Theory.** For a single reaction with extent `ξ` in a closed system at temperature `T` and
pressure `p`, the equilibrium extent `ξ*(T, p)` moves towards the side that absorbs heat when
`T` rises and towards the side of smaller volume when `p` rises:
`∂ξ*/∂T = Δ_rS / G_ξξ = Δ_rH / (T G_ξξ)` and `∂ξ*/∂p = −Δ_rV / G_ξξ`, so for `T > 0` and
`G_ξξ > 0` the sign of `∂ξ*/∂T` is the sign of `Δ_rH`, and the sign of `∂ξ*/∂p` is minus the
sign of `Δ_rV`.

**Setting and assumptions.**
* The Gibbs energy is a function `G : ℝ × ℝ × ℝ → ℝ` of the state `(ξ, T, p)`, `C²` at the
  equilibrium state (`hSmooth : ContDiffAt ℝ 2 G (ξ*, T, p)`).
* Partial derivatives are Mathlib Fréchet derivatives applied to coordinate vectors:
  `Δ_rG := G_ξ = fderiv ℝ G x (1, 0, 0)` (`extentReactionGibbs`), `G_ξξ` (`extentGibbsCurvature`),
  `Δ_rS := −G_ξT` (`extentReactionEntropy`), `Δ_rV := G_ξp` (`extentReactionVolume`) and
  `Δ_rH := Δ_rG + T Δ_rS` (`extentReactionEnthalpy`), all derivatives of `Δ_rG` along
  `(1, 0, 0)`, `(0, 1, 0)` and `(0, 0, 1)`.
* The equilibrium branch is a function `ξs : ℝ → ℝ → ℝ` (`ξs T p = ξ*(T, p)`). Its partial
  derivative in `T` (resp. `p`) is a hypothesis `HasDerivAt` along the coordinate line with the
  other variable held fixed, and the equilibrium condition `Δ_rG(ξ*(T', p), T', p) = 0` is
  assumed for all `T'` near `T` (resp. all `p'` near `p`).
* Strict convexity in the extent at the equilibrium state, `0 < G_ξξ` (`hConvex`).

**Version.** Extent of one reaction with a differentiable equilibrium branch that is *assumed*
(chain rule only, no implicit function theorem). Readable form: `G` on `ℝ × ℝ × ℝ` with
`ContDiffAt`, partials as `fderiv` on coordinate vectors, and the branch through one-variable
`HasDerivAt` along curves `T' ↦ (ξ*(T', p), T', p)` and `p' ↦ (ξ*(T, p'), T, p')`.

**Proof sketch.** Along the curve `T' ↦ (ξ*(T', p), T', p)` the function `Δ_rG` vanishes near
`T`, so its derivative is zero; by the chain rule it equals `dξ · G_ξξ + G_ξT`, giving
`dξ = Δ_rS / G_ξξ`. On the branch `Δ_rG = 0`, so `Δ_rH = T Δ_rS`. The pressure case is
identical with `G_ξp = Δ_rV`. The signs follow from `T G_ξξ > 0`.

**Not covered.** Samuelson's general form (responses of conjugate variables, positivity of the
full Hessian); several simultaneous reactions; existence and differentiability of the branch
from the implicit function theorem; derivation of `G` from an ideal or real mixture (the
composition-level Gibbs function of TH-33 is not connected here); the van 't Hoff equation for
`K(T)` (TH-18).

Catalogue id: TH-?? (proposed extension of TH-33; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.Thermodynamics

/-- Reaction Gibbs energy `Δ_rG = ∂G/∂ξ` at the state `x = (ξ, T, p)`. -/
noncomputable def extentReactionGibbs (G : ℝ × ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ G x (1, 0, 0)

/-- Curvature of the Gibbs energy in the extent, `G_ξξ = ∂Δ_rG/∂ξ`. -/
noncomputable def extentGibbsCurvature (G : ℝ × ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ (extentReactionGibbs G) x (1, 0, 0)

/-- Reaction entropy `Δ_rS = −G_ξT = −∂Δ_rG/∂T`. -/
noncomputable def extentReactionEntropy (G : ℝ × ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  -fderiv ℝ (extentReactionGibbs G) x (0, 1, 0)

/-- Reaction volume `Δ_rV = G_ξp = ∂Δ_rG/∂p`. -/
noncomputable def extentReactionVolume (G : ℝ × ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ (extentReactionGibbs G) x (0, 0, 1)

/-- Reaction enthalpy `Δ_rH = Δ_rG + T Δ_rS` at the state `x = (ξ, T, p)`. -/
noncomputable def extentReactionEnthalpy (G : ℝ × ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  extentReactionGibbs G x + x.2.1 * extentReactionEntropy G x

private theorem differentiableAt_extentReactionGibbs {G : ℝ × ℝ × ℝ → ℝ} {x : ℝ × ℝ × ℝ}
    (hSmooth : ContDiffAt ℝ 2 G x) : DifferentiableAt ℝ (extentReactionGibbs G) x := by
  have hFDeriv : ContDiffAt ℝ 1 (fderiv ℝ G) x :=
    hSmooth.fderiv_right (m := 1) (by norm_num)
  have hApply : ContDiffAt ℝ 1 (fun y => fderiv ℝ G y ((1, 0, 0) : ℝ × ℝ × ℝ)) x :=
    hFDeriv.clm_apply contDiffAt_const
  exact hApply.differentiableAt one_ne_zero

/-- Along a curve on which `Δ_rG` vanishes near `s`, the derivative of `Δ_rG` in the curve's
velocity is zero. -/
private theorem fderiv_extentReactionGibbs_curve_eq_zero {G : ℝ × ℝ × ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {s : ℝ} (hSmooth : ContDiffAt ℝ 2 G (γ s))
    (hCurve : HasDerivAt γ v s) (hZero : ∀ᶠ s' in 𝓝 s, extentReactionGibbs G (γ s') = 0) :
    fderiv ℝ (extentReactionGibbs G) (γ s) v = 0 := by
  have hComp :
      HasDerivAt (extentReactionGibbs G ∘ γ) (fderiv ℝ (extentReactionGibbs G) (γ s) v) s :=
    HasFDerivAt.comp_hasDerivAt (x := s)
      (differentiableAt_extentReactionGibbs hSmooth).hasFDerivAt hCurve
  have hConst : HasDerivAt (extentReactionGibbs G ∘ γ) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hZero
  exact hComp.unique hConst

private theorem sign_div_of_pos {a c : ℝ} (hc : 0 < c) :
    SignType.sign (a / c) = SignType.sign a := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [sign_neg ha, sign_neg (div_neg_of_neg_of_pos ha hc)]
  · rw [ha, zero_div]
  · rw [sign_pos ha, sign_pos (div_pos ha hc)]

/-- **Temperature response.** On an equilibrium branch, `∂ξ*/∂T = Δ_rS / G_ξξ`. -/
theorem leChatelier_extent_deriv_temperature {G : ℝ × ℝ × ℝ → ℝ} {ξs : ℝ → ℝ → ℝ}
    {T p dξ : ℝ} (hSmooth : ContDiffAt ℝ 2 G (ξs T p, T, p))
    (hBranch : HasDerivAt (fun T' => ξs T' p) dξ T)
    (hEquilibrium : ∀ᶠ T' in 𝓝 T, extentReactionGibbs G (ξs T' p, T', p) = 0)
    (hConvex : 0 < extentGibbsCurvature G (ξs T p, T, p)) :
    dξ = extentReactionEntropy G (ξs T p, T, p) / extentGibbsCurvature G (ξs T p, T, p) := by
  have hCurve : HasDerivAt (fun T' => (ξs T' p, T', p)) ((dξ, 1, 0) : ℝ × ℝ × ℝ) T :=
    hBranch.prodMk ((hasDerivAt_id' T).prodMk (hasDerivAt_const T p))
  have h0 : fderiv ℝ (extentReactionGibbs G) (ξs T p, T, p) ((dξ, 1, 0) : ℝ × ℝ × ℝ) = 0 :=
    fderiv_extentReactionGibbs_curve_eq_zero (γ := fun T' => (ξs T' p, T', p)) (s := T)
      hSmooth hCurve hEquilibrium
  have hv : ((dξ, 1, 0) : ℝ × ℝ × ℝ) =
      dξ • ((1, 0, 0) : ℝ × ℝ × ℝ) + ((0, 1, 0) : ℝ × ℝ × ℝ) := by
    simp
  rw [hv, map_add, map_smul, smul_eq_mul] at h0
  rw [eq_div_iff hConvex.ne']
  unfold extentGibbsCurvature extentReactionEntropy
  linarith

/-- **Temperature response through the enthalpy.** For `T > 0`,
`∂ξ*/∂T = Δ_rH / (T G_ξξ)`. -/
theorem leChatelier_extent_deriv_temperature_enthalpy {G : ℝ × ℝ × ℝ → ℝ}
    {ξs : ℝ → ℝ → ℝ} {T p dξ : ℝ} (hT : 0 < T) (hSmooth : ContDiffAt ℝ 2 G (ξs T p, T, p))
    (hBranch : HasDerivAt (fun T' => ξs T' p) dξ T)
    (hEquilibrium : ∀ᶠ T' in 𝓝 T, extentReactionGibbs G (ξs T' p, T', p) = 0)
    (hConvex : 0 < extentGibbsCurvature G (ξs T p, T, p)) :
    dξ = extentReactionEnthalpy G (ξs T p, T, p) / (T * extentGibbsCurvature G (ξs T p, T, p)) := by
  have hG0 : extentReactionGibbs G (ξs T p, T, p) = 0 := hEquilibrium.self_of_nhds
  have hH : extentReactionEnthalpy G (ξs T p, T, p) =
      T * extentReactionEntropy G (ξs T p, T, p) := by
    show extentReactionGibbs G (ξs T p, T, p) + T * extentReactionEntropy G (ξs T p, T, p) = _
    rw [hG0, zero_add]
  rw [leChatelier_extent_deriv_temperature hSmooth hBranch hEquilibrium hConvex, hH,
    mul_div_mul_left _ _ hT.ne']

/-- **Le Chatelier–Braun in temperature.** For `T > 0` and `G_ξξ > 0`, the equilibrium extent
moves with temperature in the direction of the sign of `Δ_rH`. -/
theorem leChatelier_sign_extent_deriv_temperature {G : ℝ × ℝ × ℝ → ℝ} {ξs : ℝ → ℝ → ℝ}
    {T p dξ : ℝ} (hT : 0 < T) (hSmooth : ContDiffAt ℝ 2 G (ξs T p, T, p))
    (hBranch : HasDerivAt (fun T' => ξs T' p) dξ T)
    (hEquilibrium : ∀ᶠ T' in 𝓝 T, extentReactionGibbs G (ξs T' p, T', p) = 0)
    (hConvex : 0 < extentGibbsCurvature G (ξs T p, T, p)) :
    SignType.sign dξ = SignType.sign (extentReactionEnthalpy G (ξs T p, T, p)) := by
  rw [leChatelier_extent_deriv_temperature_enthalpy hT hSmooth hBranch hEquilibrium hConvex]
  exact sign_div_of_pos (mul_pos hT hConvex)

/-- **Pressure response.** On an equilibrium branch, `∂ξ*/∂p = −Δ_rV / G_ξξ`. -/
theorem leChatelier_extent_deriv_pressure {G : ℝ × ℝ × ℝ → ℝ} {ξs : ℝ → ℝ → ℝ}
    {T p dξ : ℝ} (hSmooth : ContDiffAt ℝ 2 G (ξs T p, T, p))
    (hBranch : HasDerivAt (fun p' => ξs T p') dξ p)
    (hEquilibrium : ∀ᶠ p' in 𝓝 p, extentReactionGibbs G (ξs T p', T, p') = 0)
    (hConvex : 0 < extentGibbsCurvature G (ξs T p, T, p)) :
    dξ = -extentReactionVolume G (ξs T p, T, p) / extentGibbsCurvature G (ξs T p, T, p) := by
  have hCurve : HasDerivAt (fun p' => (ξs T p', T, p')) ((dξ, 0, 1) : ℝ × ℝ × ℝ) p :=
    hBranch.prodMk ((hasDerivAt_const p T).prodMk (hasDerivAt_id' p))
  have h0 : fderiv ℝ (extentReactionGibbs G) (ξs T p, T, p) ((dξ, 0, 1) : ℝ × ℝ × ℝ) = 0 :=
    fderiv_extentReactionGibbs_curve_eq_zero (γ := fun p' => (ξs T p', T, p')) (s := p)
      hSmooth hCurve hEquilibrium
  have hv : ((dξ, 0, 1) : ℝ × ℝ × ℝ) =
      dξ • ((1, 0, 0) : ℝ × ℝ × ℝ) + ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    simp
  rw [hv, map_add, map_smul, smul_eq_mul] at h0
  rw [eq_div_iff hConvex.ne']
  unfold extentGibbsCurvature extentReactionVolume
  linarith

/-- **Le Chatelier–Braun in pressure.** For `G_ξξ > 0`, the equilibrium extent moves with
pressure opposite to the sign of `Δ_rV`. -/
theorem leChatelier_sign_extent_deriv_pressure {G : ℝ × ℝ × ℝ → ℝ} {ξs : ℝ → ℝ → ℝ}
    {T p dξ : ℝ} (hSmooth : ContDiffAt ℝ 2 G (ξs T p, T, p))
    (hBranch : HasDerivAt (fun p' => ξs T p') dξ p)
    (hEquilibrium : ∀ᶠ p' in 𝓝 p, extentReactionGibbs G (ξs T p', T, p') = 0)
    (hConvex : 0 < extentGibbsCurvature G (ξs T p, T, p)) :
    SignType.sign dξ = -SignType.sign (extentReactionVolume G (ξs T p, T, p)) := by
  rw [leChatelier_extent_deriv_pressure hSmooth hBranch hEquilibrium hConvex,
    sign_div_of_pos hConvex, Left.sign_neg]

end Coelestis.Thermodynamics
