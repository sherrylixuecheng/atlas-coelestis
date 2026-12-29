import Coelestis.Astrophysics.BondiPolytropicPositiveAxisUniqueness
import Mathlib.Topology.Order.IntermediateValue

/-!
# AC-16 · Selection of the critical polytropic Bondi flow

For a positive differentiable Newtonian flow with (1 < γ < 5/3), a
supersonic point and the ambient state at infinity enforce the critical
mass flux and the signs on either side of the sonic radius. The intermediate
value theorem gives a sonic point, and the local sonic relations fix the radius
of every such point. The degenerate endpoint (γ = 5/3) is outside this result.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Astrophysics

/-- A positive differentiable polytropic flow with a supersonic point and the
prescribed ambient limit obeys the critical flux and selects the accretion branch. -/
theorem bondi_polytropic_critical_of_supersonic (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3) (Mdot : ℝ) (ρ v : ℝ → ℝ)
    (hFields : ∀ r > 0, 0 < ρ r ∧ 0 < v r ∧ DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r)
    (hFlux : ∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot)
    (hBern : ∀ r > 0, v r ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf (ρ r) / (γ - 1) -
      p.G * p.M / r = p.c ^ 2 / (γ - 1))
    (hDensityInf : Tendsto ρ atTop (𝓝 p.ρinf)) (hSpeedInf : Tendsto v atTop (𝓝 0))
    (hSupersonic : ∃ r > 0, bondiSoundSq γ p.c p.ρinf (ρ r) < v r ^ 2) :
    let b := 2 / (5 - 3 * γ)
    Mdot = 4 * Real.pi * (b ^ (1 / (γ - 1)) / (4 * b ^ 2) * Real.sqrt b) *
      p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3 ∧ IsBondiPolytropicCriticalFlow p γ ρ v := by
  let b : ℝ := 2 / (5 - 3 * γ)
  let rs := p.G * p.M / (2 * (b * p.c ^ 2))
  let sound (r : ℝ) := bondiSoundSq γ p.c p.ρinf (ρ r)
  let speedSq (r : ℝ) := v r ^ 2
  have hb : 0 < b := div_pos two_pos (by linarith)
  have hrs : 0 < rs := div_pos (mul_pos p.hG p.hM)
    (mul_pos two_pos (mul_pos hb (pow_pos p.hc 2)))
  have hSonicData (r : ℝ) (hr : 0 < r) (hSonic : speedSq r = sound r) :=
    bondi_polytropic_sonic hγ₁ hγ₂ p.hc p.hρinf hFlux hBern hr
      (hFields r hr).1 (hFields r hr).2.1
      (hFields r hr).2.2.1.hasDerivAt (hFields r hr).2.2.2.hasDerivAt hSonic
  have hSoundLaw : Continuous (bondiSoundSq γ p.c p.ρinf) := by
    unfold bondiSoundSq
    exact continuous_const.mul ((Real.continuous_rpow_const (sub_nonneg.mpr hγ₁.le)).comp
      (continuous_id.div_const p.ρinf))
  have hSoundCont : ContinuousOn sound (Set.Ioi 0) := fun r hr =>
    ((hSoundLaw.continuousAt).comp (hFields r hr).2.2.1.continuousAt).continuousWithinAt
  have hSpeedCont : ContinuousOn speedSq (Set.Ioi 0) := fun r hr =>
    ((hFields r hr).2.2.2.continuousAt.pow 2).continuousWithinAt
  have hSoundInf : Tendsto sound atTop (𝓝 (p.c ^ 2)) := by
    simpa [sound, Function.comp_def, bondiSoundSq, p.hρinf.ne'] using
      (hSoundLaw.continuousAt (x := p.ρinf)).tendsto.comp hDensityInf
  have hSpeedSqInf : Tendsto speedSq atTop (𝓝 0) := by
    simpa [speedSq] using hSpeedInf.pow 2
  have hFar : ∀ᶠ r in atTop, speedSq r < sound r :=
    hSpeedSqInf.eventually_lt hSoundInf (pow_pos p.hc 2)
  obtain ⟨rInner, hInnerPos, hInnerSup⟩ := hSupersonic
  obtain ⟨rOuter, hOuterSonic, hOuterRadius⟩ := (hFar.and (eventually_gt_atTop rs)).exists
  have hOuterPos : 0 < rOuter := hrs.trans hOuterRadius
  obtain ⟨rCross, hCrossPos, hCross⟩ := isPreconnected_Ioi.intermediate_value₂
    (Set.mem_Ioi.mpr hInnerPos) (Set.mem_Ioi.mpr hOuterPos) hSoundCont hSpeedCont
    hInnerSup.le hOuterSonic.le
  obtain ⟨hCrossRadius, _, hRate⟩ := hSonicData rCross hCrossPos hCross.symm
  have hSonic : speedSq rs = sound rs := by
    change rCross = rs at hCrossRadius
    simpa only [hCrossRadius] using hCross.symm
  have hOuter (r : ℝ) (hr : rs < r) : speedSq r < sound r := by
    by_contra! hSup
    have hSub : Set.Ioi rs ⊆ Set.Ioi 0 := fun _ hz => hrs.trans hz
    obtain ⟨s, hs, hEq⟩ := isPreconnected_Ioi.intermediate_value₂
      (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr hOuterRadius)
      (hSoundCont.mono hSub) (hSpeedCont.mono hSub) hSup hOuterSonic.le
    exact hs.ne' (hSonicData s (hSub hs) hEq.symm).1
  have hInnerRadius : rInner < rs := by
    rcases lt_trichotomy rInner rs with hlt | heq | hgt
    · exact hlt
    · exact False.elim (hInnerSup.ne (heq ▸ hSonic.symm))
    · exact False.elim (not_lt_of_ge (hOuter _ hgt).le hInnerSup)
  have hInner (r : ℝ) (hr : 0 < r) (hrInner : r < rs) : sound r < speedSq r := by
    by_contra! hSubsonic
    have hSub : Set.Ioo 0 rs ⊆ Set.Ioi 0 := fun _ hz => hz.1
    obtain ⟨s, hs, hEq⟩ := isPreconnected_Ioo.intermediate_value₂
      (Set.mem_Ioo.mpr ⟨hInnerPos, hInnerRadius⟩) (Set.mem_Ioo.mpr ⟨hr, hrInner⟩)
      (hSoundCont.mono hSub) (hSpeedCont.mono hSub) hInnerSup.le hSubsonic
    exact hs.2.ne (hSonicData s hs.1 hEq.symm).1
  exact ⟨hRate, fun r hr => ⟨(hFields r hr).1, (hFields r hr).2.1⟩,
    fun r hr => (hFlux r hr).trans hRate, hBern, hInner, hSonic, hOuter⟩

end Coelestis.Astrophysics
