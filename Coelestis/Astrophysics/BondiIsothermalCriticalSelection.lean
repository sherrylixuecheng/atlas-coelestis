import Coelestis.Astrophysics.BondiIsothermalPositiveAxisUniqueness
import Mathlib.Topology.Order.IntermediateValue

/-!
# AC-16 · Selection of the critical isothermal Bondi flow

A positive differentiable Newtonian flow with a supersonic point and a
prescribed state at rest at infinity lies on the critical accretion branch.
Continuity of speed gives a sonic point, the local sonic relations fix its
radius and the flux, and there are no sonic points elsewhere on the positive axis.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Astrophysics

/-- The steady integrals, ambient limits and a supersonic point force the
critical flux and the selected isothermal branch. -/
theorem bondi_isothermal_critical_of_supersonic (p : BondiPhysicalParameters)
    (Mdot : ℝ) (ρ v : ℝ → ℝ)
    (hFields : ∀ r > 0, 0 < ρ r ∧ 0 < v r ∧ DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r)
    (hFlux : ∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot)
    (hBern : ∀ r > 0,
      v r ^ 2 / 2 + p.c ^ 2 * Real.log (ρ r) - p.G * p.M / r = p.c ^ 2 * Real.log p.ρinf)
    (hDensityInf : Tendsto ρ atTop (𝓝 p.ρinf)) (hSpeedInf : Tendsto v atTop (𝓝 0))
    (hSupersonic : ∃ r > 0, p.c < v r) :
    Mdot = p.massFlux ∧
      ∃ S : BondiGlobalSolution p, S.ρ = ρ ∧ S.v = v ∧ IsBondiIsothermalTransonic p S.v := by
  have hrs : 0 < p.sonicRadius := bondi_sonicRadius_pos p
  have hSonicData (r : ℝ) (hr : 0 < r) (hSonic : v r = p.c) :
      r = p.sonicRadius ∧ Mdot = p.massFlux := by
    obtain ⟨hRadius, _, hRate⟩ := bondi_isothermal_transonic p.hG p.hM p.hc p.hρinf
      hFlux hBern hr (hFields r hr).1 (hFields r hr).2.2.1.hasDerivAt
      (hFields r hr).2.2.2.hasDerivAt hSonic
    exact ⟨hRadius, hRate⟩
  have hSpeedCont : ContinuousOn v (Set.Ioi 0) := fun r hr =>
    (hFields r hr).2.2.2.continuousAt.continuousWithinAt
  have hFar : ∀ᶠ r in atTop, v r < p.c :=
    hSpeedInf.eventually_lt tendsto_const_nhds p.hc
  obtain ⟨rInner, hInnerPos, hInnerSup⟩ := hSupersonic
  obtain ⟨rOuter, hOuterSub, hOuterRadius⟩ :=
    (hFar.and (eventually_gt_atTop p.sonicRadius)).exists
  have hOuterPos : 0 < rOuter := hrs.trans hOuterRadius
  obtain ⟨rCross, hCrossPos, hCross⟩ := isPreconnected_Ioi.intermediate_value₂
    (Set.mem_Ioi.mpr hOuterPos) (Set.mem_Ioi.mpr hInnerPos) hSpeedCont continuousOn_const
    hOuterSub.le hInnerSup.le
  obtain ⟨hCrossRadius, hRate⟩ := hSonicData rCross hCrossPos hCross
  have hSonic : v p.sonicRadius = p.c := hCrossRadius ▸ hCross
  have hOuter (r : ℝ) (hr : p.sonicRadius < r) : v r < p.c := by
    by_contra! hSup
    have hSub : Set.Ioi p.sonicRadius ⊆ Set.Ioi 0 := fun _ hz => hrs.trans hz
    obtain ⟨s, hs, hEq⟩ := isPreconnected_Ioi.intermediate_value₂
      (Set.mem_Ioi.mpr hOuterRadius) (Set.mem_Ioi.mpr hr)
      (hSpeedCont.mono hSub) continuousOn_const hOuterSub.le hSup
    exact hs.ne' (hSonicData s (hSub hs) hEq).1
  have hInnerRadius : rInner < p.sonicRadius := by
    rcases lt_trichotomy rInner p.sonicRadius with hlt | heq | hgt
    · exact hlt
    · exact False.elim (hInnerSup.ne (heq ▸ hSonic.symm))
    · exact False.elim (not_lt_of_ge (hOuter _ hgt).le hInnerSup)
  have hInner (r : ℝ) (hr : 0 < r) (hrInner : r < p.sonicRadius) : p.c < v r := by
    by_contra! hSubsonic
    have hSub : Set.Ioo 0 p.sonicRadius ⊆ Set.Ioi 0 := fun _ hz => hz.1
    obtain ⟨s, hs, hEq⟩ := isPreconnected_Ioo.intermediate_value₂
      (Set.mem_Ioo.mpr ⟨hr, hrInner⟩) (Set.mem_Ioo.mpr ⟨hInnerPos, hInnerRadius⟩)
      (hSpeedCont.mono hSub) continuousOn_const hSubsonic hInnerSup.le
    exact hs.2.ne (hSonicData s hs.1 hEq).1
  let S : BondiGlobalSolution p :=
    { ρ := ρ
      v := v
      vPrime := deriv v
      positive := fun r hr => ⟨(hFields r hr).1, (hFields r hr).2.1⟩
      continuity := fun r hr => (hFlux r hr).trans hRate
      windEquation := fun r hr => bondi_isothermal_wind_equation hFlux hBern hr
        (hFields r hr).1 (hFields r hr).2.2.1.hasDerivAt (hFields r hr).2.2.2.hasDerivAt
      bernoulli := hBern
      farFieldDensity := hDensityInf
      farFieldVelocity := hSpeedInf }
  exact ⟨hRate, S, rfl, rfl, hInner, hSonic, hOuter⟩

end Coelestis.Astrophysics
