import Coelestis.SoftMatter.Derjaguin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Tests for PS-38 · Derjaguin approximation for paraboloidal surfaces

1. **The hypotheses can hold together** (the statements are not vacuous): the exponential law
   `W(h) = e^{−h}` with force per area `f(h) = e^{−h}` satisfies `W' = −f` everywhere, `f` is
   integrable on `(0, ∞)` and `W → 0`.
2. **Known answers**:
   * `paraboloidGap 1 1 2 = 1 + 4/2 = 3` and `sphereSphereReff 2 2 = 4/4 = 1` from the definitions;
   * for the exponential law at `D = 0`, `R_eff = 1`, the Derjaguin force is `2π · 1 · e⁰ = 2π`;
   * two spheres of radius `2` (so `R_eff = 1`) give the same force `2π`.
-/

namespace Coelestis.SoftMatter.DerjaguinTest

open Real Set Filter Topology MeasureTheory Coelestis.SoftMatter

/-- Known answer: `h(2) = 1 + 2²/(2·1) = 3`. -/
private theorem paraboloidGap_example : paraboloidGap 1 1 2 = 3 := by
  unfold paraboloidGap
  norm_num

/-- Known answer: two equal spheres of radius `2` have `R_eff = 2·2/(2+2) = 1`. -/
private theorem sphereSphereReff_example : sphereSphereReff 2 2 = 1 := by
  unfold sphereSphereReff
  norm_num

/-- Witness: the exponential law `W(h) = e^{−h}`, `f(h) = e^{−h}` satisfies all hypotheses of
`derjaguinForce_eq` at `D = 0`. -/
private theorem exponential_hypotheses :
    (∀ h ∈ Ici (0 : ℝ), HasDerivAt (fun h : ℝ => exp (-h)) (-(exp (-h))) h) ∧
      IntegrableOn (fun h : ℝ => exp (-h)) (Ioi 0) ∧
      Tendsto (fun h : ℝ => exp (-h)) atTop (𝓝 0) := by
  refine ⟨fun h _ => ?_, integrableOn_exp_neg_Ioi 0, tendsto_exp_neg_atTop_nhds_zero⟩
  exact ((hasDerivAt_neg' (x := h)).exp).congr_deriv (by simp)

/-- Known answer: for `W = f = e^{−h}`, `D = 0`, `R_eff = 1`, the force is `2π`. -/
private theorem derjaguinForce_exponential :
    derjaguinForce (fun h : ℝ => exp (-h)) 0 1 = 2 * π := by
  obtain ⟨hForce, hIntegrable, hDecay⟩ := exponential_hypotheses
  rw [derjaguinForce_eq (fun h : ℝ => exp (-h)) (fun h : ℝ => exp (-h)) one_pos hForce
    hIntegrable hDecay]
  simp

/-- Known answer: two spheres of radius `2` with the exponential law at `D = 0` give `2π`. -/
private theorem derjaguinForce_sphereSphere_exponential :
    ∫ r in Ioi (0 : ℝ), exp (-(0 + r ^ 2 / (2 * 2) + r ^ 2 / (2 * 2))) * (2 * π * r) = 2 * π := by
  obtain ⟨hForce, hIntegrable, hDecay⟩ := exponential_hypotheses
  have h := derjaguinForce_sphereSphere (fun h : ℝ => exp (-h)) (fun h : ℝ => exp (-h))
    (R₁ := 2) (R₂ := 2) two_pos two_pos hForce hIntegrable hDecay
  rw [sphereSphereReff_example] at h
  simpa using h

end Coelestis.SoftMatter.DerjaguinTest
