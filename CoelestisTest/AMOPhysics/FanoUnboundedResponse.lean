import Coelestis.AMOPhysics.FanoUnboundedResponse

/-!
# AM-28 · A unit-width on-shell coupling with an unbounded right tail

The continuum is `(-1, ∞)`; the squared coupling is the Lorentzian
density `1/(1+u²)`. The shift over the symmetric core cancels, and
the bare discrete energy cancels the remaining ordinary tail shift.
With unit discrete drive and zero direct continuum drive, the raw
absorption at the dressed center is `1/π`.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

private theorem unbounded_response_test_even_core (g : ℝ → ℝ)
    (heven : ∀ u, g (-u) = g u) : fanoFiniteBandPV (-1) 1 0 g 0 := by
  let q (u : ℝ) := g u / ((0 : ℝ) - u)
  change Tendsto (fun s : ℝ => (∫ u in (-1 : ℝ)..0 - s, q u) + ∫ u in 0 + s..1, q u)
    (𝓝[>] 0) (𝓝 0)
  apply tendsto_const_nhds.congr'
  filter_upwards with s
  have href : (∫ u in (-1 : ℝ)..0 - s, q u) = ∫ u in s..1, q (0 - u) := by
    simpa only [zero_sub] using
      (intervalIntegral.integral_comp_sub_left (f := q) (a := s) (b := (1 : ℝ)) 0).symm
  have hodd (u : ℝ) : q (0 - u) = -q u := by simp [q, heven, div_neg]
  simp only [href, hodd, intervalIntegral.integral_neg, zero_add, neg_add_cancel]

example :
    let Ω := Ioi (-1 : ℝ)
    let T := Ω \ Ioc (-1) 1
    let c (u : ℝ) := Real.sqrt ((1 + u ^ 2)⁻¹)
    let E := -(∫ u in T, c u ^ 2 / ((0 : ℝ) - u))
    ∃ (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → Continuous (ψ r) ∧
        ((r : ℂ) * I - E) * A r - (∫ u in Ω, (c u : ℂ) * ψ r u) = 1 ∧
        ∀ u : ℝ, ((r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r) ∧
      Tendsto (fun r => -(A r).im) (𝓝[>] 0) (𝓝 (1 / Real.pi)) := by
  intro Ω T c E
  let g (u : ℝ) := (1 + u ^ 2)⁻¹
  have hg : Continuous g := (continuous_const.add (continuous_id.pow 2)).inv₀
    (fun u => by change 1 + u ^ 2 ≠ 0; positivity)
  have hc : Continuous c := Real.continuous_sqrt.comp hg
  have hg0 (u : ℝ) : 0 ≤ g u := by
    change 0 ≤ (1 + u ^ 2)⁻¹
    positivity
  have hc2 (u : ℝ) : c u ^ 2 = g u := Real.sq_sqrt (hg0 u)
  have hc0 : c 0 = 1 := by simp [c]
  have hcx : c 0 ≠ 0 := by simp [hc0]
  have hΩ : MeasurableSet Ω := measurableSet_Ioi
  have hcore : Ioc ((0 : ℝ) - 1) (0 + 1) ⊆ Ω := by
    intro u hu
    change (-1 : ℝ) < u
    simpa only [zero_sub] using hu.1
  have hi : IntegrableOn (fun u => c u ^ 2) Ω := by
    simpa only [hc2] using (integrable_inv_one_add_sq.integrableOn :
      IntegrableOn g Ω)
  have hct : IntegrableOn (fun u => c u * 0) Ω := by simp
  have ht2 : IntegrableOn (fun _ : ℝ => (0 : ℝ) ^ 2) Ω := by simp
  have hcc : fanoFiniteBandPV (0 - 1) (0 + 1) 0 (fun u => c u ^ 2) 0 := by
    simpa only [hc2, zero_sub, zero_add] using
      unbounded_response_test_even_core g (by intro u; simp [g, neg_sq])
  have hctpv : fanoFiniteBandPV (0 - 1) (0 + 1) 0 (fun u => c u * 0) 0 := by
    simp [fanoFiniteBandPV]
  obtain ⟨A, ψ, hsol, _, hzero⟩ := fano_unbounded_conditional_pv_response E 1 0 1 0 0 Ω
    c (fun _ => 0) zero_lt_one hΩ hcore hc continuous_const hcx hi hct ht2 hcc hctpv
  have hvalue : Real.pi / Real.pi ^ 2 = 1 / Real.pi := by
    field_simp [Real.pi_ne_zero] <;> ring
  have hE : -E - (∫ u in Ω \ Ioc (-1) 1, c u ^ 2 / -u) = 0 := by
    simp [E, T]
  exact ⟨A, ψ, by simpa using hsol, by
    simpa [hc0, hE, hvalue] using hzero (by rfl)⟩

end Coelestis.AMOPhysics
