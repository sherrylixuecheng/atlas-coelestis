import Coelestis.Astrophysics.BondiMonatomicDerivativeLimit
import Coelestis.Astrophysics.BondiMonatomicGlobalLimit

/-!
# AC-51 · Exterior uniform convergence of monatomic Bondi radial derivatives

For fixed Newtonian point-mass and ambient parameters, the selected
steady spherical critical polytropic density and inward-speed derivatives
converge uniformly to the monatomic derivatives as γ tends to 5/3 from below,
on every exterior half-line with positive lower radius. The common ambient
limit gives a nonzero wind denominator at infinity. In inverse radius,
the derivative formulas both vanish there, giving a common tail to pair
with compact-interval convergence. The singular origin is excluded.

Catalogue id AC-51 (child of AC-16). Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

private theorem subsonic_derivatives_in_inv_radius (p : BondiPhysicalParameters)
    (γ r d u : ℝ) (hr : r ≠ 0) (hu : u ≠ 0)
    (hGap : u ^ 2 ≠ bondiSoundSq γ p.c p.ρinf d) :
    let a := bondiSoundSq γ p.c p.ρinf d
    let K := (2 * a - p.G * p.M * r⁻¹) / (u ^ 2 - a)
    bondiSubsonicFieldDerivatives p γ r d u =
      (-d * r⁻¹ * (2 + K), u * r⁻¹ * K) := by
  dsimp only [bondiSubsonicFieldDerivatives]
  congr 1 <;> field_simp [hr, hu, sub_ne_zero.mpr hGap]

private theorem derivatives_tendsto_zero {α : Type*} {l : Filter α}
    (p : BondiPhysicalParameters) {γ r d u : α → ℝ}
    (hGamma : Tendsto γ l (𝓝 (5 / 3 : ℝ))) (hR : Tendsto (fun z => (r z)⁻¹) l (𝓝 0))
    (hD : Tendsto d l (𝓝 p.ρinf)) (hU : Tendsto u l (𝓝 0))
    (hPos : ∀ᶠ z in l, 0 < r z ∧ 0 < u z) :
    Tendsto (fun z => bondiSubsonicFieldDerivatives p (γ z) (r z) (d z) (u z)) l
        (𝓝 ((0 : ℝ), (0 : ℝ))) ∧
      ∀ᶠ z in l, u z ^ 2 < bondiSoundSq (γ z) p.c p.ρinf (d z) := by
  have hSound : Tendsto (fun z => bondiSoundSq (γ z) p.c p.ρinf (d z)) l (𝓝 (p.c ^ 2)) := by
    have hRatio : Tendsto (fun z => d z / p.ρinf) l (𝓝 1) := by
      simpa only [div_self p.hρinf.ne'] using hD.div_const p.ρinf
    simpa only [bondiSoundSq, Real.one_rpow, mul_one] using
      (hRatio.rpow (hGamma.sub_const 1) (Or.inl one_ne_zero)).const_mul (p.c ^ 2)
  have hGap : ∀ᶠ z in l, u z ^ 2 < bondiSoundSq (γ z) p.c p.ρinf (d z) :=
    (hU.pow 2).eventually_lt hSound (by simpa using pow_pos p.hc 2)
  have hNumerator := (hSound.const_mul 2).sub (hR.const_mul (p.G * p.M))
  have hDenominator := (hU.pow 2).sub hSound
  have hK := hNumerator.div hDenominator (show (0 : ℝ) ^ 2 - p.c ^ 2 ≠ 0 by
    simpa using (pow_ne_zero 2 p.hc.ne'))
  have hFormula := ((hD.neg.mul hR).mul (hK.const_add 2)).prodMk_nhds ((hU.mul hR).mul hK)
  refine ⟨?_, hGap⟩
  simp only [mul_zero, zero_mul] at hFormula
  exact hFormula.congr' (by
    filter_upwards [hPos, hGap] with z hz hs
    exact (subsonic_derivatives_in_inv_radius p _ _ _ _ hz.1.ne' hz.2.ne' hs.ne).symm)

/-- Uniform convergence of both first radial derivatives on every positive exterior half-line. -/
theorem bondi_radial_derivatives_uniform_exterior_limit (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (a : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn (fun γ r => (deriv (ρ γ) r, deriv (v γ) r))
      (fun r => (deriv ρ₀ r, deriv v₀ r)) (𝓝[<] (5 / 3 : ℝ)) (Ici a) := by
  let l := 𝓝[<] (5 / 3 : ℝ) ×ˢ (atTop : Filter ℝ)
  have hGamma : Tendsto (fun z : ℝ × ℝ => z.1) l (𝓝 (5 / 3 : ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hRadius : Tendsto (fun z : ℝ × ℝ => z.2) l atTop := tendsto_snd
  have hInv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hRange : ∀ᶠ z : ℝ × ℝ in l, 1 < z.1 ∧ z.1 < 5 / 3 ∧ 0 < z.2 := by
    filter_upwards [hGamma.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 5 / 3)),
      (show Tendsto Prod.fst l (𝓝[<] (5 / 3 : ℝ)) from tendsto_fst).eventually
        (self_mem_nhdsWithin (s := Iio (5 / 3 : ℝ))),
      hRadius.eventually (eventually_gt_atTop (0 : ℝ))] with z hOne hTop hr
    exact ⟨hOne, hTop, hr⟩
  have hAmbient : Tendsto (fun z : ℝ × ℝ => (ρ z.1 z.2, v z.1 z.2)) l (𝓝 (p.ρinf, 0)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨R, _, _, hNear⟩ :=
      bondi_physical_fields_uniform_far_field p ρ v ρ₀ v₀ hFamily hEndpoint ε hε
    exact eventually_prod_iff.2
      ⟨_, hNear, _, eventually_ge_atTop R, fun {_} hγ {r} hr => hγ r hr⟩
  have hD := (continuous_fst.tendsto (p.ρinf, (0 : ℝ))).comp hAmbient
  have hU := (continuous_snd.tendsto (p.ρinf, (0 : ℝ))).comp hAmbient
  obtain ⟨hNear, hNearGap⟩ := derivatives_tendsto_zero p hGamma (hInv.comp hRadius) hD hU
    (hRange.mono fun z hz => ⟨hz.2.2, ((hFamily z.1 hz.1 hz.2.1).1 z.2 hz.2.2).2⟩)
  have hNearDeriv : Tendsto (fun z : ℝ × ℝ => (deriv (ρ z.1) z.2, deriv (v z.1) z.2))
      l (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    apply hNear.congr'
    filter_upwards [hRange, hNearGap] with z hz hSub
    obtain ⟨hOne, hTop, hr⟩ := hz
    have hFlow := hFamily z.1 hOne hTop
    obtain ⟨hDiffD, hDiffU⟩ := bondi_selected_polytropic_fields_differentiable
      p z.1 hOne hTop (ρ z.1) (v z.1) hFlow z.2 hr
    exact (bondi_subsonic_field_derivatives_at p z.1 hOne _ _ _ _ hr
      (hFlow.1 z.2 hr).1 (hFlow.1 z.2 hr).2 hDiffD hDiffU hFlow.2.1 hFlow.2.2.1 hSub).symm
  obtain ⟨hEndD, hEndU, hEndPos, hEndFlux, hEndBern⟩ := hEndpoint
  obtain ⟨hEnd, hEndGap⟩ := derivatives_tendsto_zero p
    (show Tendsto (fun _ : ℝ => (5 / 3 : ℝ)) atTop (𝓝 (5 / 3 : ℝ)) from tendsto_const_nhds)
    hInv hEndD hEndU
    ((eventually_gt_atTop (0 : ℝ)).mono fun r hr => ⟨hr, (hEndPos r hr).2.1⟩)
  have hEndDeriv : Tendsto (fun r => (deriv ρ₀ r, deriv v₀ r)) atTop (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    apply hEnd.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ), hEndGap] with r hr hSub
    obtain ⟨hd, hu, hDiffD, hDiffU⟩ := hEndPos r hr
    exact (bondi_subsonic_field_derivatives_at p (5 / 3) (by norm_num) _ _ _ _ hr
      hd hu hDiffD hDiffU hEndFlux (fun s hs => by
        rw [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num]
        linear_combination hEndBern s hs) hSub).symm
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  have hTail := Metric.tendsto_nhds.1 hNearDeriv (ε / 2) (by positivity)
  obtain ⟨nearGamma, hNearΓ, nearRadius, hNearR, hNearSmall⟩ := eventually_prod_iff.1 hTail
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hNearR.and
    (Metric.tendsto_nhds.1 hEndDeriv (ε / 2) (by positivity)))
  have hCompact := Metric.tendstoUniformlyOn_iff.1
    (bondi_radial_derivatives_uniformly_tendsto_monatomic p ρ v ρ₀ v₀ hFamily
      ⟨hEndD, hEndU, hEndPos, hEndFlux, hEndBern⟩ a R ha) ε hε
  filter_upwards [hCompact, hNearΓ] with γ hCompact hNearΓ
  intro r hr
  by_cases h : R ≤ r
  · have hNear := hNearSmall hNearΓ (hR r h).1
    change dist (deriv (ρ γ) r, deriv (v γ) r) ((0 : ℝ), (0 : ℝ)) < ε / 2 at hNear
    have hEnd := (hR r h).2
    exact (dist_triangle_right _ _ ((0 : ℝ), (0 : ℝ))).trans_lt (by linarith only [hNear, hEnd])
  · exact hCompact r ⟨hr, le_of_not_ge h⟩

end Coelestis.Astrophysics
