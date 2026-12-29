import Coelestis.Astrophysics.BondiMonatomicSecondDerivativeLimit
import Coelestis.Astrophysics.BondiMonatomicGlobalLimit

/-!
# AC-57 · Exterior uniform convergence of monatomic Bondi second radial derivatives

Fix the Newtonian point-mass and ambient parameters and the selected critical steady
spherical polytropic and monatomic flows. As γ tends to 5/3 from below, the actual
second radial derivatives of density and inward speed converge uniformly on every
exterior half-line with positive lower radius. In inverse radius the subsonic
second derivative expressions extend to zero at the ambient state, so the common
far-field limit complements compact-interval convergence. The origin and convergence
through the sonic region are outside this scope.
Catalogue id AC-57. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- The second derivative formula with the explicit factor of inverse radius squared.
The logarithmic velocity slope is K and its radial derivative is x * L. -/
private noncomputable def secondDerivativesInInvRadius (p : BondiPhysicalParameters)
    (γ x d u : ℝ) : ℝ × ℝ :=
  let A := bondiSoundSq γ p.c p.ρinf d
  let Q := u ^ 2 - A
  let N := 2 * A - p.G * p.M * x
  let K := N / Q
  let A₁ := -(γ - 1) * A * (2 + K)
  let L := ((2 * A₁ + p.G * p.M * x) * Q - N * (2 * u ^ 2 * K - A₁)) / Q ^ 2
  (d * x ^ 2 * ((2 + K) ^ 2 + 2 + K - L), u * x ^ 2 * (K ^ 2 - K + L))

private theorem secondDerivatives_eq_invRadius (p : BondiPhysicalParameters)
    (γ r d u : ℝ) (hr : r ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0)
    (hGap : u ^ 2 ≠ bondiSoundSq γ p.c p.ρinf d) :
    let first := bondiSubsonicFieldDerivatives p γ r d u
    bondiSubsonicFieldSecondDerivatives p γ r d u first.1 first.2 =
      secondDerivativesInInvRadius p γ r⁻¹ d u := by
  dsimp only [bondiSubsonicFieldSecondDerivatives, bondiSubsonicFieldDerivatives,
    secondDerivativesInInvRadius]
  set A := bondiSoundSq γ p.c p.ρinf d
  set Q := u ^ 2 - A
  have hQ : Q ≠ 0 := sub_ne_zero.mpr hGap
  set N := 2 * A - p.G * p.M * r⁻¹
  set K := N / Q
  set A₁ := -(γ - 1) * A * (2 + K)
  set L := ((2 * A₁ + p.G * p.M * r⁻¹) * Q - N * (2 * u ^ 2 * K - A₁)) / Q ^ 2
  have hN : 2 * A * r - p.G * p.M = r * N := by
    dsimp [N]
    field_simp [hr]
  have hK : N = K * Q := (div_mul_cancel₀ N hQ).symm
  have hD₂ : u * (2 * A * r - p.G * p.M) / (r ^ 2 * Q) = u * r⁻¹ * K := by
    rw [hN, hK]
    field_simp [hr, hQ]
  have hD₁ : -d * (2 / r + u * r⁻¹ * K / u) = -d * r⁻¹ * (2 + K) := by
    field_simp [hr, hu]
  have hA₁ : (γ - 1) * A * (-d * r⁻¹ * (2 + K) / d) = r⁻¹ * A₁ := by
    dsimp [A₁]
    field_simp [hd, hr]
  have hN₁ : 2 * (r⁻¹ * A₁) * r + 2 * A = N + (2 * A₁ + p.G * p.M * r⁻¹) := by
    dsimp [N]
    field_simp [hr]
    ring
  have hQ₁ : 2 * r * Q + r ^ 2 * (2 * u * (u * r⁻¹ * K) - r⁻¹ * A₁) =
      r * (2 * Q + (2 * u ^ 2 * K - A₁)) := by
    field_simp [hr]
  have hU₂ :
      (((u * r⁻¹ * K) * (2 * A * r - p.G * p.M) + u * (2 * (r⁻¹ * A₁) * r + 2 * A)) *
          (r ^ 2 * Q) -
        u * (2 * A * r - p.G * p.M) *
          (2 * r * Q + r ^ 2 * (2 * u * (u * r⁻¹ * K) - r⁻¹ * A₁))) / (r ^ 2 * Q) ^ 2 =
        u * r⁻¹ ^ 2 * (K ^ 2 - K + L) := by
    rw [hN₁, hQ₁, hN]
    dsimp only [L]
    rw [hK]
    field_simp [hr, hQ]
    ring
  rw [hD₂, hD₁, hA₁, hU₂]
  congr 1
  field_simp [hr, hu]
  ring

private theorem secondDerivatives_tendsto_zero {α : Type*} {l : Filter α}
    (p : BondiPhysicalParameters) {γ r d u : α → ℝ}
    (hGamma : Tendsto γ l (𝓝 (5 / 3 : ℝ))) (hR : Tendsto (fun z => (r z)⁻¹) l (𝓝 0))
    (hD : Tendsto d l (𝓝 p.ρinf)) (hU : Tendsto u l (𝓝 0)) :
    Tendsto (fun z => secondDerivativesInInvRadius p (γ z) (r z)⁻¹ (d z) (u z)) l
        (𝓝 ((0 : ℝ), (0 : ℝ))) ∧
      ∀ᶠ z in l, u z ^ 2 < bondiSoundSq (γ z) p.c p.ρinf (d z) := by
  have hSound : Tendsto (fun z => bondiSoundSq (γ z) p.c p.ρinf (d z)) l (𝓝 (p.c ^ 2)) := by
    have hRatio : Tendsto (fun z => d z / p.ρinf) l (𝓝 1) := by
      simpa only [div_self p.hρinf.ne'] using hD.div_const p.ρinf
    simpa only [bondiSoundSq, Real.one_rpow, mul_one] using
      (hRatio.rpow (hGamma.sub_const 1) (Or.inl one_ne_zero)).const_mul (p.c ^ 2)
  have hQ := (hU.pow 2).sub hSound
  have hQ₀ : (0 : ℝ) ^ 2 - p.c ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 p.hc.ne'
  have hN := (hSound.const_mul 2).sub (hR.const_mul (p.G * p.M))
  have hK := hN.div hQ hQ₀
  have hA₁ := ((hGamma.sub_const 1).neg.mul hSound).mul (hK.const_add 2)
  have hQ₁ := (((hU.pow 2).const_mul 2).mul hK).sub hA₁
  have hL := ((((hA₁.const_mul 2).add (hR.const_mul (p.G * p.M))).mul hQ).sub
    (hN.mul hQ₁)).div (hQ.pow 2) (pow_ne_zero 2 hQ₀)
  have hDensityShape := ((((hK.const_add 2).pow 2).add_const 2).add hK).sub hL
  have hDensity := (hD.mul (hR.pow 2)).mul hDensityShape
  have hSpeed := (hU.mul (hR.pow 2)).mul (((hK.pow 2).sub hK).add hL)
  refine ⟨?_, (hU.pow 2).eventually_lt hSound (by simpa using pow_pos p.hc 2)⟩
  simpa only [secondDerivativesInInvRadius, Pi.div_apply, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, zero_mul] using hDensity.prodMk_nhds hSpeed

private theorem actualSecondDerivatives_eq_invRadius (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ : 1 < γ) (Mdot : ℝ) (ρ v : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hFields : ∀ s > 0, 0 < ρ s ∧ 0 < v s ∧ DifferentiableAt ℝ ρ s ∧ DifferentiableAt ℝ v s)
    (hFlux : ∀ s > 0, 4 * Real.pi * s ^ 2 * ρ s * v s = Mdot)
    (hBern : ∀ s > 0, v s ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf (ρ s) / (γ - 1) -
      p.G * p.M / s = p.c ^ 2 / (γ - 1))
    (hSub : v r ^ 2 < bondiSoundSq γ p.c p.ρinf (ρ r)) :
    (deriv (deriv ρ) r, deriv (deriv v) r) =
      secondDerivativesInInvRadius p γ r⁻¹ (ρ r) (v r) := by
  obtain ⟨hd, hu, hDiffD, hDiffU⟩ := hFields r hr
  have hFirst := bondi_subsonic_field_derivatives_at p γ hγ Mdot ρ v r hr hd hu
    hDiffD hDiffU hFlux hBern hSub
  obtain ⟨hSecondD, hSecondU⟩ :=
    bondi_subsonic_field_second_derivatives_at p γ hγ Mdot ρ v r hr hFields hFlux hBern hSub
  have hFirstD : deriv ρ r = (bondiSubsonicFieldDerivatives p γ r (ρ r) (v r)).1 :=
    congrArg Prod.fst hFirst
  have hFirstU : deriv v r = (bondiSubsonicFieldDerivatives p γ r (ρ r) (v r)).2 :=
    congrArg Prod.snd hFirst
  rw [hSecondD.deriv, hSecondU.deriv, hFirstD, hFirstU]
  exact secondDerivatives_eq_invRadius p γ r _ _ hr.ne' hd.ne' hu.ne' hSub.ne

/-- The second radial derivatives of both selected critical Bondi fields converge uniformly
to the monatomic second radial derivatives on every positive exterior half-line. -/
theorem bondi_second_radial_derivatives_uniform_exterior_limit (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (a : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn (fun γ r => (deriv (deriv (ρ γ)) r, deriv (deriv (v γ)) r))
      (fun r => (deriv (deriv ρ₀) r, deriv (deriv v₀) r)) (𝓝[<] (5 / 3 : ℝ)) (Ici a) := by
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
  obtain ⟨hNear, hNearGap⟩ :=
    secondDerivatives_tendsto_zero p hGamma (hInv.comp hRadius) hD hU
  have hNearDeriv : Tendsto
      (fun z : ℝ × ℝ => (deriv (deriv (ρ z.1)) z.2, deriv (deriv (v z.1)) z.2))
      l (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    apply hNear.congr'
    filter_upwards [hRange, hNearGap] with z hz hSub
    obtain ⟨hOne, hTop, hr⟩ := hz
    have hFlow := hFamily z.1 hOne hTop
    have hFields (s : ℝ) (hs : 0 < s) :
        0 < ρ z.1 s ∧ 0 < v z.1 s ∧
          DifferentiableAt ℝ (ρ z.1) s ∧ DifferentiableAt ℝ (v z.1) s :=
      ⟨(hFlow.1 s hs).1, (hFlow.1 s hs).2,
        bondi_selected_polytropic_fields_differentiable p z.1 hOne hTop
          (ρ z.1) (v z.1) hFlow s hs⟩
    exact (actualSecondDerivatives_eq_invRadius p z.1 hOne _ _ _ z.2 hr
      hFields hFlow.2.1 hFlow.2.2.1 hSub).symm
  obtain ⟨hEndD, hEndU, hEndPos, hEndFlux, hEndBern⟩ := hEndpoint
  obtain ⟨hEnd, hEndGap⟩ := secondDerivatives_tendsto_zero p
    (show Tendsto (fun _ : ℝ => (5 / 3 : ℝ)) atTop (𝓝 (5 / 3 : ℝ)) from tendsto_const_nhds)
    hInv hEndD hEndU
  have hEndDeriv : Tendsto (fun r => (deriv (deriv ρ₀) r, deriv (deriv v₀) r)) atTop
      (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    apply hEnd.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ), hEndGap] with r hr hSub
    exact (actualSecondDerivatives_eq_invRadius p (5 / 3) (by norm_num) _ _ _ r hr
      hEndPos hEndFlux (fun s hs => by
        rw [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num]
        linear_combination hEndBern s hs) hSub).symm
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  have hTail := Metric.tendsto_nhds.1 hNearDeriv (ε / 2) (by positivity)
  obtain ⟨nearGamma, hNearΓ, nearRadius, hNearR, hNearSmall⟩ := eventually_prod_iff.1 hTail
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hNearR.and
    (Metric.tendsto_nhds.1 hEndDeriv (ε / 2) (by positivity)))
  have hCompact := Metric.tendstoUniformlyOn_iff.1
    (bondi_second_radial_derivatives_uniformly_tendsto_monatomic p ρ v ρ₀ v₀ hFamily
      ⟨hEndD, hEndU, hEndPos, hEndFlux, hEndBern⟩ a R ha) ε hε
  filter_upwards [hCompact, hNearΓ] with γ hCompact hNearΓ
  intro r hr
  by_cases h : R ≤ r
  · have hNear := hNearSmall hNearΓ (hR r h).1
    change dist (deriv (deriv (ρ γ)) r, deriv (deriv (v γ)) r) ((0 : ℝ), (0 : ℝ)) < ε / 2 at hNear
    have hEnd := (hR r h).2
    exact (dist_triangle_right _ _ ((0 : ℝ), (0 : ℝ))).trans_lt (by linarith only [hNear, hEnd])
  · exact hCompact r ⟨hr, le_of_not_ge h⟩

end Coelestis.Astrophysics
