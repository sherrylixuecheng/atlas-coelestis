import Coelestis.Astrophysics.BondiMonatomicDerivativeLimit

/-!
# AC-56 · Compact convergence of the second radial derivatives of Bondi inflow

In steady spherical Newtonian Bondi accretion at fixed point-mass and ambient parameters,
differentiate the subsonic wind and mass identities in a neighborhood of a positive radius.
This proves existence of both second radial derivatives there from classical first regularity.
On any compact interval with positive lower endpoint, the polytropic sonic radius is
eventually below the interval as γ approaches 5/3 from below. The second derivative formulas
are continuous in the converging fields and first derivatives there. The theorem concerns
compact positive-radius intervals, with no estimate at the origin or across the sonic point.
Catalogue id AC-56. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- Second radial density and inward-speed derivatives computed from the local subsonic
wind and mass equations, using the field values and first derivatives. -/
noncomputable def bondiSubsonicFieldSecondDerivatives (p : BondiPhysicalParameters)
    (γ r d u d' u' : ℝ) : ℝ × ℝ :=
  let a := bondiSoundSq γ p.c p.ρinf d
  let a' := (γ - 1) * a * (d' / d)
  let n := 2 * a * r - p.G * p.M
  let n' := 2 * a' * r + 2 * a
  let q := r ^ 2 * (u ^ 2 - a)
  let q' := 2 * r * (u ^ 2 - a) + r ^ 2 * (2 * u * u' - a')
  let u'' := ((u' * n + u * n') * q - u * n * q') / q ^ 2
  let d'' := -d' * (2 / r + u' / u) -
    d * (-2 / r ^ 2 + (u'' * u - u' * u') / u ^ 2)
  (d'', u'')

/-- The local expressions are actual derivatives of the first radial derivatives in
strictly subsonic classical steady flow at positive radius. -/
theorem bondi_subsonic_field_second_derivatives_at (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ : 1 < γ) (Mdot : ℝ) (ρ v : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hFields : ∀ s > 0, 0 < ρ s ∧ 0 < v s ∧ DifferentiableAt ℝ ρ s ∧ DifferentiableAt ℝ v s)
    (hFlux : ∀ s > 0, 4 * Real.pi * s ^ 2 * ρ s * v s = Mdot)
    (hBern : ∀ s > 0, v s ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf (ρ s) / (γ - 1) -
      p.G * p.M / s = p.c ^ 2 / (γ - 1))
    (hSub : v r ^ 2 < bondiSoundSq γ p.c p.ρinf (ρ r)) :
    let d₂ := bondiSubsonicFieldSecondDerivatives p γ r (ρ r) (v r) (deriv ρ r) (deriv v r)
    HasDerivAt (deriv ρ) d₂.1 r ∧ HasDerivAt (deriv v) d₂.2 r := by
  dsimp only
  obtain ⟨hρ, hv, hρd, hvd⟩ := hFields r hr
  let sound (s : ℝ) := bondiSoundSq γ p.c p.ρinf (ρ s)
  let n (s : ℝ) := 2 * sound s * s - p.G * p.M
  let q (s : ℝ) := s ^ 2 * (v s ^ 2 - sound s)
  let speedDeriv (s : ℝ) := v s * n s / q s
  let sound' := (γ - 1) * sound r * (deriv ρ r / ρ r)
  let n' := 2 * sound' * r + 2 * sound r
  let q' := 2 * r * (v r ^ 2 - sound r) + r ^ 2 * (2 * v r * deriv v r - sound')
  let speedSecond := ((deriv v r * n r + v r * n') * q r - v r * n r * q') / q r ^ 2
  have hRatio : 0 < ρ r / p.ρinf := div_pos hρ p.hρinf
  have hSound : HasDerivAt sound sound' r := by
    refine (((hρd.hasDerivAt.div_const p.ρinf).rpow_const
      (p := γ - 1) (Or.inl hRatio.ne')).const_mul (p.c ^ 2)).congr_deriv ?_
    rw [Real.rpow_sub hRatio, Real.rpow_one]
    dsimp only [sound', sound, bondiSoundSq]
    field_simp [p.hρinf.ne', hρ.ne'] <;> ring
  have hN : HasDerivAt n n' r := by
    have h := ((hSound.const_mul 2).fun_mul (hasDerivAt_id' r)).sub_const (p.G * p.M)
    exact h.congr_deriv (by dsimp only [n', id_eq]; ring)
  have hQ : HasDerivAt q q' r := by
    have h := ((hasDerivAt_id' r).fun_pow 2).fun_mul ((hvd.hasDerivAt.fun_pow 2).fun_sub hSound)
    exact h.congr_deriv (by dsimp only [q', id_eq]; ring)
  have hQne : q r ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr.ne') (sub_ne_zero.mpr hSub.ne)
  have hSpeedFormula : HasDerivAt speedDeriv speedSecond r :=
    (hvd.hasDerivAt.fun_mul hN).fun_div hQ hQne
  have hSubNear := (hvd.continuousAt.pow 2).tendsto.eventually_lt
    hSound.continuousAt.tendsto hSub
  have hFirst : ∀ᶠ s in 𝓝 r,
      (deriv ρ s, deriv v s) = bondiSubsonicFieldDerivatives p γ s (ρ s) (v s) := by
    filter_upwards [Ioi_mem_nhds hr, hSubNear] with s hs hsSub
    obtain ⟨hd, hu, hD, hU⟩ := hFields s hs
    exact bondi_subsonic_field_derivatives_at p γ hγ Mdot ρ v s hs hd hu hD hU hFlux hBern hsSub
  have hSpeedEq : deriv v =ᶠ[𝓝 r] speedDeriv :=
    hFirst.mono fun s hs => congrArg Prod.snd hs
  have hSpeed : HasDerivAt (deriv v) speedSecond r :=
    hSpeedFormula.congr_of_eventuallyEq hSpeedEq
  have hDensityEq : deriv ρ =ᶠ[𝓝 r] fun s => -ρ s * (2 / s + deriv v s / v s) := by
    filter_upwards [hFirst, hSpeedEq] with s hs hu
    rw [hu]
    exact congrArg Prod.fst hs
  have hTwoDiv : HasDerivAt (fun s : ℝ => 2 / s) (-2 / r ^ 2) r := by
    exact ((hasDerivAt_const r (2 : ℝ)).fun_div (hasDerivAt_id' r) hr.ne').congr_deriv (by ring)
  have hDensityFormula := (hρd.hasDerivAt.neg.fun_mul
    (hTwoDiv.fun_add (hSpeed.fun_div hvd.hasDerivAt hv.ne')))
  have hDensity : HasDerivAt (deriv ρ)
      (-deriv ρ r * (2 / r + deriv v r / v r) -
        ρ r * (-2 / r ^ 2 + (speedSecond * v r - deriv v r * deriv v r) / v r ^ 2)) r :=
    (hDensityFormula.congr_deriv (by simp only [Pi.neg_apply]; ring)).congr_of_eventuallyEq hDensityEq
  exact ⟨hDensity, hSpeed⟩

private theorem second_derivatives_tendsto {α : Type*} {l : Filter α}
    (p : BondiPhysicalParameters) {γ r d u dd du : α → ℝ}
    {γ₀ r₀ d₀ u₀ dd₀ du₀ : ℝ}
    (hγ : Tendsto γ l (𝓝 γ₀)) (hr : Tendsto r l (𝓝 r₀))
    (hd : Tendsto d l (𝓝 d₀)) (hu : Tendsto u l (𝓝 u₀))
    (hdd : Tendsto dd l (𝓝 dd₀)) (hdu : Tendsto du l (𝓝 du₀))
    (hr₀ : 0 < r₀) (hd₀ : 0 < d₀) (hu₀ : 0 < u₀)
    (hSub : u₀ ^ 2 < bondiSoundSq γ₀ p.c p.ρinf d₀) :
    Tendsto (fun x => bondiSubsonicFieldSecondDerivatives p (γ x) (r x) (d x) (u x) (dd x) (du x))
      l (𝓝 (bondiSubsonicFieldSecondDerivatives p γ₀ r₀ d₀ u₀ dd₀ du₀)) := by
  have ha : Tendsto (fun x => bondiSoundSq (γ x) p.c p.ρinf (d x)) l
      (𝓝 (bondiSoundSq γ₀ p.c p.ρinf d₀)) :=
    ((hd.div_const p.ρinf).rpow (hγ.sub_const 1) (Or.inl (div_pos hd₀ p.hρinf).ne')).const_mul
      (p.c ^ 2)
  have ha' := ((hγ.sub_const 1).mul ha).mul (hdd.div hd hd₀.ne')
  have hn := ((ha.const_mul 2).mul hr).sub_const (p.G * p.M)
  have hn' := ((ha'.const_mul 2).mul hr).add (ha.const_mul 2)
  have hDen := (hu.pow 2).sub ha
  have hq := (hr.pow 2).mul hDen
  have hq' := ((hr.const_mul 2).mul hDen).add
    ((hr.pow 2).mul (((hu.const_mul 2).mul hdu).sub ha'))
  have hq₀ : r₀ ^ 2 * (u₀ ^ 2 - bondiSoundSq γ₀ p.c p.ρinf d₀) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hr₀.ne') (sub_ne_zero.mpr hSub.ne)
  have hSpeed := ((((hdu.mul hn).add (hu.mul hn')).mul hq).sub
    ((hu.mul hn).mul hq')).div (hq.pow 2) (pow_ne_zero 2 hq₀)
  have hRinv := (tendsto_const_nhds (x := (2 : ℝ))).div hr hr₀.ne'
  have hRinv' := (tendsto_const_nhds (x := (-2 : ℝ))).div (hr.pow 2) (pow_ne_zero 2 hr₀.ne')
  have hDensity := (hdd.neg.mul (hRinv.add (hdu.div hu hu₀.ne'))).sub
    (hd.mul (hRinv'.add (((hSpeed.mul hu).sub (hdu.mul hdu)).div (hu.pow 2)
      (pow_ne_zero 2 hu₀.ne'))))
  exact hDensity.prodMk_nhds hSpeed

private theorem sonic_radius_eventually_below (p : BondiPhysicalParameters) {a : ℝ}
    (ha : 0 < a) :
    ∀ᶠ γ : ℝ in 𝓝[<] (5 / 3 : ℝ),
      p.G * p.M / (2 * ((2 / (5 - 3 * γ)) * p.c ^ 2)) < a := by
  have hGamma : Tendsto (fun γ : ℝ => γ) (𝓝[<] (5 / 3 : ℝ)) (𝓝 (5 / 3 : ℝ)) :=
    nhdsWithin_le_nhds
  have hAffine : Tendsto (fun γ : ℝ => p.G * p.M * (5 - 3 * γ) / (4 * p.c ^ 2))
      (𝓝[<] (5 / 3 : ℝ)) (𝓝 0) := by
    simpa only [show (5 : ℝ) - 3 * (5 / 3) = 0 by norm_num, mul_zero, zero_div] using
      (((hGamma.const_mul 3).const_sub 5).const_mul (p.G * p.M)).div_const (4 * p.c ^ 2)
  filter_upwards [hAffine.eventually (Iio_mem_nhds ha),
    self_mem_nhdsWithin (s := Iio (5 / 3 : ℝ))] with γ hBound hγ
  have hDen : 5 - 3 * γ ≠ 0 := by
    have hTop : γ < 5 / 3 := hγ
    linarith
  have hEqual : p.G * p.M / (2 * ((2 / (5 - 3 * γ)) * p.c ^ 2)) =
      p.G * p.M * (5 - 3 * γ) / (4 * p.c ^ 2) := by
    field_simp [hDen, p.hc.ne']
    ring
  rw [hEqual]
  exact hBound

/-- The second radial derivatives of the selected critical fields converge uniformly
to the monatomic second derivatives on every closed interval bounded away from zero. -/
theorem bondi_second_radial_derivatives_uniformly_tendsto_monatomic (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (a b : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn (fun γ r => (deriv (deriv (ρ γ)) r, deriv (deriv (v γ)) r))
      (fun r => (deriv (deriv ρ₀) r, deriv (deriv v₀) r)) (𝓝[<] (5 / 3 : ℝ)) (Icc a b) := by
  have hFieldLimit := bondi_physical_fields_uniformly_tendsto_monatomic p ρ v ρ₀ v₀
    hFamily hEndpoint a b ha
  have hDerivLimit := bondi_radial_derivatives_uniformly_tendsto_monatomic p ρ v ρ₀ v₀
    hFamily hEndpoint a b ha
  have hEndSub (r : ℝ) (hr : 0 < r) : v₀ r ^ 2 < bondiSoundSq (5 / 3) p.c p.ρinf (ρ₀ r) := by
    obtain ⟨d, u, hD, hU, hP, hF, hE, _, hS, _⟩ := bondi_monatomic_classical_global_solution p
    have hKnown : IsBondiMonatomicCriticalFlow p d u := ⟨hD, hU, hP, hF, hE⟩
    have hEq := bondi_monatomic_critical_positive_axis_unique p ρ₀ v₀ d u hEndpoint hKnown
    rw [hEq.1 (mem_Ioi.mpr hr), hEq.2 (mem_Ioi.mpr hr)]
    exact hS r hr
  obtain ⟨_, _, hEndFields, hEndFlux, hEndBern⟩ := hEndpoint
  have hEndSecond (r : ℝ) (hr : 0 < r) :=
    bondi_subsonic_field_second_derivatives_at p (5 / 3) (by norm_num) _ ρ₀ v₀
      r hr hEndFields hEndFlux
      (fun s hs => by
        rw [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num]
        linear_combination hEndBern s hs)
      (hEndSub r hr)
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.2
  intro s hs
  let l := 𝓝[<] (5 / 3 : ℝ) ×ˢ 𝓝[Icc a b] s
  have hsPos : 0 < s := ha.trans_le hs.1
  obtain ⟨hd₀, hu₀, hD₀, hU₀⟩ := hEndFields s hsPos
  have hR : Tendsto (fun z : ℝ × ℝ => z.2) l (𝓝 s) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hΓ : Tendsto (fun z : ℝ × ℝ => z.1) l (𝓝[<] (5 / 3 : ℝ)) := tendsto_fst
  have hGamma : Tendsto (fun z : ℝ × ℝ => z.1) l (𝓝 (5 / 3 : ℝ)) :=
    hΓ.mono_right nhdsWithin_le_nhds
  have hEndD := hD₀.continuousAt.tendsto.comp hR
  have hEndU := hU₀.continuousAt.tendsto.comp hR
  have hEndD' := (hEndSecond s hsPos).1.continuousAt.tendsto.comp hR
  have hEndU' := (hEndSecond s hsPos).2.continuousAt.tendsto.comp hR
  have hClose := tendstoLocallyUniformlyOn_iff_forall_tendsto.1
    hFieldLimit.tendstoLocallyUniformlyOn s hs
  have hDerivClose := tendstoLocallyUniformlyOn_iff_forall_tendsto.1
    hDerivLimit.tendstoLocallyUniformlyOn s hs
  have hActual : Tendsto (fun z : ℝ × ℝ => (ρ z.1 z.2, v z.1 z.2)) l (𝓝 (ρ₀ s, v₀ s)) :=
    (hEndD.prodMk_nhds hEndU).congr_uniformity hClose
  have hActual' : Tendsto (fun z : ℝ × ℝ => (deriv (ρ z.1) z.2, deriv (v z.1) z.2))
      l (𝓝 (deriv ρ₀ s, deriv v₀ s)) :=
    (hEndD'.prodMk_nhds hEndU').congr_uniformity hDerivClose
  have hD := (continuous_fst.tendsto (ρ₀ s, v₀ s)).comp hActual
  have hU := (continuous_snd.tendsto (ρ₀ s, v₀ s)).comp hActual
  have hD' := (continuous_fst.tendsto (deriv ρ₀ s, deriv v₀ s)).comp hActual'
  have hU' := (continuous_snd.tendsto (deriv ρ₀ s, deriv v₀ s)).comp hActual'
  let limit := bondiSubsonicFieldSecondDerivatives p (5 / 3) s (ρ₀ s) (v₀ s)
    (deriv ρ₀ s) (deriv v₀ s)
  have hEnd : Tendsto (fun z : ℝ × ℝ => (deriv (deriv ρ₀) z.2, deriv (deriv v₀) z.2))
      l (𝓝 limit) := by
    apply (second_derivatives_tendsto p
      (show Tendsto (fun _ : ℝ × ℝ => (5 / 3 : ℝ)) l (𝓝 (5 / 3 : ℝ)) from tendsto_const_nhds)
      hR hEndD hEndU hEndD' hEndU' hsPos hd₀ hu₀ (hEndSub s hsPos)).congr'
    filter_upwards [hR.eventually (Ioi_mem_nhds hsPos)] with z hr
    exact (Prod.ext (hEndSecond z.2 hr).1.deriv (hEndSecond z.2 hr).2.deriv).symm
  have hApprox : Tendsto (fun z : ℝ × ℝ => (deriv (deriv (ρ z.1)) z.2, deriv (deriv (v z.1)) z.2))
      l (𝓝 limit) := by
    apply (second_derivatives_tendsto p hGamma hR hD hU hD' hU'
      hsPos hd₀ hu₀ (hEndSub s hsPos)).congr'
    have hUpper : ∀ᶠ z : ℝ × ℝ in l, z.1 < 5 / 3 :=
      hΓ.eventually (self_mem_nhdsWithin (s := Iio (5 / 3 : ℝ)))
    have hRadius : ∀ᶠ z : ℝ × ℝ in l, z.2 ∈ Icc a b :=
      tendsto_snd.eventually (self_mem_nhdsWithin (s := Icc a b) (a := s))
    filter_upwards [hGamma.eventually (Ioi_mem_nhds (show (1 : ℝ) < 5 / 3 by norm_num)),
      hUpper, hRadius, hΓ.eventually (sonic_radius_eventually_below p ha)] with z hOne hTop hMem hSonic
    have hFlow := hFamily z.1 hOne hTop
    have hFields (r : ℝ) (hr : 0 < r) :
        0 < ρ z.1 r ∧ 0 < v z.1 r ∧ DifferentiableAt ℝ (ρ z.1) r ∧
          DifferentiableAt ℝ (v z.1) r :=
      ⟨(hFlow.1 r hr).1, (hFlow.1 r hr).2,
        bondi_selected_polytropic_fields_differentiable p z.1 hOne hTop (ρ z.1) (v z.1) hFlow r hr⟩
    obtain ⟨_, hFlux, hBern, _, _, hOutside⟩ := hFlow
    have hSecond := bondi_subsonic_field_second_derivatives_at p z.1 hOne _ (ρ z.1) (v z.1)
      z.2 (ha.trans_le hMem.1) hFields hFlux hBern (hOutside z.2 (hSonic.trans_le hMem.1))
    exact (Prod.ext hSecond.1.deriv hSecond.2.deriv).symm
  exact (hEnd.prodMk_nhds hApprox).mono_right (nhds_le_uniformity _)

end Coelestis.Astrophysics
