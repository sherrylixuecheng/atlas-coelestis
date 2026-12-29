import Coelestis.Astrophysics.BondiMonatomicUniformLimit
import Coelestis.Astrophysics.BondiPolytropicClassicalGlobal

/-!
# AC-16 · Uniform convergence of the monatomic Bondi radial derivatives

On a compact positive-radius interval, uniform convergence of the fields
and the strict endpoint subsonic inequality control the denominator of
the wind equation. The wind equation determines the inward speed derivative
and differentiated mass conservation determines the density derivative.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

/-- The radial derivatives given by the subsonic wind and mass equations. -/
noncomputable def bondiSubsonicFieldDerivatives (p : BondiPhysicalParameters)
    (γ r d u : ℝ) : ℝ × ℝ :=
  let a := bondiSoundSq γ p.c p.ρinf d
  let du := u * (2 * a * r - p.G * p.M) / (r ^ 2 * (u ^ 2 - a))
  (-d * (2 / r + du / u), du)

/-- Every selected critical polytropic flow inherits the regularity of the classical solution. -/
theorem bondi_selected_polytropic_fields_differentiable (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ : 1 < γ) (hTop : γ < 5 / 3) (ρ v : ℝ → ℝ)
    (hFlow : IsBondiPolytropicCriticalFlow p γ ρ v) (r : ℝ) (hr : 0 < r) :
    DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r := by
  obtain ⟨d, u, _, _, hFields, hFlux, hBern, _, hInner, hSonic, hOuter⟩ :=
    bondi_polytropic_classical_global_solution p γ hγ hTop
  have hReference : IsBondiPolytropicCriticalFlow p γ d u :=
    ⟨fun s hs => ⟨(hFields s hs).1, (hFields s hs).2.1⟩, hFlux, hBern, hInner, hSonic, hOuter⟩
  have hEq := bondi_polytropic_positive_axis_unique p γ hγ hTop ρ v d u hFlow hReference
  exact ⟨(hFields r hr).2.2.1.congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hr) fun _ hs => hEq.1 hs),
    (hFields r hr).2.2.2.congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hr) fun _ hs => hEq.2 hs)⟩

/-- The steady polytropic equations determine the radial derivatives in the subsonic region. -/
theorem bondi_subsonic_field_derivatives_at (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ : 1 < γ) (Mdot : ℝ) (ρ v : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hρ : 0 < ρ r) (hv : 0 < v r) (hρd : DifferentiableAt ℝ ρ r) (hvd : DifferentiableAt ℝ v r)
    (hFlux : ∀ s > 0, 4 * Real.pi * s ^ 2 * ρ s * v s = Mdot)
    (hBern : ∀ s > 0, v s ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf (ρ s) / (γ - 1) -
      p.G * p.M / s = p.c ^ 2 / (γ - 1))
    (hSub : v r ^ 2 < bondiSoundSq γ p.c p.ρinf (ρ r)) :
    (deriv ρ r, deriv v r) = bondiSubsonicFieldDerivatives p γ r (ρ r) (v r) := by
  let a := bondiSoundSq γ p.c p.ρinf (ρ r)
  have hN : r ^ 2 * (v r ^ 2 - a) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hr.ne') (sub_ne_zero.mpr hSub.ne)
  have hWind := bondi_polytropic_wind hγ p.hρinf hFlux hBern hr hρ hρd.hasDerivAt hvd.hasDerivAt
  have hV : deriv v r = v r * (2 * a * r - p.G * p.M) / (r ^ 2 * (v r ^ 2 - a)) := by
    apply (eq_div_iff hN).2
    rw [mul_comm (deriv v r)]
    exact hWind
  have hMassD : HasDerivAt (fun s => 4 * Real.pi * s ^ 2 * ρ s * v s)
      (4 * Real.pi * r * (2 * ρ r * v r + r * deriv ρ r * v r +
        r * ρ r * deriv v r)) r :=
    ((((hasDerivAt_id' r).pow 2).const_mul (4 * Real.pi)).fun_mul hρd.hasDerivAt
      |>.fun_mul hvd.hasDerivAt).congr_deriv (by dsimp; ring)
  have hMass0 : HasDerivAt (fun s => 4 * Real.pi * s ^ 2 * ρ s * v s) 0 r :=
    (hasDerivAt_const r Mdot).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hr) fun s hs => hFlux s hs)
  have hIdentity := (mul_eq_zero.mp (hMassD.unique hMass0)).resolve_left
    (show 4 * Real.pi * r ≠ 0 by positivity)
  have hDensity : deriv ρ r = -ρ r * (2 / r + deriv v r / v r) := by
    field_simp [hr.ne', hv.ne']
    linear_combination hIdentity
  change (deriv ρ r, deriv v r) =
    (-ρ r * (2 / r + (v r * (2 * a * r - p.G * p.M) / (r ^ 2 * (v r ^ 2 - a))) / v r),
      v r * (2 * a * r - p.G * p.M) / (r ^ 2 * (v r ^ 2 - a)))
  rw [hDensity, ← hV]

private theorem sound_tendsto {α : Type*} {l : Filter α} (p : BondiPhysicalParameters)
    {γ d : α → ℝ} {γ₀ d₀ : ℝ} (hγ : Tendsto γ l (𝓝 γ₀)) (hd : Tendsto d l (𝓝 d₀))
    (hd₀ : 0 < d₀) :
    Tendsto (fun z => bondiSoundSq (γ z) p.c p.ρinf (d z)) l
      (𝓝 (bondiSoundSq γ₀ p.c p.ρinf d₀)) :=
  ((hd.div_const p.ρinf).rpow (hγ.sub_const 1) (Or.inl (div_pos hd₀ p.hρinf).ne')).const_mul
    (p.c ^ 2)

private theorem derivatives_tendsto {α : Type*} {l : Filter α} (p : BondiPhysicalParameters)
    {γ r d u : α → ℝ} {γ₀ r₀ d₀ u₀ : ℝ}
    (hγ : Tendsto γ l (𝓝 γ₀)) (hr : Tendsto r l (𝓝 r₀))
    (hd : Tendsto d l (𝓝 d₀)) (hu : Tendsto u l (𝓝 u₀))
    (hr₀ : 0 < r₀) (hd₀ : 0 < d₀) (hu₀ : 0 < u₀)
    (hSub : u₀ ^ 2 < bondiSoundSq γ₀ p.c p.ρinf d₀) :
    Tendsto (fun z => bondiSubsonicFieldDerivatives p (γ z) (r z) (d z) (u z)) l
      (𝓝 (bondiSubsonicFieldDerivatives p γ₀ r₀ d₀ u₀)) := by
  have hA := sound_tendsto p hγ hd hd₀
  have hDen := (hr.pow 2).mul ((hu.pow 2).sub hA)
  have hNum := hu.mul (((hA.const_mul 2).mul hr).sub_const (p.G * p.M))
  have hV := hNum.div hDen (mul_ne_zero (pow_ne_zero 2 hr₀.ne') (sub_ne_zero.mpr hSub.ne))
  have hRho := hd.neg.mul
    (((tendsto_const_nhds (x := (2 : ℝ))).div hr hr₀.ne').add (hV.div hu hu₀.ne'))
  exact hRho.prodMk_nhds hV

/-- At the monatomic endpoint the radial density and speed derivatives
converge uniformly on every closed interval bounded away from zero. -/
theorem bondi_radial_derivatives_uniformly_tendsto_monatomic (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀)
    (a b : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn (fun γ r => (deriv (ρ γ) r, deriv (v γ) r))
      (fun r => (deriv ρ₀ r, deriv v₀ r)) (𝓝[<] (5 / 3 : ℝ)) (Icc a b) := by
  have hUniform := bondi_physical_fields_uniformly_tendsto_monatomic p ρ v ρ₀ v₀ hFamily hEndpoint
    a b ha
  have hEndSub (r : ℝ) (hr : 0 < r) : v₀ r ^ 2 < bondiSoundSq (5 / 3) p.c p.ρinf (ρ₀ r) := by
    obtain ⟨d, u, hD, hU, hP, hF, hE, _, hS, _⟩ := bondi_monatomic_classical_global_solution p
    have hKnown : IsBondiMonatomicCriticalFlow p d u := ⟨hD, hU, hP, hF, hE⟩
    have hEq := bondi_monatomic_critical_positive_axis_unique p ρ₀ v₀ d u hEndpoint hKnown
    rw [hEq.1 (mem_Ioi.mpr hr), hEq.2 (mem_Ioi.mpr hr)]
    exact hS r hr
  obtain ⟨_, _, hEndPos, hEndFlux, hEndBern⟩ := hEndpoint
  have hEndEquation (r : ℝ) (hr : 0 < r) :
      (deriv ρ₀ r, deriv v₀ r) = bondiSubsonicFieldDerivatives p (5 / 3) r (ρ₀ r) (v₀ r) := by
    obtain ⟨hd, hu, hD, hU⟩ := hEndPos r hr
    exact bondi_subsonic_field_derivatives_at p (5 / 3) (by norm_num) _ ρ₀ v₀ r hr hd hu hD hU hEndFlux
      (fun s hs => by
        rw [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num]
        linear_combination hEndBern s hs) (hEndSub r hr)
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.2
  intro s hs
  let l := 𝓝[<] (5 / 3 : ℝ) ×ˢ 𝓝[Icc a b] s
  have hsPos : 0 < s := ha.trans_le hs.1
  obtain ⟨hd₀, hu₀, hD₀, hU₀⟩ := hEndPos s hsPos
  have hR : Tendsto (fun z : ℝ × ℝ => z.2) l (𝓝 s) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hGamma : Tendsto (fun z : ℝ × ℝ => z.1) l (𝓝 (5 / 3 : ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hEndRho := hD₀.continuousAt.tendsto.comp hR
  have hEndV := hU₀.continuousAt.tendsto.comp hR
  have hClose := tendstoLocallyUniformlyOn_iff_forall_tendsto.1
    hUniform.tendstoLocallyUniformlyOn s hs
  have hActual : Tendsto (fun z : ℝ × ℝ => (ρ z.1 z.2, v z.1 z.2)) l (𝓝 (ρ₀ s, v₀ s)) :=
    (hEndRho.prodMk_nhds hEndV).congr_uniformity hClose
  have hD : Tendsto (fun z : ℝ × ℝ => ρ z.1 z.2) l (𝓝 (ρ₀ s)) :=
    (continuous_fst.tendsto (ρ₀ s, v₀ s)).comp hActual
  have hU : Tendsto (fun z : ℝ × ℝ => v z.1 z.2) l (𝓝 (v₀ s)) :=
    (continuous_snd.tendsto (ρ₀ s, v₀ s)).comp hActual
  have hSub := hEndSub s hsPos
  have hEnd :
      Tendsto (fun z : ℝ × ℝ => (deriv ρ₀ z.2, deriv v₀ z.2))
        l (𝓝 (bondiSubsonicFieldDerivatives p (5 / 3) s (ρ₀ s) (v₀ s))) := by
    apply (derivatives_tendsto p
      (show Tendsto (fun _ : ℝ × ℝ => (5 / 3 : ℝ)) l (𝓝 (5 / 3 : ℝ)) from tendsto_const_nhds)
      hR hEndRho hEndV hsPos hd₀ hu₀ hSub).congr'
    filter_upwards [hR.eventually (Ioi_mem_nhds hsPos)] with z hr
    exact (hEndEquation z.2 hr).symm
  have hActualDeriv :
      Tendsto (fun z : ℝ × ℝ => (deriv (ρ z.1) z.2, deriv (v z.1) z.2))
        l (𝓝 (bondiSubsonicFieldDerivatives p (5 / 3) s (ρ₀ s) (v₀ s))) := by
    apply (derivatives_tendsto p hGamma hR hD hU hsPos hd₀ hu₀ hSub).congr'
    have hUpper : ∀ᶠ z : ℝ × ℝ in l, z.1 < 5 / 3 :=
      (show Tendsto (fun z : ℝ × ℝ => z.1) l (𝓝[<] (5 / 3 : ℝ)) from tendsto_fst).eventually
        (self_mem_nhdsWithin (s := Iio (5 / 3 : ℝ)))
    filter_upwards [hGamma.eventually (Ioi_mem_nhds (show (1 : ℝ) < 5 / 3 by norm_num)),
      hUpper, hR.eventually (Ioi_mem_nhds hsPos),
      (hU.pow 2).eventually_lt (sound_tendsto p hGamma hD hd₀) hSub] with z hOne hTop hr hSub'
    have hFlow := hFamily z.1 hOne hTop
    obtain ⟨hDiffD, hDiffV⟩ := bondi_selected_polytropic_fields_differentiable p z.1 hOne hTop
      (ρ z.1) (v z.1) hFlow z.2 hr
    obtain ⟨hPos, hFlux, hBern, _, _, _⟩ := hFlow
    exact (bondi_subsonic_field_derivatives_at p z.1 hOne _ (ρ z.1) (v z.1) z.2 hr
      (hPos z.2 hr).1 (hPos z.2 hr).2 hDiffD hDiffV hFlux hBern hSub').symm
  exact (hEnd.prodMk_nhds hActualDeriv).mono_right (nhds_le_uniformity _)

end Coelestis.Astrophysics
