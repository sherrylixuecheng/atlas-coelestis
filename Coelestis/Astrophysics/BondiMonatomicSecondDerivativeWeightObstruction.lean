import Coelestis.Astrophysics.BondiMonatomicCriticalWeightObstruction
import Coelestis.Astrophysics.BondiMonatomicDerivativeLimit

/-!
# AC-58 · Borderline weights for the second radial derivatives of Bondi inflow

Consider the selected critical steady spherical Newtonian inflows with common point-mass
and ambient parameters and polytropic exponents approaching 5/3 from below. At each fixed
submonatomic exponent the flow is strictly supersonic on a positive-radius interval
adjoining the origin. The selected monatomic flow is strictly subsonic there. The wind
and mass equations give twice differentiable fields off the sonic locus. A comparison
with an inverse-power barrier turns a small weighted second derivative error into a small
weighted first derivative error, contradicting the AC-54 inner free-fall obstruction.

The witnesses can be taken arbitrarily close to the origin, for density and speed
separately. No derivatives at the origin or at the sonic point are needed.
Catalogue candidate AC-58. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

private theorem off_sonic_second_differentiable (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ : 1 < γ) (Mdot : ℝ) (ρ v : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hFields : ∀ s > 0, 0 < ρ s ∧ 0 < v s ∧ DifferentiableAt ℝ ρ s ∧ DifferentiableAt ℝ v s)
    (hFlux : ∀ s > 0, 4 * Real.pi * s ^ 2 * ρ s * v s = Mdot)
    (hBern : ∀ s > 0, v s ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf (ρ s) / (γ - 1) -
      p.G * p.M / s = p.c ^ 2 / (γ - 1))
    (hOff : v r ^ 2 ≠ bondiSoundSq γ p.c p.ρinf (ρ r)) :
    DifferentiableAt ℝ (deriv ρ) r ∧ DifferentiableAt ℝ (deriv v) r := by
  obtain ⟨hρ, hv, hρd, hvd⟩ := hFields r hr
  let sound (s : ℝ) := bondiSoundSq γ p.c p.ρinf (ρ s)
  let denominator (s : ℝ) := s ^ 2 * (v s ^ 2 - sound s)
  let numerator (s : ℝ) := v s * (2 * sound s * s - p.G * p.M)
  have hSound : DifferentiableAt ℝ sound r := by
    exact (((hρd.hasDerivAt.div_const p.ρinf).rpow_const (p := γ - 1)
      (Or.inl (div_pos hρ p.hρinf).ne')).const_mul (p.c ^ 2)).differentiableAt
  have hDen : DifferentiableAt ℝ denominator r :=
    (differentiableAt_id.pow 2).mul ((hvd.pow 2).sub hSound)
  have hDenNe : denominator r ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hr.ne') (sub_ne_zero.mpr hOff)
  have hNum : DifferentiableAt ℝ numerator r :=
    hvd.mul (((hSound.const_mul 2).mul differentiableAt_id).sub_const (p.G * p.M))
  have hSpeedEq : deriv v =ᶠ[𝓝 r] fun s => numerator s / denominator s := by
    filter_upwards [Ioi_mem_nhds hr, hDen.continuousAt.tendsto
      (isOpen_ne.mem_nhds hDenNe)] with s hs hsDen
    obtain ⟨hd, _, hD, hV⟩ := hFields s hs
    exact (eq_div_iff hsDen).2 (by
      rw [mul_comm]
      exact bondi_polytropic_wind hγ p.hρinf hFlux hBern hs hd hD.hasDerivAt hV.hasDerivAt)
  have hSpeed : DifferentiableAt ℝ (deriv v) r :=
    (hNum.div hDen hDenNe).congr_of_eventuallyEq hSpeedEq
  have hDensityEq : deriv ρ =ᶠ[𝓝 r] fun s => -ρ s * (2 / s + deriv v s / v s) := by
    filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
    obtain ⟨_, hu, hD, hV⟩ := hFields s hs
    have hMass : HasDerivAt (fun x => 4 * Real.pi * x ^ 2 * ρ x * v x)
        (4 * Real.pi * s * (2 * ρ s * v s + s * deriv ρ s * v s +
          s * ρ s * deriv v s)) s :=
      ((((hasDerivAt_id' s).pow 2).const_mul (4 * Real.pi)).fun_mul hD.hasDerivAt
        |>.fun_mul hV.hasDerivAt).congr_deriv (by dsimp; ring)
    have hMassConst : HasDerivAt (fun x => 4 * Real.pi * x ^ 2 * ρ x * v x) 0 s :=
      (hasDerivAt_const s Mdot).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds hs) fun x hx => hFlux x hx)
    have hMassZero := (mul_eq_zero.mp (hMass.unique hMassConst)).resolve_left
      (show 4 * Real.pi * s ≠ 0 by positivity)
    field_simp [hs.ne', hu.ne']
    linear_combination hMassZero
  have hTwoDiv : DifferentiableAt ℝ (fun x : ℝ => 2 / x) r :=
    (differentiableAt_const (c := (2 : ℝ))).div differentiableAt_id hr.ne'
  exact ⟨(hρd.neg.mul (hTwoDiv.add (hSpeed.div hvd hv.ne'))).congr_of_eventuallyEq hDensityEq,
    hSpeed⟩

/-- If the order-a weighted error is bounded away from zero near the origin, the
order-(a+1) weighted derivative error is also bounded away from zero there. -/
private theorem derivative_gap_of_inner_gap (g : ℝ → ℝ) (a E R : ℝ)
    (ha : 1 < a) (hE : 0 < E) (hR : 0 < R)
    (hRegular : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ g r)
    (hGap : ∀ δ > 0, ∃ r ∈ Ioo 0 δ, E < (min r 1) ^ a * |g r|) :
    ∀ δ > 0, ∃ r ∈ Ioo 0 (min δ R), E < (min r 1) ^ (a + 1) * |deriv g r| := by
  intro δ hδ
  by_contra! hSmall
  let B := min (min δ R) 1
  let b := B / 2
  let barrier (r : ℝ) := (E / a) * r ^ (-a)
  have hB : 0 < B := lt_min (lt_min hδ hR) one_pos
  have hb : b ∈ Ioo 0 B := ⟨by dsimp [b]; positivity, by dsimp [b]; linarith⟩
  have hReg (r : ℝ) (hr : r ∈ Ioo 0 B) : DifferentiableAt ℝ g r :=
    hRegular r ⟨hr.1, hr.2.trans_le ((min_le_left _ _).trans (min_le_right δ R))⟩
  have hDeriv (r : ℝ) (hr : r ∈ Ioo 0 B) :
      HasDerivAt barrier (-(E / r ^ (a + 1))) r := by
    refine (((hasDerivAt_id' r).rpow_const (p := -a) (Or.inl hr.1.ne')).const_mul
      (E / a)).congr_deriv ?_
    rw [show -a - 1 = -(a + 1) by ring, Real.rpow_neg hr.1.le]
    field_simp [ne_of_gt (zero_lt_one.trans ha), (Real.rpow_pos_of_pos hr.1 _).ne']
  have hBound (r : ℝ) (hr : r ∈ Ioo 0 B) : |deriv g r| ≤ E / r ^ (a + 1) := by
    have hrDom : r ∈ Ioo 0 (min δ R) := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    have h := hSmall r hrDom
    rw [min_eq_left (hr.2.trans_le (min_le_right _ _)).le] at h
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hr.1 _)).2 (by simpa [mul_comm] using h)
  have hPlus (r : ℝ) (hr : r ∈ Ioo 0 B) :
      HasDerivAt (fun x => g x - barrier x) (deriv g r + E / r ^ (a + 1)) r := by
    simpa only [sub_neg_eq_add] using (hReg r hr).hasDerivAt.fun_sub (hDeriv r hr)
  have hMinus (r : ℝ) (hr : r ∈ Ioo 0 B) :
      HasDerivAt (fun x => -g x - barrier x) (-deriv g r + E / r ^ (a + 1)) r := by
    simpa only [sub_neg_eq_add, Pi.neg_apply] using (hReg r hr).hasDerivAt.neg.fun_sub (hDeriv r hr)
  have monotone_of_nonnegative (f f' : ℝ → ℝ)
      (hD : ∀ r ∈ Ioo 0 B, HasDerivAt f (f' r) r) (hn : ∀ r ∈ Ioo 0 B, 0 ≤ f' r) :
      MonotoneOn f (Ioo 0 B) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 B)
    · exact fun r hr => (hD r hr).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun r hr => (hD r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro r hr
      rw [(hD r hr).deriv]
      exact hn r hr
  have hMonoPlus := monotone_of_nonnegative _ _ hPlus (fun r hr =>
    by linarith [neg_abs_le (deriv g r), hBound r hr])
  have hMonoMinus := monotone_of_nonnegative _ _ hMinus (fun r hr => by
    linarith [le_abs_self (deriv g r), hBound r hr])
  have hControl (r : ℝ) (hr : r ∈ Ioo 0 b) : r ^ a * |g r| ≤ r ^ a * |g b| + E / a := by
    have hrB : r ∈ Ioo 0 B := ⟨hr.1, hr.2.trans hb.2⟩
    have hPlusAt := hMonoPlus hrB hb hr.2.le
    have hMinusAt := hMonoMinus hrB hb hr.2.le
    have hbPos : 0 ≤ barrier b := by dsimp [barrier]; positivity
    have hAbs : |g r| ≤ |g b| + barrier r := by
      apply abs_le.2
      exact ⟨by linarith [neg_abs_le (g b)], by linarith [le_abs_self (g b)]⟩
    have hCancel : r ^ a * barrier r = E / a := by
      dsimp [barrier]
      rw [mul_left_comm, ← Real.rpow_add hr.1, add_neg_cancel, Real.rpow_zero, mul_one]
    calc
      r ^ a * |g r| ≤ r ^ a * (|g b| + barrier r) :=
        mul_le_mul_of_nonneg_left hAbs (Real.rpow_nonneg hr.1.le _)
      _ = _ := by rw [mul_add, hCancel]
  have hLimit : Tendsto (fun r : ℝ => r ^ a * |g b| + E / a) (𝓝 0) (𝓝 (E / a)) := by
    have h := ((Real.continuousAt_rpow_const 0 a (Or.inr (zero_lt_one.trans ha).le)).tendsto.mul_const
      |g b|).add_const (E / a)
    simpa only [Real.zero_rpow (zero_lt_one.trans ha).ne', zero_mul, zero_add] using h
  have hEventually := hLimit.eventually
    (Iio_mem_nhds ((div_lt_iff₀ (zero_lt_one.trans ha)).2 (by simpa only [mul_one] using mul_lt_mul_of_pos_left ha hE)))
  obtain ⟨η, hη, hηBound⟩ := Metric.mem_nhds_iff.1 hEventually
  obtain ⟨r, hr, hWitness⟩ := hGap (min η b) (lt_min hη hb.1)
  have hrb : r ∈ Ioo 0 b := ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  have hrBall : r ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
    exact hr.2.trans_le (min_le_left _ _)
  have hrOne := hrb.2.trans (hb.2.trans_le (min_le_right _ _))
  rw [min_eq_left hrOne.le] at hWitness
  exact (hWitness.trans_le (hControl r hrb)).not_gt (hηBound hrBall)

/-- One positive error persists at arbitrarily small radii for both second radial
derivatives, weighted by powers 7/2 for density and 5/2 for inward speed. Each
witness has actual second derivatives in both flows for the field in question. -/
theorem bondi_second_radial_derivatives_critical_weight_obstruction (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀) :
    ∃ ε > 0, ∀ᶠ γ in 𝓝[<] (5 / 3 : ℝ), ∀ δ > 0,
      (∃ r ∈ Ioo 0 δ, DifferentiableAt ℝ (deriv (ρ γ)) r ∧ DifferentiableAt ℝ (deriv ρ₀) r ∧
        ε < (min r 1) ^ (7 / 2 : ℝ) * |deriv (deriv (ρ γ)) r - deriv (deriv ρ₀) r|) ∧
      (∃ r ∈ Ioo 0 δ, DifferentiableAt ℝ (deriv (v γ)) r ∧ DifferentiableAt ℝ (deriv v₀) r ∧
        ε < (min r 1) ^ (5 / 2 : ℝ) * |deriv (deriv (v γ)) r - deriv (deriv v₀) r|) := by
  obtain ⟨E, hE, hGaps⟩ := bondi_radial_derivatives_critical_weight_obstruction
    p ρ v ρ₀ v₀ hFamily hEndpoint
  have hEndSub (r : ℝ) (hr : 0 < r) :
      v₀ r ^ 2 < bondiSoundSq (5 / 3) p.c p.ρinf (ρ₀ r) := by
    obtain ⟨d, u, hD, hU, hFields, hFlux, hBern, _, hSub, _⟩ :=
      bondi_monatomic_classical_global_solution p
    have hKnown : IsBondiMonatomicCriticalFlow p d u := ⟨hD, hU, hFields, hFlux, hBern⟩
    obtain ⟨hd, hu⟩ := bondi_monatomic_critical_positive_axis_unique p ρ₀ v₀ d u hEndpoint hKnown
    rw [hd (mem_Ioi.mpr hr), hu (mem_Ioi.mpr hr)]
    exact hSub r hr
  have hEndSecond (r : ℝ) (hr : 0 < r) :=
    off_sonic_second_differentiable p (5 / 3) (by norm_num) _ ρ₀ v₀ r hr
      hEndpoint.2.2.1 hEndpoint.2.2.2.1
      (fun s hs => by
        rw [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num]
        linear_combination hEndpoint.2.2.2.2 s hs)
      (hEndSub r hr).ne
  refine ⟨E, hE, ?_⟩
  have hId : Tendsto (fun γ : ℝ => γ) (𝓝[<] (5 / 3 : ℝ)) (𝓝 (5 / 3 : ℝ)) :=
    nhdsWithin_le_nhds
  filter_upwards [hGaps, self_mem_nhdsWithin,
    hId.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 5 / 3))]
    with γ hGap (hγ₂ : γ < 5 / 3) (hγ₁ : 1 < γ)
  have hFlow := hFamily γ hγ₁ hγ₂
  let rs := p.G * p.M / (2 * ((2 / (5 - 3 * γ)) * p.c ^ 2))
  have hrs : 0 < rs := by
    dsimp [rs]
    have hDen : 0 < 5 - 3 * γ := by linarith
    positivity [p.hG, p.hM, p.hc]
  have hFields (r : ℝ) (hr : 0 < r) :
      0 < ρ γ r ∧ 0 < v γ r ∧ DifferentiableAt ℝ (ρ γ) r ∧ DifferentiableAt ℝ (v γ) r :=
    ⟨(hFlow.1 r hr).1, (hFlow.1 r hr).2,
      bondi_selected_polytropic_fields_differentiable p γ hγ₁ hγ₂ (ρ γ) (v γ) hFlow r hr⟩
  have hSecond (r : ℝ) (hr : r ∈ Ioo 0 rs) :=
    off_sonic_second_differentiable p γ hγ₁ _ (ρ γ) (v γ) r hr.1
      hFields hFlow.2.1 hFlow.2.2.1 (hFlow.2.2.2.1 r hr.1 hr.2).ne'
  intro δ hδ
  obtain ⟨rd, hrd, hD⟩ := derivative_gap_of_inner_gap (fun r => deriv (ρ γ) r - deriv ρ₀ r)
    (5 / 2) E rs (by norm_num) hE hrs
    (fun r hr => (hSecond r hr).1.sub (hEndSecond r hr.1).1)
    (fun η hη => (hGap η hη).1) δ hδ
  obtain ⟨rv, hrv, hV⟩ := derivative_gap_of_inner_gap (fun r => deriv (v γ) r - deriv v₀ r)
    (3 / 2) E rs (by norm_num) hE hrs
    (fun r hr => (hSecond r hr).2.sub (hEndSecond r hr.1).2)
    (fun η hη => (hGap η hη).2) δ hδ
  have hd := (hSecond rd ⟨hrd.1, hrd.2.trans_le (min_le_right δ rs)⟩).1
  have hu := (hSecond rv ⟨hrv.1, hrv.2.trans_le (min_le_right δ rs)⟩).2
  have hd₀ := (hEndSecond rd hrd.1).1
  have hu₀ := (hEndSecond rv hrv.1).2
  rw [deriv_fun_sub hd hd₀, show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num] at hD
  rw [deriv_fun_sub hu hu₀, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at hV
  exact ⟨⟨rd, ⟨hrd.1, hrd.2.trans_le (min_le_left δ rs)⟩, hd, hd₀, hD⟩,
    ⟨rv, ⟨hrv.1, hrv.2.trans_le (min_le_left δ rs)⟩, hu, hu₀, hV⟩⟩

end Coelestis.Astrophysics
