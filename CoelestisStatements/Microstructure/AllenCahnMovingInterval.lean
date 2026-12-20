import CoelestisStatements.Microstructure.AllenCahnIntervalComparison

/-!
# MK-14 · Parabolic comparison on a moving radial interval

On a continuous moving interval, prescribe nonpositive signed difference on
the initial slice and both moving boundaries. At a positive interior maximum,
the radial drift vanishes, diffusion is nonpositive and a backward time
direction is available even on the final slice. Exponential rescaling
then proves comparison. The diffusion and interior drift coefficients may
vary in time and radius, as in the radial Allen–Cahn equation on an annulus.
The statement assumes smooth subsolution and supersolution difference data.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Filter Set
open scoped Topology

/-- A one-sided parabolic inequality implies comparison on a moving interval. -/
theorem allenCahn_moving_interval_comparison (f : ℝ × ℝ → ℝ) (a b : ℝ → ℝ)
    (diffusion drift : ℝ × ℝ → ℝ) (T L : ℝ)
    (hT : 0 < T) (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ t ∈ Icc (0 : ℝ) T, a t < b t) (hDiffusion : ∀ p, 0 ≤ diffusion p)
    (hCont : Continuous f)
    (hTime : ∀ x, Differentiable ℝ (fun t => f (t, x)))
    (hSpace : ∀ t, Differentiable ℝ (fun x => f (t, x)))
    (hSecond : ∀ t, Differentiable ℝ (deriv (fun x => f (t, x))))
    (hInitial : ∀ x ∈ Icc (a 0) (b 0), f (0, x) ≤ 0)
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T, f (t, a t) ≤ 0 ∧ f (t, b t) ≤ 0)
    (hPDE : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo (a t) (b t), 0 < f (t, x) →
      deriv (fun s => f (s, x)) t ≤
        diffusion (t, x) * deriv (deriv (fun y => f (t, y))) x +
        drift (t, x) * deriv (fun y => f (t, y)) x + L * f (t, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (a t) (b t), f (t, x) ≤ 0 := by
  let S := {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Icc (a p.1) (b p.1)}
  let h := fun p : ℝ × ℝ => Real.exp (-(L + 1) * p.1) * f p
  let chart := fun p : ℝ × ℝ => (p.1, a p.1 + p.2 * (b p.1 - a p.1))
  have hC : Continuous h := by unfold h; fun_prop
  have hChart : Continuous chart := by unfold chart; fun_prop
  have hImage : chart '' (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) = S := by
    ext p
    constructor
    · rintro ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
      have hWidth := sub_pos.mpr (hab t ht)
      exact ⟨ht, by
        change a t ≤ a t + z * (b t - a t) ∧ a t + z * (b t - a t) ≤ b t
        constructor
        · linarith [mul_nonneg hz.1 hWidth.le]
        · linarith [mul_le_mul_of_nonneg_right hz.2 hWidth.le]⟩
    · rintro ⟨ht, hx⟩
      have hWidth := sub_pos.mpr (hab p.1 ht)
      refine ⟨(p.1, (p.2 - a p.1) / (b p.1 - a p.1)), ⟨ht, ?_⟩, ?_⟩
      · exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hWidth.le,
          (div_le_iff₀ hWidth).mpr (by linarith [hx.2])⟩
      · refine Prod.ext ?_ ?_
        · rfl
        change a p.1 + (p.2 - a p.1) / (b p.1 - a p.1) * (b p.1 - a p.1) = p.2
        rw [div_mul_cancel₀ _ hWidth.ne']
        ring
  have hCompact : IsCompact S := by
    rw [← hImage]
    exact (isCompact_Icc.prod isCompact_Icc).image hChart
  have hNonempty : S.Nonempty := ⟨(0, a 0), ⟨le_rfl, hT.le⟩,
    ⟨le_rfl, (hab 0 ⟨le_rfl, hT.le⟩).le⟩⟩
  obtain ⟨⟨t, x⟩, hp, hMax⟩ := hCompact.exists_isMaxOn hNonempty hC.continuousOn
  intro t₀ ht₀ x₀ hx₀
  by_contra! hPos
  have hPosMax : 0 < h (t, x) :=
    (mul_pos (Real.exp_pos _) hPos).trans_le (hMax (show (t₀, x₀) ∈ S from ⟨ht₀, hx₀⟩))
  have hFPos : 0 < f (t, x) := pos_of_mul_pos_right hPosMax (Real.exp_pos _).le
  have ht : t ∈ Ioc (0 : ℝ) T := by
    refine ⟨lt_of_le_of_ne hp.1.1 ?_, hp.1.2⟩
    intro he
    subst t
    exact (not_lt_of_ge (hInitial x hp.2)) hFPos
  have hx : x ∈ Ioo (a t) (b t) := by
    refine ⟨lt_of_le_of_ne hp.2.1 ?_, lt_of_le_of_ne hp.2.2 ?_⟩
    · intro he
      exact (not_lt_of_ge (hBoundary t hp.1).1) (by simpa only [he] using hFPos)
    · intro he
      exact (not_lt_of_ge (hBoundary t hp.1).2) (by simpa only [← he] using hFPos)
  have hOpen : IsOpen {s : ℝ | a s < x ∧ x < b s} :=
    (isOpen_lt ha continuous_const).inter (isOpen_lt continuous_const hb)
  have hInterior : ∀ᶠ s : ℝ in 𝓝 t, a s < x ∧ x < b s := hOpen.mem_nhds hx
  have hTimeMax : IsLocalMaxOn (fun s => h (s, x)) (Icc 0 T) t := by
    change ∀ᶠ s in 𝓝[Icc 0 T] t, h (s, x) ≤ h (t, x)
    filter_upwards [hInterior.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hst
    exact hMax (show (s, x) ∈ S from ⟨hst, hs.1.le, hs.2.le⟩)
  have hCone : -t ∈ posTangentConeAt (Icc (0 : ℝ) T) t := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [add_neg_cancel, segment_eq_uIcc, uIcc_comm, uIcc_of_le ht.1.le]
    exact Icc_subset_Icc_right ht.2
  have hExpDeriv : HasDerivAt (fun s : ℝ => Real.exp (-(L + 1) * s))
      (Real.exp (-(L + 1) * t) * (-(L + 1))) t := by
    simpa using (((hasDerivAt_id' t).const_mul (-(L + 1))).exp)
  have hDt := hTimeMax.hasFDerivWithinAt_nonpos
    (hExpDeriv.mul (hTime x t).hasDerivAt).hasFDerivAt.hasFDerivWithinAt hCone
  have hTimeSign : 0 ≤ deriv (fun s => f (s, x)) t - (L + 1) * f (t, x) := by
    change (-t) • (Real.exp (-(L + 1) * t) * (-(L + 1)) * f (t, x) +
      Real.exp (-(L + 1) * t) * deriv (fun s => f (s, x)) t) ≤ 0 at hDt
    rw [smul_eq_mul] at hDt
    rw [show Real.exp (-(L + 1) * t) * (-(L + 1)) * f (t, x) +
      Real.exp (-(L + 1) * t) * deriv (fun s => f (s, x)) t =
      Real.exp (-(L + 1) * t) * (deriv (fun s => f (s, x)) t - (L + 1) * f (t, x)) by ring] at hDt
    by_contra! hNeg
    exact (not_lt_of_ge hDt) (mul_pos_of_neg_of_neg (neg_neg_of_pos ht.1)
      (mul_neg_of_pos_of_neg (Real.exp_pos _) hNeg))
  have hSpaceMaxOn : IsMaxOn (fun y => h (t, y)) (Icc (a t) (b t)) x :=
    fun y hy => hMax (show (t, y) ∈ S from ⟨hp.1, hy⟩)
  have hSpaceMax := hSpaceMaxOn.isLocalMaxOn.isLocalMax (Icc_mem_nhds hx.1 hx.2)
  have hSpaceDeriv :
      deriv (fun y => h (t, y)) =
        fun y => Real.exp (-(L + 1) * t) * deriv (fun z => f (t, z)) y := by
    funext y
    change deriv (fun z => Real.exp (-(L + 1) * t) * f (t, z)) y = _
    exact deriv_const_mul _ (hSpace t y)
  have hZero := hSpaceMax.deriv_eq_zero
  rw [hSpaceDeriv] at hZero
  have hDrift := (mul_eq_zero.mp hZero).resolve_left (Real.exp_pos _).ne'
  have hSpaceSign := allenCahn_second_derivative_nonpos hSpaceMax
    (hC.comp (continuous_const.prodMk continuous_id)).continuousAt
  rw [hSpaceDeriv, deriv_const_mul _ (hSecond t x)] at hSpaceSign
  have hLap := nonpos_of_mul_nonpos_right hSpaceSign (Real.exp_pos _)
  have hIneq := hPDE t ht x hx hFPos
  rw [hDrift, mul_zero, add_zero] at hIneq
  linarith [mul_nonpos_of_nonneg_of_nonpos (hDiffusion (t, x)) hLap]

end Coelestis.Microstructure
