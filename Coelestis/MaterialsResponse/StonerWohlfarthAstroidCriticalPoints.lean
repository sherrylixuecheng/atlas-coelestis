import Mathlib
import Stoodfast.Materials.Magnetism

/-!
# Stoner–Wohlfarth critical points: the astroid as the degeneracy locus (MR-16)

Setting: a coherently rotating single-domain particle with uniaxial anisotropy `K > 0` and
saturation magnetization `Mₛ` in a field `H` at angle `ψ` to the easy axis. The energy density
`K sin²θ - μ₀ Mₛ H cos(θ - ψ)` equals `2K` times the reduced energy
`e(θ) = sin²θ / 2 - h_x cos θ - h_y sin θ`, where `(h_x, h_y) = μ₀ Mₛ H (cos ψ, sin ψ) / (2K)` is
the field in units of the anisotropy field `H_K = 2K / (μ₀ Mₛ)` (`sw_energy_reduced`).
`swTorque` and `swStiffness` are `e'` and `e''` (`swEnergy_hasDerivAt`, `swTorque_hasDerivAt`).

Proved, for every reduced field `(h_x, h_y)` and angle `θ`:
* `sw_degenerate_iff`: `θ` is a degenerate critical point (`e' = e'' = 0`) exactly when
  `(h_x, h_y) = (-cos³θ, sin³θ)`, the parametrized astroid.
* `sw_degenerate_on_astroid`: such a field satisfies `(h_x² + h_y² - 1)³ + 27 h_x² h_y² = 0`,
  the polynomial form of `|h_x|^{2/3} + |h_y|^{2/3} = 1`.
* `sw_critical_nondegenerate_off_astroid`: off the astroid every critical point is
  nondegenerate (`e'' ≠ 0`), so each critical point is a strict local minimum or maximum and the
  number of critical points can change only when the field crosses the astroid.
* `sw_astroid_not_isLocalMin`, `sw_astroid_not_isLocalMax`: at an oblique astroid field
  (`sin θ cos θ ≠ 0`, i.e. `h_x h_y ≠ 0`) the degenerate critical point is neither a local minimum
  nor a local maximum. The metastable minimum that merges into it at the switching field has
  disappeared: the energy decreases on one side of it.

Proof sketch: `e' = e'' = 0` is a linear system in `(h_x, h_y)` with rotation-matrix coefficients.
At the astroid field the exact energy difference is
`e(θ + d) - e(θ) = (1 - cos d)(-sin d sin θ cos θ - (1 - cos d) cos 2θ / 2)`, whose sign is that of
`-d sin θ cos θ` for small `d`; the path `d = arcsin (t sin θ cos θ)` makes this explicit.

The identification of `H_sw(ψ)` of MR-16.1 with the field at which the metastable branch
disappears is proved in the appended section at the end of this file.
Not covered (remaining gap): the count of critical points on the circle, four strictly inside
the astroid and two strictly outside. Axis fields
(`h_x h_y = 0`) on the astroid are excluded; MR-24 treats the easy axis.
Catalogue id: MR-16 (remaining gap, partial). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.MaterialsResponse

/-- Reduced Stoner–Wohlfarth energy `sin²θ / 2 - h_x cos θ - h_y sin θ` (units of `2K`). -/
noncomputable def swEnergy (hx hy θ : ℝ) : ℝ :=
  Real.sin θ ^ 2 / 2 - hx * Real.cos θ - hy * Real.sin θ

/-- Reduced torque `e'(θ)`. -/
noncomputable def swTorque (hx hy θ : ℝ) : ℝ :=
  Real.sin θ * Real.cos θ + hx * Real.sin θ - hy * Real.cos θ

/-- Reduced stiffness `e''(θ)`. -/
noncomputable def swStiffness (hx hy θ : ℝ) : ℝ :=
  Real.cos θ ^ 2 - Real.sin θ ^ 2 + hx * Real.cos θ + hy * Real.sin θ

/-- The physical energy density is `2K` times the reduced energy at the reduced field. -/
theorem sw_energy_reduced {K μ₀ Mₛ H ψ hx hy : ℝ}
    (hhx : hx * (2 * K) = μ₀ * Mₛ * H * Real.cos ψ)
    (hhy : hy * (2 * K) = μ₀ * Mₛ * H * Real.sin ψ) (θ : ℝ) :
    2 * K * swEnergy hx hy θ = K * Real.sin θ ^ 2 - μ₀ * Mₛ * H * Real.cos (θ - ψ) := by
  simp only [swEnergy, Real.cos_sub]
  linear_combination (-Real.cos θ) * hhx + (-Real.sin θ) * hhy

theorem swEnergy_hasDerivAt (hx hy θ : ℝ) :
    HasDerivAt (swEnergy hx hy) (swTorque hx hy θ) θ := by
  have h := ((((Real.hasDerivAt_sin θ).fun_mul (Real.hasDerivAt_sin θ)).div_const 2).fun_sub
    ((Real.hasDerivAt_cos θ).const_mul hx)).fun_sub ((Real.hasDerivAt_sin θ).const_mul hy)
  have hfun : swEnergy hx hy =
      fun y => Real.sin y * Real.sin y / 2 - hx * Real.cos y - hy * Real.sin y := by
    funext y
    simp only [swEnergy]
    ring
  rw [hfun]
  exact h.congr_deriv (by simp only [swTorque]; ring)

theorem swTorque_hasDerivAt (hx hy θ : ℝ) :
    HasDerivAt (swTorque hx hy) (swStiffness hx hy θ) θ := by
  have h := (((Real.hasDerivAt_sin θ).fun_mul (Real.hasDerivAt_cos θ)).fun_add
    ((Real.hasDerivAt_sin θ).const_mul hx)).fun_sub ((Real.hasDerivAt_cos θ).const_mul hy)
  have hfun : swTorque hx hy =
      fun y => Real.sin y * Real.cos y + hx * Real.sin y - hy * Real.cos y := by
    funext y
    simp only [swTorque]
  rw [hfun]
  exact h.congr_deriv (by simp only [swStiffness]; ring)

/-- **Degenerate critical points lie on the astroid.** `e'(θ) = e''(θ) = 0` exactly when the
reduced field is `(-cos³θ, sin³θ)`. -/
theorem sw_degenerate_iff (hx hy θ : ℝ) :
    swTorque hx hy θ = 0 ∧ swStiffness hx hy θ = 0 ↔
      hx = -Real.cos θ ^ 3 ∧ hy = Real.sin θ ^ 3 := by
  have hP := Real.sin_sq_add_cos_sq θ
  simp only [swTorque, swStiffness]
  constructor
  · rintro ⟨hT, hK⟩
    constructor
    · linear_combination Real.sin θ * hT + Real.cos θ * hK - hx * hP
    · linear_combination (-Real.cos θ) * hT + Real.sin θ * hK - hy * hP
  · rintro ⟨rfl, rfl⟩
    constructor
    · linear_combination (-(Real.sin θ * Real.cos θ)) * hP
    · linear_combination (-(Real.cos θ ^ 2 - Real.sin θ ^ 2)) * hP

/-- A field carrying a degenerate critical point satisfies the astroid equation
`(h_x² + h_y² - 1)³ + 27 h_x² h_y² = 0`. -/
theorem sw_degenerate_on_astroid {hx hy θ : ℝ} (hT : swTorque hx hy θ = 0)
    (hK : swStiffness hx hy θ = 0) :
    (hx ^ 2 + hy ^ 2 - 1) ^ 3 + 27 * hx ^ 2 * hy ^ 2 = 0 := by
  obtain ⟨rfl, rfl⟩ := (sw_degenerate_iff hx hy θ).mp ⟨hT, hK⟩
  have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have key : ∀ c s : ℝ, s = 1 - c →
      (c ^ 3 + s ^ 3 - 1) ^ 3 + 27 * c ^ 3 * s ^ 3 = 0 := by
    intro c s h
    subst h
    ring
  linear_combination key (Real.cos θ ^ 2) (Real.sin θ ^ 2) hs2

/-- **Off the astroid all critical points are nondegenerate.** -/
theorem sw_critical_nondegenerate_off_astroid {hx hy θ : ℝ}
    (hOff : (hx ^ 2 + hy ^ 2 - 1) ^ 3 + 27 * hx ^ 2 * hy ^ 2 ≠ 0)
    (hT : swTorque hx hy θ = 0) : swStiffness hx hy θ ≠ 0 := by
  intro hK
  exact hOff (sw_degenerate_on_astroid hT hK)

/-- Exact energy change near the degenerate point at the astroid field. -/
private lemma sw_astroid_energy_diff (θ d : ℝ) :
    swEnergy (-Real.cos θ ^ 3) (Real.sin θ ^ 3) (θ + d) -
        swEnergy (-Real.cos θ ^ 3) (Real.sin θ ^ 3) θ =
      (1 - Real.cos d) * (-(Real.sin d * (Real.sin θ * Real.cos θ)) -
        (1 - Real.cos d) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) / 2) := by
  simp only [swEnergy, Real.sin_add, Real.cos_add]
  linear_combination (Real.cos d * Real.cos θ ^ 2 - Real.cos d * Real.sin θ ^ 2 -
      Real.sin d * Real.cos θ * Real.sin θ - Real.cos θ ^ 2 + Real.sin θ ^ 2) *
      Real.sin_sq_add_cos_sq θ + (Real.cos θ ^ 2 / 2) * Real.sin_sq_add_cos_sq d

/-- Along `d = arcsin (t sin θ cos θ)` with `0 < |t| < 1`, the energy change has the sign of
`-t`. -/
private lemma sw_astroid_path (θ t : ℝ) (hOblique : Real.sin θ * Real.cos θ ≠ 0)
    (ht0 : t ≠ 0) (ht1 : t ^ 2 < 1) :
    t * (swEnergy (-Real.cos θ ^ 3) (Real.sin θ ^ 3)
        (θ + Real.arcsin (t * (Real.sin θ * Real.cos θ))) -
      swEnergy (-Real.cos θ ^ 3) (Real.sin θ ^ 3) θ) < 0 := by
  have hP := Real.sin_sq_add_cos_sq θ
  have hPsq : (Real.sin θ ^ 2 + Real.cos θ ^ 2) ^ 2 = 1 := by
    rw [hP]
    norm_num
  have hk4 : (Real.sin θ * Real.cos θ) ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (Real.sin θ ^ 2 - Real.cos θ ^ 2)]
  have hy2 : (t * (Real.sin θ * Real.cos θ)) ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1.le) (sq_nonneg (Real.sin θ * Real.cos θ))]
  have hy2pos : 0 < (t * (Real.sin θ * Real.cos θ)) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero ht0 hOblique)
  have hyle : t * (Real.sin θ * Real.cos θ) ≤ 1 := by nlinarith
  have hyge : -1 ≤ t * (Real.sin θ * Real.cos θ) := by nlinarith
  have hS := Real.sin_arcsin hyge hyle
  have hCnn := Real.cos_arcsin_nonneg (t * (Real.sin θ * Real.cos θ))
  have hPd := Real.sin_sq_add_cos_sq (Real.arcsin (t * (Real.sin θ * Real.cos θ)))
  rw [hS] at hPd
  rw [sw_astroid_energy_diff, hS]
  generalize Real.cos (Real.arcsin (t * (Real.sin θ * Real.cos θ))) = C at hCnn hPd ⊢
  have hC1 : C < 1 := by nlinarith [mul_self_nonneg (C - 1)]
  have hCge : 1 - C ≤ (t * (Real.sin θ * Real.cos θ)) ^ 2 := by
    nlinarith [mul_nonneg hCnn (sub_nonneg.mpr hC1.le)]
  have hw2 : (Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (Real.sin θ * Real.cos θ)]
  have htw : (t * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) ^ 2 < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hw2 (sq_nonneg t)]
  have hw : 0 ≤ 1 + t * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by nlinarith
  have ha : 0 < 1 - C := sub_pos.mpr hC1
  have h1 : 0 ≤ (1 - C) * ((1 - C) * (1 + t * (Real.cos θ ^ 2 - Real.sin θ ^ 2))) :=
    mul_nonneg ha.le (mul_nonneg ha.le hw)
  have h2 : 0 ≤ (1 - C) * ((t * (Real.sin θ * Real.cos θ)) ^ 2 - (1 - C)) :=
    mul_nonneg ha.le (sub_nonneg.mpr hCge)
  have h3 : 0 < (1 - C) * (t * (Real.sin θ * Real.cos θ)) ^ 2 := mul_pos ha hy2pos
  linarith

private lemma sw_path_tendsto (θ k : ℝ) :
    Tendsto (fun t : ℝ => θ + Real.arcsin (t * k)) (𝓝 0) (𝓝 θ) := by
  have hc : Continuous (fun t : ℝ => θ + Real.arcsin (t * k)) := by fun_prop
  have h := hc.tendsto 0
  simpa only [zero_mul, Real.arcsin_zero, add_zero] using h

/-- **At an oblique astroid field the degenerate critical point is not a local minimum.** -/
theorem sw_astroid_not_isLocalMin (θ : ℝ) (hOblique : Real.sin θ * Real.cos θ ≠ 0) :
    ¬ IsLocalMin (swEnergy (-Real.cos θ ^ 3) (Real.sin θ ^ 3)) θ := by
  intro hmin
  have hmin' : ∀ᶠ y in 𝓝 θ, swEnergy (-Real.cos θ ^ 3) (Real.sin θ ^ 3) θ ≤
      swEnergy (-Real.cos θ ^ 3) (Real.sin θ ^ 3) y := hmin
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), swEnergy (-Real.cos θ ^ 3) (Real.sin θ ^ 3) θ ≤
      swEnergy (-Real.cos θ ^ 3) (Real.sin θ ^ 3)
        (θ + Real.arcsin (t * (Real.sin θ * Real.cos θ))) :=
    ((sw_path_tendsto θ (Real.sin θ * Real.cos θ)).mono_left nhdsWithin_le_nhds).eventually hmin'
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, hle, ht1, ht0⟩ := (hev.and (hlt.and hpos)).exists
  have hpath := sw_astroid_path θ t hOblique ht0.ne' (by nlinarith)
  exact absurd hpath (not_lt.mpr (mul_nonneg ht0.le (sub_nonneg.mpr hle)))

/-- **At an oblique astroid field the degenerate critical point is not a local maximum.** -/
theorem sw_astroid_not_isLocalMax (θ : ℝ) (hOblique : Real.sin θ * Real.cos θ ≠ 0) :
    ¬ IsLocalMax (swEnergy (-Real.cos θ ^ 3) (Real.sin θ ^ 3)) θ := by
  intro hmax
  have hmax' : ∀ᶠ y in 𝓝 θ, swEnergy (-Real.cos θ ^ 3) (Real.sin θ ^ 3) y ≤
      swEnergy (-Real.cos θ ^ 3) (Real.sin θ ^ 3) θ := hmax
  have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), swEnergy (-Real.cos θ ^ 3) (Real.sin θ ^ 3)
        (θ + Real.arcsin (t * (Real.sin θ * Real.cos θ))) ≤
      swEnergy (-Real.cos θ ^ 3) (Real.sin θ ^ 3) θ :=
    ((sw_path_tendsto θ (Real.sin θ * Real.cos θ)).mono_left nhdsWithin_le_nhds).eventually hmax'
  have hgt : ∀ᶠ t in 𝓝[<] (0 : ℝ), -1 < t :=
    (eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hneg : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
  obtain ⟨t, hle, ht1, ht0⟩ := (hev.and (hgt.and hneg)).exists
  have hpath := sw_astroid_path θ t hOblique ht0.ne (by nlinarith)
  linarith [mul_nonneg (neg_nonneg_of_nonpos ht0.le) (sub_nonneg.mpr hle)]

end Coelestis.MaterialsResponse

-- ==== appended: R-DF18-MR13-16-44 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## The switching field as the end of the metastable branch (MR-16 restore)

Setting as above, in physical units through Stoodfast's `energy`, `dEnergy`, `d2Energy` and
`switchingField` (MR-16.1), for a field at angle `0 < ψ < π/2` to the easy axis. The metastable
branch is the local minimum continued from the reversed state `θ = π` at zero field; for a field
`H > 0` it lies in the second quadrant `π/2 < θ < π`, opposite the stable minimum near `ψ`.

Proved: for `0 < H < H_sw` the energy has a local minimum `θ ∈ (π/2, π)`; for `H ≥ H_sw` it has
no local minimum in `[π/2, π]`; hence `H_sw` is the least positive field at which the
second-quadrant (metastable) minimum is absent.

Proof sketch: with `a = cos^{1/3}ψ`, `b = sin^{1/3}ψ`, `r = √(a² + b²)`, `μ₀ Mₛ H_sw = 2K/r³`.
On the second quadrant, writing `s = sin θ`, `C = −cos θ`, the inequality
`s a³ + C b³ ≥ r³ s C` (from `(a − C r)²(2a + C r) ≥ 0` and its partner) makes the torque
nonnegative for `H ≥ H_sw`; a local minimum there would then be a degenerate critical point,
which `sw_degenerate_iff` puts on the astroid and `sw_astroid_not_isLocalMin` excludes. Below
`H_sw` the torque is negative at the critical angle `θ_c = arccos(−a/r)` and positive at `π`,
so the minimum of the energy on `[θ_c, π]` is interior.

Not covered: the global critical-point count (four inside the astroid, two outside), the
hysteresis loop as a whole, `ψ` outside `(0, π/2)`, demagnetizing and thermal effects.
-/

namespace Coelestis.MaterialsResponse

open Stoodfast.Materials.Magnetism


/-- An interior minimum: if `f' a < 0 < f' b` then `f` has a local minimum strictly between. -/
private lemma exists_isLocalMin_of_deriv_neg_pos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (ha : f' a < 0) (hb : 0 < f' b) :
    ∃ c ∈ Set.Ioo a b, IsLocalMin f c := by
  have hcont : ContinuousOn f (Set.Icc a b) := fun x _ => (hf x).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hab.le) hcont
  have hca : c ≠ a := by
    rintro rfl
    have hev := ((hf c).tendsto_slope_zero_right.eventually (gt_mem_nhds ha)).and
      (Ioo_mem_nhdsGT (sub_pos.2 hab))
    obtain ⟨t, hneg, ht⟩ := hev.exists
    have hmem : c + t ∈ Set.Icc c b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hle : f c ≤ f (c + t) := hmin hmem
    simp only [smul_eq_mul] at hneg
    have : f (c + t) - f c < 0 := by
      by_contra hcon
      replace hcon := le_of_not_gt hcon
      have := mul_nonneg (inv_nonneg.2 ht.1.le) hcon
      linarith
    linarith
  have hcb : c ≠ b := by
    rintro rfl
    have hev := ((hf c).tendsto_slope_zero_left.eventually (lt_mem_nhds hb)).and
      (Ioo_mem_nhdsLT (neg_lt_zero.2 (sub_pos.2 hab)))
    obtain ⟨t, hpos, ht⟩ := hev.exists
    have hmem : c + t ∈ Set.Icc a c := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hle : f c ≤ f (c + t) := hmin hmem
    simp only [smul_eq_mul] at hpos
    have : f (c + t) - f c < 0 := by
      by_contra hcon
      replace hcon := le_of_not_gt hcon
      have := mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 ht.2.le) hcon
      linarith
    linarith
  have hcI : c ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hc.1 (Ne.symm hca), lt_of_le_of_ne hc.2 hcb⟩
  exact ⟨c, hcI, hmin.isLocalMin (Icc_mem_nhds hcI.1 hcI.2)⟩

/-- The Stoner–Wohlfarth switching field in terms of `a = cos^{1/3}ψ`, `b = sin^{1/3}ψ`. -/
private lemma sw_switchingField_eq {K μ₀ Mₛ ψ : ℝ} (hμ : 0 < μ₀) (hM : 0 < Mₛ)
    (hc : 0 < Real.cos ψ) (hs : 0 < Real.sin ψ) :
    μ₀ * Mₛ * switchingField K μ₀ Mₛ ψ =
      2 * K / √((Real.cos ψ ^ (1 / 3 : ℝ)) ^ 2 + (Real.sin ψ ^ (1 / 3 : ℝ)) ^ 2) ^ 3 := by
  unfold switchingField
  rw [rpow_two_thirds hc.le, rpow_two_thirds hs.le, rpow_three_halves (by positivity)]
  field_simp

/-- **Second-quadrant torque bound.** For `H ≥ H_sw` and `θ ∈ [π/2, π]` the torque is
nonnegative. -/
private lemma sw_dEnergy_nonneg {K μ₀ Mₛ ψ H θ : ℝ} (hK : 0 < K) (hμ : 0 < μ₀) (hM : 0 < Mₛ)
    (hψ : ψ ∈ Set.Ioo 0 (Real.pi / 2)) (hHsw : switchingField K μ₀ Mₛ ψ ≤ H)
    (hs : 0 ≤ Real.sin θ) (hc : Real.cos θ ≤ 0) : 0 ≤ dEnergy K μ₀ Mₛ H ψ θ := by
  obtain ⟨h0, h1⟩ := hψ
  have hcψ : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsψ : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hsw := sw_switchingField_eq (K := K) hμ hM hcψ hsψ
  set a := Real.cos ψ ^ (1 / 3 : ℝ) with ha
  set b := Real.sin ψ ^ (1 / 3 : ℝ) with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos hcψ _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hsψ _
  have ha3 : a ^ 3 = Real.cos ψ := cube_rpow_third hcψ.le
  have hb3 : b ^ 3 = Real.sin ψ := cube_rpow_third hsψ.le
  set r := √(a ^ 2 + b ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  set s := Real.sin θ
  set C := -Real.cos θ
  have hC : 0 ≤ C := by simp only [C]; linarith
  have hsC : s ^ 2 + C ^ 2 = 1 := by simp only [s, C]; rw [neg_sq]; exact Real.sin_sq_add_cos_sq θ
  -- AM-GM: `s a³ + C b³ ≥ r³ s C` on the unit circle.
  have h1 : 0 ≤ s * ((a - C * r) ^ 2 * (2 * a + C * r)) := by positivity
  have h2 : 0 ≤ C * ((b - s * r) ^ 2 * (2 * b + s * r)) := by positivity
  have hkey : 2 * (s * a ^ 3 + C * b ^ 3 - r ^ 3 * s * C) =
      s * ((a - C * r) ^ 2 * (2 * a + C * r)) + C * ((b - s * r) ^ 2 * (2 * b + s * r)) := by
    linear_combination (-3 * r * s * C) * hr2 + (-(r ^ 3 * s * C)) * hsC
  have hAMGM : r ^ 3 * s * C ≤ s * a ^ 3 + C * b ^ 3 := by linarith
  have hsin : 0 ≤ Real.sin (θ - ψ) := by
    rw [Real.sin_sub, ← ha3, ← hb3]
    have : Real.sin θ * a ^ 3 - Real.cos θ * b ^ 3 = s * a ^ 3 + C * b ^ 3 := by
      simp only [s, C]; ring
    rw [this]; positivity
  have hHge : 2 * K / r ^ 3 ≤ μ₀ * Mₛ * H := by
    rw [← hsw]; exact mul_le_mul_of_nonneg_left hHsw (by positivity)
  unfold dEnergy
  have hmono : 2 * K / r ^ 3 * Real.sin (θ - ψ) ≤ μ₀ * Mₛ * H * Real.sin (θ - ψ) :=
    mul_le_mul_of_nonneg_right hHge hsin
  have hbase : 0 ≤ 2 * K * Real.sin θ * Real.cos θ + 2 * K / r ^ 3 * Real.sin (θ - ψ) := by
    rw [Real.sin_sub, ← ha3, ← hb3]
    have : 2 * K * Real.sin θ * Real.cos θ + 2 * K / r ^ 3 *
        (Real.sin θ * a ^ 3 - Real.cos θ * b ^ 3) =
        2 * K / r ^ 3 * (s * a ^ 3 + C * b ^ 3 - r ^ 3 * s * C) := by
      simp only [s, C]; field_simp; ring
    rw [this]
    exact mul_nonneg (by positivity) (by linarith)
  linarith

/-- The critical angle `θ_c ∈ (π/2, π)` at which the torque vanishes at `H_sw`; below `H_sw`
the torque there is negative. -/
private lemma sw_exists_negative_torque {K μ₀ Mₛ ψ : ℝ} (hμ : 0 < μ₀)
    (hM : 0 < Mₛ) (hψ : ψ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ θc ∈ Set.Ioo (Real.pi / 2) Real.pi, ∀ H, H < switchingField K μ₀ Mₛ ψ →
      dEnergy K μ₀ Mₛ H ψ θc < 0 := by
  obtain ⟨h0, h1⟩ := hψ
  have hcψ : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsψ : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hsw := sw_switchingField_eq (K := K) hμ hM hcψ hsψ
  set a := Real.cos ψ ^ (1 / 3 : ℝ) with ha
  set b := Real.sin ψ ^ (1 / 3 : ℝ) with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos hcψ _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hsψ _
  have ha3 : a ^ 3 = Real.cos ψ := cube_rpow_third hcψ.le
  have hb3 : b ^ 3 = Real.sin ψ := cube_rpow_third hsψ.le
  set r := √(a ^ 2 + b ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have har : a / r < 1 := by
    rw [div_lt_one hr0]
    exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  set θc := Real.arccos (-(a / r)) with hθc
  have har0 : 0 < a / r := by positivity
  have hcos : Real.cos θc = -(a / r) := Real.cos_arccos (by linarith) (by linarith)
  have hsin : Real.sin θc = b / r := by
    rw [hθc, Real.sin_arccos, neg_sq,
      show 1 - (a / r) ^ 2 = (b / r) ^ 2 by field_simp; linarith,
      Real.sqrt_sq (by positivity)]
  refine ⟨θc, ⟨?_, ?_⟩, ?_⟩
  · by_contra hle
    replace hle := le_of_not_gt hle
    have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.arccos_nonneg (-(a / r)), Real.pi_pos],
      hle⟩
    linarith
  · refine lt_of_le_of_ne (Real.arccos_le_pi _) fun heq => ?_
    have : Real.cos θc = -1 := by rw [heq, Real.cos_pi]
    linarith
  · intro H hH
    have hlt : μ₀ * Mₛ * H < 2 * K / r ^ 3 := by
      rw [← hsw]; exact mul_lt_mul_of_pos_left hH (by positivity)
    have heq : dEnergy K μ₀ Mₛ H ψ θc = a * b * r * (μ₀ * Mₛ * H - 2 * K / r ^ 3) := by
      unfold dEnergy
      rw [Real.sin_sub, hcos, hsin, ← ha3, ← hb3]
      field_simp
      linear_combination (-(r * μ₀ * Mₛ * H)) * hr2
    rw [heq]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- **The metastable minimum exists below the switching field.** -/
theorem sw_metastable_minimum_of_lt_switchingField {K μ₀ Mₛ ψ H : ℝ}
    (hμ : 0 < μ₀) (hM : 0 < Mₛ) (hψ : ψ ∈ Set.Ioo 0 (Real.pi / 2)) (hH : 0 < H)
    (hHsw : H < switchingField K μ₀ Mₛ ψ) :
    ∃ θ ∈ Set.Ioo (Real.pi / 2) Real.pi, IsLocalMin (energy K μ₀ Mₛ H ψ) θ := by
  obtain ⟨θc, hθc, hneg⟩ := sw_exists_negative_torque (K := K) hμ hM hψ
  have hπ : 0 < dEnergy K μ₀ Mₛ H ψ Real.pi := by
    have hsψ : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 (by linarith [hψ.2, Real.pi_pos])
    unfold dEnergy
    rw [Real.sin_pi, Real.sin_pi_sub]
    simp only [mul_zero, zero_mul, zero_add]
    positivity
  obtain ⟨θ, hθ, hmin⟩ := exists_isLocalMin_of_deriv_neg_pos hθc.2
    (fun x => hasDerivAt_energy K μ₀ Mₛ H ψ x) (hneg H hHsw) hπ
  exact ⟨θ, ⟨hθc.1.trans hθ.1, hθ.2⟩, hmin⟩

/-- **The metastable minimum is absent from the switching field on.** -/
theorem sw_no_metastable_minimum_of_switchingField_le {K μ₀ Mₛ ψ H : ℝ} (hK : 0 < K)
    (hμ : 0 < μ₀) (hM : 0 < Mₛ) (hψ : ψ ∈ Set.Ioo 0 (Real.pi / 2))
    (hHsw : switchingField K μ₀ Mₛ ψ ≤ H) :
    ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, ¬ IsLocalMin (energy K μ₀ Mₛ H ψ) θ := by
  intro θ hθ hmin
  obtain ⟨h0, h1⟩ := hψ
  have hcψ : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsψ : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hHsw0 : 0 < switchingField K μ₀ Mₛ ψ := by
    have := sw_switchingField_eq (K := K) hμ hM hcψ hsψ
    have hpos : 0 < μ₀ * Mₛ * switchingField K μ₀ Mₛ ψ := by
      rw [this]
      have : 0 < √((Real.cos ψ ^ (1 / 3 : ℝ)) ^ 2 + (Real.sin ψ ^ (1 / 3 : ℝ)) ^ 2) :=
        Real.sqrt_pos.2 (by positivity [Real.rpow_pos_of_pos hcψ (1 / 3 : ℝ)])
      positivity
    exact pos_of_mul_pos_right hpos (by positivity)
  have hH : 0 < H := hHsw0.trans_le hHsw
  have hT : dEnergy K μ₀ Mₛ H ψ θ = 0 := hmin.hasDerivAt_eq_zero (hasDerivAt_energy _ _ _ _ _ θ)
  -- The endpoints carry a nonzero torque.
  rcases eq_or_lt_of_le hθ.1 with hθ0 | hθ0
  · subst hθ0
    have : 0 < dEnergy K μ₀ Mₛ H ψ (Real.pi / 2) := by
      unfold dEnergy
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two_sub]
      simp only [mul_zero, zero_add]
      positivity
    linarith
  rcases eq_or_lt_of_le hθ.2 with hθ1 | hθ1
  · subst hθ1
    have : 0 < dEnergy K μ₀ Mₛ H ψ Real.pi := by
      unfold dEnergy
      rw [Real.sin_pi, Real.sin_pi_sub]
      simp only [mul_zero, zero_mul, zero_add]
      positivity
    linarith
  -- Interior: the torque is nonnegative near `θ` and vanishes at `θ`, so the stiffness vanishes.
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hθ1
  have hcθ : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hθ0 (by linarith)
  have hTmin : IsLocalMin (dEnergy K μ₀ Mₛ H ψ) θ := by
    filter_upwards [Ioo_mem_nhds hθ0 hθ1] with x hx
    rw [hT]
    exact sw_dEnergy_nonneg hK hμ hM ⟨h0, h1⟩ hHsw
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos, hx.1]) hx.2.le)
      (Real.cos_nonpos_of_pi_div_two_le_of_le hx.1.le (by linarith [hx.2]))
  have hK2 : d2Energy K μ₀ Mₛ H ψ θ = 0 :=
    hTmin.hasDerivAt_eq_zero (hasDerivAt_dEnergy _ _ _ _ _ θ)
  -- Pass to the reduced field.
  set hx := μ₀ * Mₛ * H * Real.cos ψ / (2 * K) with hhxdef
  set hy := μ₀ * Mₛ * H * Real.sin ψ / (2 * K) with hhydef
  have hhx : hx * (2 * K) = μ₀ * Mₛ * H * Real.cos ψ := by
    simp only [hhxdef]; field_simp
  have hhy : hy * (2 * K) = μ₀ * Mₛ * H * Real.sin ψ := by
    simp only [hhydef]; field_simp
  have hTr : swTorque hx hy θ = 0 := by
    have : dEnergy K μ₀ Mₛ H ψ θ = 2 * K * swTorque hx hy θ := by
      unfold dEnergy swTorque
      rw [Real.sin_sub]
      linear_combination (-Real.sin θ) * hhx + Real.cos θ * hhy
    rw [this] at hT
    exact (mul_eq_zero.mp hT).resolve_left (by positivity)
  have hSt : swStiffness hx hy θ = 0 := by
    have : d2Energy K μ₀ Mₛ H ψ θ = 2 * K * swStiffness hx hy θ := by
      unfold d2Energy swStiffness
      rw [Real.cos_sub]
      linear_combination (-Real.cos θ) * hhx - Real.sin θ * hhy
    rw [this] at hK2
    exact (mul_eq_zero.mp hK2).resolve_left (by positivity)
  obtain ⟨hxeq, hyeq⟩ := (sw_degenerate_iff hx hy θ).mp ⟨hTr, hSt⟩
  apply sw_astroid_not_isLocalMin θ (mul_ne_zero hsθ.ne' hcθ.ne)
  rw [← hxeq, ← hyeq]
  filter_upwards [hmin] with x hxle
  have hθr := sw_energy_reduced hhx hhy θ
  have hxr := sw_energy_reduced hhx hhy x
  unfold energy at hxle
  have : 2 * K * swEnergy hx hy θ ≤ 2 * K * swEnergy hx hy x := by rw [hθr, hxr]; exact hxle
  exact le_of_mul_le_mul_left this (by positivity)

/-- **`H_sw` is the least field at which the metastable minimum is absent.** -/
theorem sw_switchingField_isLeast {K μ₀ Mₛ ψ : ℝ} (hK : 0 < K) (hμ : 0 < μ₀) (hM : 0 < Mₛ)
    (hψ : ψ ∈ Set.Ioo 0 (Real.pi / 2)) :
    IsLeast {H : ℝ | 0 < H ∧
      ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, ¬ IsLocalMin (energy K μ₀ Mₛ H ψ) θ}
      (switchingField K μ₀ Mₛ ψ) := by
  have hcψ : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ.1, Real.pi_pos], hψ.2⟩
  have hsψ : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 (by linarith [hψ.2, Real.pi_pos])
  have hHsw0 : 0 < switchingField K μ₀ Mₛ ψ := by
    unfold switchingField
    have : 0 < Real.cos ψ ^ (2 / 3 : ℝ) + Real.sin ψ ^ (2 / 3 : ℝ) := by
      have := Real.rpow_pos_of_pos hcψ (2 / 3 : ℝ)
      have := Real.rpow_pos_of_pos hsψ (2 / 3 : ℝ)
      linarith
    have := Real.rpow_pos_of_pos this (3 / 2 : ℝ)
    positivity
  refine ⟨⟨hHsw0, sw_no_metastable_minimum_of_switchingField_le hK hμ hM hψ le_rfl⟩, ?_⟩
  rintro H ⟨hH, hno⟩
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  obtain ⟨θ, hθ, hmin⟩ := sw_metastable_minimum_of_lt_switchingField hμ hM hψ hH hlt
  exact hno θ ⟨hθ.1.le, hθ.2.le⟩ hmin

end Coelestis.MaterialsResponse
