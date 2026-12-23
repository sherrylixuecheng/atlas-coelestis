import Mathlib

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

Not covered (remaining gap): the count of critical points on the circle, four strictly inside
the astroid and two strictly outside, and the identification of the field at which a given
branch disappears with `H_sw(ψ)` of MR-16.1 along a hysteresis path. Axis fields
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
