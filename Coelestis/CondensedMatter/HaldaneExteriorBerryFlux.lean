import Coelestis.CondensedMatter.HaldaneExteriorGauge
import Coelestis.CondensedMatter.HaldaneBerryChartCurl
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# CD-14 · Zero integrated occupied curvature in the Haldane exterior

Differentiate the northern chart potential on a smooth periodic unit
texture. Equality of the mixed derivatives connects its actual curl to
the algebraic occupied-projector curvature. An orientation-preserving
rotation moves the excluded pole to the side avoided by the exterior
Haldane texture. Edge cancellation then gives zero flux in both exterior
regions. The winding of the chart transition in the interior remains open.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

local notation "P₂" => ℝ × ℝ

noncomputable def haldanePartial (v : P₂) (f : P₂ → ℝ) (k : P₂) : ℝ :=
  fderiv ℝ f k v

noncomputable def haldaneChartPotential (v : P₂) (X Y Z : P₂ → ℝ) (k : P₂) : ℝ :=
  (X k * haldanePartial v Y k - Y k * haldanePartial v X k) / (2 * (1 + Z k))

noncomputable def haldaneTextureCurvature (X Y Z : P₂ → ℝ) (k : P₂) : ℝ :=
  (haldaneOccupiedCurvature (X k) (Y k) (Z k)
    (haldanePartial (1, 0) X k) (haldanePartial (1, 0) Y k) (haldanePartial (1, 0) Z k)
    (haldanePartial (0, 1) X k) (haldanePartial (0, 1) Y k) (haldanePartial (0, 1) Z k)).re

private theorem haldane_axis_derivative (f : P₂ → ℝ) (k : P₂)
    (hf : DifferentiableAt ℝ f k) :
    HasDerivAt (fun t => f (t, k.2)) (haldanePartial (1, 0) f k) k.1 ∧
    HasDerivAt (fun t => f (k.1, t)) (haldanePartial (0, 1) f k) k.2 := by
  exact ⟨hf.hasFDerivAt.comp_hasDerivAt k.1
    ((hasDerivAt_id' k.1).prodMk (hasDerivAt_const k.1 k.2)),
    hf.hasFDerivAt.comp_hasDerivAt k.2
    ((hasDerivAt_const k.2 k.1).prodMk (hasDerivAt_id' k.2))⟩

private theorem haldane_partial_smooth (v : P₂) (f : P₂ → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (haldanePartial v f) := by
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hf.fderiv_right (by norm_num))

private theorem haldane_partial_mixed (v w : P₂) (f : P₂ → ℝ) (k : P₂)
    (hf : ContDiff ℝ 2 f) :
    haldanePartial v (haldanePartial w f) k = haldanePartial w (haldanePartial v f) k := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) k :=
    (hf.fderiv_right (m := 1) (by norm_num)).contDiffAt.differentiableAt (by norm_num)
  have h (a b : P₂) :
      haldanePartial a (haldanePartial b f) k = fderiv ℝ (fderiv ℝ f) k a b :=
    congrArg (fun D : P₂ →L[ℝ] ℝ => D a)
      (((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp k hdf.hasFDerivAt).fderiv)
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

private theorem haldane_potential_smooth (v : P₂) (X Y Z : P₂ → ℝ)
    (hx : ContDiff ℝ 2 X) (hy : ContDiff ℝ 2 Y) (hz : ContDiff ℝ 2 Z)
    (hp : ∀ k, 1 + Z k ≠ 0) : ContDiff ℝ 1 (haldaneChartPotential v X Y Z) := by
  exact (((hx.of_le (by norm_num)).mul (haldane_partial_smooth v Y hy)).sub
    ((hy.of_le (by norm_num)).mul (haldane_partial_smooth v X hx))).div
      (contDiff_const.mul (contDiff_const.add (hz.of_le (by norm_num))))
      (fun k => mul_ne_zero (by norm_num) (hp k))

private theorem haldane_chart_actual_curl (X Y Z : P₂ → ℝ)
    (hx : ContDiff ℝ 2 X) (hy : ContDiff ℝ 2 Y) (hz : ContDiff ℝ 2 Z)
    (hu : ∀ k, X k^2 + Y k^2 + Z k^2 = 1) (hp : ∀ k, 1 + Z k ≠ 0) (k : P₂) :
    haldaneTextureCurvature X Y Z k =
      haldanePartial (1, 0) (haldaneChartPotential (0, 1) X Y Z) k -
      haldanePartial (0, 1) (haldaneChartPotential (1, 0) X Y Z) k := by
  let a : P₂ := (1, 0)
  let b : P₂ := (0, 1)
  have jet (f : P₂ → ℝ) (hf : ContDiff ℝ 2 f) :=
    haldane_axis_derivative f k (hf.contDiffAt.differentiableAt (by norm_num))
  have jet' (f : P₂ → ℝ) (hf : ContDiff ℝ 2 f) (v : P₂) :=
    haldane_axis_derivative (haldanePartial v f) k
      ((haldane_partial_smooth v f hf).contDiffAt.differentiableAt (by norm_num))
  have tx := jet X hx
  have ty := jet Y hy
  have tz := jet Z hz
  have tu₁ := (((tx.1.fun_pow 2).fun_add (ty.1.fun_pow 2)).fun_add (tz.1.fun_pow 2)).deriv
  have tu₂ := (((tx.2.fun_pow 2).fun_add (ty.2.fun_pow 2)).fun_add (tz.2.fun_pow 2)).deriv
  have hunit₁ : (fun t => X (t,k.2)^2 + Y (t,k.2)^2 + Z (t,k.2)^2) =
      fun _ : ℝ => 1 := funext fun t => hu (t,k.2)
  have hunit₂ : (fun t => X (k.1,t)^2 + Y (k.1,t)^2 + Z (k.1,t)^2) =
      fun _ : ℝ => 1 := funext fun t => hu (k.1,t)
  rw [hunit₁, deriv_const] at tu₁
  rw [hunit₂, deriv_const] at tu₂
  norm_num only [Nat.reduceSub, pow_one] at tu₁ tu₂
  have ha : X k * haldanePartial a X k + Y k * haldanePartial a Y k +
      Z k * haldanePartial a Z k = 0 := by linarith only [tu₁]
  have hb : X k * haldanePartial b X k + Y k * haldanePartial b Y k +
      Z k * haldanePartial b Z k = 0 := by linarith only [tu₂]
  have h₁ := (((tx.1.fun_mul (jet' Y hy b).1).fun_sub (ty.1.fun_mul (jet' X hx b).1)).fun_div
    ((tz.1.const_add 1).const_mul 2) (mul_ne_zero (by norm_num) (hp k))).deriv
  have h₂ := (((tx.2.fun_mul (jet' Y hy a).2).fun_sub (ty.2.fun_mul (jet' X hx a).2)).fun_div
    ((tz.2.const_add 1).const_mul 2) (mul_ne_zero (by norm_num) (hp k))).deriv
  have hd₁ := (haldane_axis_derivative (haldaneChartPotential b X Y Z) k
    ((haldane_potential_smooth b X Y Z hx hy hz hp).contDiffAt.differentiableAt (by norm_num))).1.deriv
  have hd₂ := (haldane_axis_derivative (haldaneChartPotential a X Y Z) k
    ((haldane_potential_smooth a X Y Z hx hy hz hp).contDiffAt.differentiableAt (by norm_num))).2.deriv
  change haldaneTextureCurvature X Y Z k =
    haldanePartial a (haldaneChartPotential b X Y Z) k -
      haldanePartial b (haldaneChartPotential a X Y Z) k
  rw [← hd₁, ← hd₂]
  unfold haldaneChartPotential
  rw [h₁, h₂, haldane_partial_mixed a b Y k hy, haldane_partial_mixed a b X k hx]
  unfold haldaneTextureCurvature
  change (haldaneOccupiedCurvature (X k) (Y k) (Z k)
    (haldanePartial a X k) (haldanePartial a Y k) (haldanePartial a Z k)
    (haldanePartial b X k) (haldanePartial b Y k) (haldanePartial b Z k)).re = _
  rw [haldane_berry_chart_curl _ _ _ _ _ _ _ _ _ (hu k) (hp k) ha hb, Complex.ofReal_re]
  field_simp [hp k] <;> ring

private theorem haldane_partial_periodic (v d : P₂) (f : P₂ → ℝ) (h : Function.Periodic f d) :
    Function.Periodic (haldanePartial v f) d := by
  intro k
  have he : (fun p => f (p + d)) = f := funext h
  unfold haldanePartial
  rw [← fderiv_comp_add_right d, he]

theorem haldane_periodic_texture_zero_flux (T : ℝ) (hT : 0 ≤ T) (X Y Z : P₂ → ℝ)
    (hx : ContDiff ℝ 2 X) (hy : ContDiff ℝ 2 Y) (hz : ContDiff ℝ 2 Z)
    (hu : ∀ k, X k^2 + Y k^2 + Z k^2 = 1) (hp : ∀ k, 1 + Z k ≠ 0)
    (hpx : ∀ d ∈ ({(T, 0), (0, T)} : Set P₂), Function.Periodic X d)
    (hpy : ∀ d ∈ ({(T, 0), (0, T)} : Set P₂), Function.Periodic Y d)
    (hpz : ∀ d ∈ ({(T, 0), (0, T)} : Set P₂), Function.Periodic Z d) :
    (∫ x in (0 : ℝ)..T, ∫ y in (0 : ℝ)..T, haldaneTextureCurvature X Y Z (x, y)) = 0 := by
  let A := haldaneChartPotential (1, 0) X Y Z
  let B := haldaneChartPotential (0, 1) X Y Z
  have hA : ContDiff ℝ 1 A := haldane_potential_smooth _ X Y Z hx hy hz hp
  have hB : ContDiff ℝ 1 B := haldane_potential_smooth _ X Y Z hx hy hz hp
  have hpAB (v d : P₂) (hd : d ∈ ({(T, 0), (0, T)} : Set P₂)) :
      Function.Periodic (haldaneChartPotential v X Y Z) d := by
    intro k
    simp only [haldaneChartPotential, hpx d hd k, hpy d hd k, hpz d hd k,
      haldane_partial_periodic v d X (hpx d hd) k, haldane_partial_periodic v d Y (hpy d hd) k]
  simp_rw [haldane_chart_actual_curl X Y Z hx hy hz hu hp]
  apply haldane_periodic_curl_integral T hT (fun x y => A (x,y)) (fun x y => B (x,y))
    (fun x y => haldanePartial (1,0) B (x,y)) (fun x y => haldanePartial (0,1) A (x,y))
  · exact fun x y => (haldane_axis_derivative A (x,y) (hA.contDiffAt.differentiableAt (by norm_num))).2
  · exact fun x y => (haldane_axis_derivative B (x,y) (hB.contDiffAt.differentiableAt (by norm_num))).1
  · intro x
    simpa using hpAB (1, 0) (0, T) (by simp) (x, 0)
  · intro y
    simpa using hpAB (0, 1) (T, 0) (by simp) (0, y)
  · exact ((ContinuousLinearMap.apply ℝ ℝ ((1,0) : P₂)).continuous.comp
      (hB.fderiv_right (m := 0) (by norm_num)).continuous)
  · exact ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : P₂)).continuous.comp
      (hA.fderiv_right (m := 0) (by norm_num)).continuous)

theorem haldane_exterior_zero_berry_flux (m c : ℝ) (hm : 27 * c^2 < m^2) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      haldaneTextureCurvature
        (fun k => haldaneAngleX k / haldaneAngleRadius m c k)
        (fun k => haldaneAngleY k / haldaneAngleRadius m c k)
        (fun k => haldaneAngleZ m c k / haldaneAngleRadius m c k) (x,y)) = 0 := by
  let R := haldaneAngleRadius m c
  let x (k : P₂) := haldaneAngleX k / R k
  let y (k : P₂) := haldaneAngleY k / R k
  let z (k : P₂) := haldaneAngleZ m c k / R k
  let σ : ℝ := if 0 < m then 1 else -1
  have hσ : σ^2 = 1 := by by_cases h : 0 < m <;> norm_num [σ, h]
  have hmσ : 0 < m * σ := by
    have hmn : m ≠ 0 := fun he => by rw [he] at hm; nlinarith [sq_nonneg c]
    by_cases h : 0 < m
    · simpa [σ, h] using h
    · simpa [σ, h] using neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hmn)
  let S (k : P₂) := haldaneAngleX k^2 + haldaneAngleY k^2 + haldaneAngleZ m c k^2
  have hS (k : P₂) : 0 < S k := by
    by_contra! hn
    dsimp [S] at hn
    have hX : haldaneAngleX k = 0 := by
      by_contra h
      nlinarith only [hn, sq_pos_of_ne_zero h, sq_nonneg (haldaneAngleY k),
        sq_nonneg (haldaneAngleZ m c k)]
    have hY : haldaneAngleY k = 0 := by
      by_contra h
      nlinarith only [hn, sq_pos_of_ne_zero h, sq_nonneg (haldaneAngleX k),
        sq_nonneg (haldaneAngleZ m c k)]
    have hZ : haldaneAngleZ m c k = 0 := by
      rw [hX, hY] at hn
      by_contra h
      nlinarith only [hn, sq_pos_of_ne_zero h]
    have he := haldane_exterior_valley_sign m c k hm hX hY
    simp [hZ] at he
  have hR (k : P₂) : 0 < R k := Real.sqrt_pos.mpr (hS k)
  have hR2 (k : P₂) : R k^2 = S k := Real.sq_sqrt (hS k).le
  have hX : ContDiff ℝ 2 haldaneAngleX := by unfold haldaneAngleX; fun_prop
  have hY : ContDiff ℝ 2 haldaneAngleY := by unfold haldaneAngleY; fun_prop
  have hZ : ContDiff ℝ 2 (haldaneAngleZ m c) := by unfold haldaneAngleZ haldaneMass; fun_prop
  have hRs : ContDiff ℝ 2 R := (((hX.pow 2).add (hY.pow 2)).add (hZ.pow 2)).sqrt
    (fun k => (hS k).ne')
  have hx : ContDiff ℝ 2 x := hX.div hRs (fun k => (hR k).ne')
  have hy : ContDiff ℝ 2 y := hY.div hRs (fun k => (hR k).ne')
  have hz : ContDiff ℝ 2 z := hZ.div hRs (fun k => (hR k).ne')
  have hunit (k : P₂) : (σ * x k)^2 + y k^2 + (σ * z k)^2 = 1 := by
    simp only [mul_pow, hσ, one_mul, x, y, z, div_pow]
    rw [← add_div, ← add_div]
    exact (div_eq_iff (sq_pos_of_pos (hR k)).ne').mpr (by simp only [one_mul, hR2, S])
  have hp (k : P₂) : 1 + σ * z k ≠ 0 := by
    intro he
    have he' : R k + σ * haldaneAngleZ m c k = 0 := by
      have h := congrArg (fun a : ℝ => a * R k) he
      simp only [z, add_mul, one_mul, zero_mul, mul_assoc, div_mul_cancel₀ _ (hR k).ne'] at h
      exact h
    have hz2 : R k^2 = haldaneAngleZ m c k^2 := by
      rw [show R k = -(σ * haldaneAngleZ m c k) by linarith only [he'], neg_sq, mul_pow,
        hσ, one_mul]
    have hxy : haldaneAngleX k^2 + haldaneAngleY k^2 = 0 := by
      have h := hR2 k
      dsimp [S] at h
      linarith only [h, hz2]
    have h0x : haldaneAngleX k = 0 := by
      by_contra h
      nlinarith only [hxy, sq_pos_of_ne_zero h, sq_nonneg (haldaneAngleY k)]
    have h0y : haldaneAngleY k = 0 := by
      by_contra h
      nlinarith only [hxy, sq_pos_of_ne_zero h, sq_nonneg (haldaneAngleX k)]
    have hs : 0 < σ * haldaneAngleZ m c k := by
      have hh := mul_pos hmσ (haldane_exterior_valley_sign m c k hm h0x h0y)
      have hh' : 0 < m^2 * (σ * haldaneAngleZ m c k) := by convert hh using 1 <;> ring
      exact pos_of_mul_pos_right hh' (sq_nonneg _)
    linarith only [hs, hR k, he']
  have hper (d : P₂) (hd : d ∈ ({(2 * Real.pi, 0), (0, 2 * Real.pi)} : Set P₂)) (k : P₂) :
      x (k + d) = x k ∧ y (k + d) = y k ∧ z (k + d) = z k := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl <;>
      simp [x, y, z, R, haldaneAngleRadius, haldaneAngleX, haldaneAngleY, haldaneAngleZ,
        haldaneMass, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hrot := haldane_periodic_texture_zero_flux (2 * Real.pi) (by positivity)
    (fun k => σ * x k) y (fun k => σ * z k)
    (contDiff_const.mul hx) hy (contDiff_const.mul hz) hunit hp
    (fun d hd k => congrArg (fun value => σ * value) (hper d hd k).1)
    (fun d hd k => (hper d hd k).2.1)
    (fun d hd k => congrArg (fun value => σ * value) (hper d hd k).2.2)
  have hscale (v : P₂) (f : P₂ → ℝ) (hf : ContDiff ℝ 2 f) (k : P₂) :
      haldanePartial v (fun q => σ * f q) k = σ * haldanePartial v f k := by
    unfold haldanePartial
    rw [(((hf.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt).const_mul σ).fderiv]
    simp
  have hsame (k : P₂) :
      haldaneTextureCurvature (fun q => σ * x q) y (fun q => σ * z q) k =
        haldaneTextureCurvature x y z k := by
    unfold haldaneTextureCurvature
    simp only [hscale _ x hx, hscale _ z hz, haldane_occupied_curvature_formula, Complex.ofReal_re]
    calc
      _ = σ^2 * ((x k * (haldanePartial (1, 0) y k * haldanePartial (0, 1) z k -
          haldanePartial (1, 0) z k * haldanePartial (0, 1) y k) +
        y k * (haldanePartial (1, 0) z k * haldanePartial (0, 1) x k -
          haldanePartial (1, 0) x k * haldanePartial (0, 1) z k) +
        z k * (haldanePartial (1, 0) x k * haldanePartial (0, 1) y k -
          haldanePartial (1, 0) y k * haldanePartial (0, 1) x k)) / 2) := by ring
      _ = _ := by rw [hσ, one_mul]
  simpa only [hsame] using hrot

end Coelestis.CondensedMatter
