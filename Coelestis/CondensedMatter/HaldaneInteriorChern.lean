import Coelestis.CondensedMatter.HaldaneTransitionForm

/-!
# CD-14 · Chern number ±1 of the occupied Haldane band

Version: the two-band Haldane Bloch Hamiltonian `d(k)·σ` in the phase-angle
coordinates of `HaldaneExteriorGauge`, on the Brillouin torus `[0,2π]²`, with
nonzero nearest-neighbour hopping normalized to one, onsite mass `m` and
oriented imaginary next-nearest hopping `c`. The occupied band is the lower
band, with projector `(1 - n·σ)/2` for `n = d/|d|`, and its Berry curvature is
`i tr(P [∂₁P, ∂₂P]) = n·(∂₁n × ∂₂n)/2` (`HaldaneOccupiedCurvature`).

Theorem. If `m² < 27c²` (the opposite-mass region), the Brillouin-zone
integral of the occupied curvature is `2π·sgn c`, so the Chern number
`(1/2π)∫Ω` is `sgn c`. Together with the exterior result
(`haldane_exterior_zero_berry_flux`) the Chern number equals the signed
valley index `haldaneNorthValleyIndex m c` at every gapped parameter.

Proof. The planar coefficients vanish only at the two valleys, which have
`sin k₂ = ∓√3/2`. Hence the band `k₂ ∈ [0,π]` meets only one pole of `n`
and the band `k₂ ∈ [π,2π]` only the other. On each band one of the two
charts of CD-90 is regular. On a band, the curvature is the curl of the
chart potential, and periodicity in `k₁` with the fundamental theorem of
calculus reduces its integral to the potential on the two edge lines. The
north–south difference on the lines `k₂ = 0` and `k₂ = π` is the planar
angular form (CD-90). On `k₂ = π` the planar vector is `(cos k₁, sin k₁)`,
which winds once. On `k₂ = 0` it is `(2 + cos k₁, sin k₁)`, whose angle
`arctan(sin k₁/(2 + cos k₁))` is periodic, so it does not wind.

Not covered: the identification of the Chern number with a Kubo Hall
conductance (CD-12), and the zero-net-flux lattice construction.
Catalogue: CD-14. Proof author: Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open MeasureTheory Set

namespace Coelestis.CondensedMatter

local notation "P₂" => ℝ × ℝ

/-- The chart potential is `C¹` wherever its chart is regular. -/
theorem haldane_potential_contDiffAt (v : P₂) (X Y Z : P₂ → ℝ)
    (hx : ContDiff ℝ 2 X) (hy : ContDiff ℝ 2 Y) (hz : ContDiff ℝ 2 Z)
    (k : P₂) (hp : 1 + Z k ≠ 0) : ContDiffAt ℝ 1 (haldaneChartPotential v X Y Z) k := by
  exact ((((hx.of_le (by norm_num)).mul (haldane_partial_smooth v Y hy)).sub
    ((hy.of_le (by norm_num)).mul (haldane_partial_smooth v X hx))).contDiffAt).div
      ((contDiff_const.mul (contDiff_const.add (hz.of_le (by norm_num)))).contDiffAt)
      (mul_ne_zero (by norm_num) hp)

/-- The chart potential of a periodic texture is periodic. -/
theorem haldane_potential_periodic (v d : P₂) (X Y Z : P₂ → ℝ)
    (hpx : Function.Periodic X d) (hpy : Function.Periodic Y d)
    (hpz : Function.Periodic Z d) :
    Function.Periodic (haldaneChartPotential v X Y Z) d := by
  intro k
  simp only [haldaneChartPotential, hpx k, hpy k, hpz k,
    haldane_partial_periodic v d X hpx k, haldane_partial_periodic v d Y hpy k]

/-- Pointwise chart curl, needing the chart condition only at the point. -/
private theorem hic_chart_curl_at (X Y Z : P₂ → ℝ)
    (hx : ContDiff ℝ 2 X) (hy : ContDiff ℝ 2 Y) (hz : ContDiff ℝ 2 Z)
    (hu : ∀ k, X k^2 + Y k^2 + Z k^2 = 1) (k : P₂) (hp : 1 + Z k ≠ 0) :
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
    ((tz.1.const_add 1).const_mul 2) (mul_ne_zero (by norm_num) hp)).deriv
  have h₂ := (((tx.2.fun_mul (jet' Y hy a).2).fun_sub (ty.2.fun_mul (jet' X hx a).2)).fun_div
    ((tz.2.const_add 1).const_mul 2) (mul_ne_zero (by norm_num) hp)).deriv
  have hd₁ := (haldane_axis_derivative (haldaneChartPotential b X Y Z) k
    ((haldane_potential_contDiffAt b X Y Z hx hy hz k hp).differentiableAt (by norm_num))).1.deriv
  have hd₂ := (haldane_axis_derivative (haldaneChartPotential a X Y Z) k
    ((haldane_potential_contDiffAt a X Y Z hx hy hz k hp).differentiableAt (by norm_num))).2.deriv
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
  rw [haldane_berry_chart_curl _ _ _ _ _ _ _ _ _ (hu k) hp ha hb, Complex.ofReal_re]
  field_simp [hp] <;> ring

/-- The rotation `(x, y, z) ↦ (x, -y, -z)` preserves the occupied curvature. -/
theorem haldane_rotated_curvature (X Y Z : P₂ → ℝ) (k : P₂) :
    haldaneTextureCurvature X (fun p => -Y p) (fun p => -Z p) k =
      haldaneTextureCurvature X Y Z k := by
  have hneg (f : P₂ → ℝ) (v : P₂) : haldanePartial v (fun p => -f p) k = -haldanePartial v f k := by
    unfold haldanePartial
    rw [fderiv_fun_neg]
    rfl
  unfold haldaneTextureCurvature
  simp only [hneg, haldane_occupied_curvature_formula, Complex.ofReal_re]
  ring

/-- Curl integral over a band that is periodic in the first coordinate. -/
theorem haldane_band_curl_integral (T a b : ℝ) (hT : 0 ≤ T) (hab : a ≤ b)
    (A B D₁ D₂ : ℝ → ℝ → ℝ)
    (hA : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc a b, HasDerivAt (A x) (D₂ x y) y)
    (hB : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc a b, HasDerivAt (fun t => B t y) (D₁ x y) x)
    (hpB : ∀ y, B T y = B 0 y)
    (h₁ : ContinuousOn (Function.uncurry D₁) (Icc 0 T ×ˢ Icc a b))
    (h₂ : ContinuousOn (Function.uncurry D₂) (Icc 0 T ×ˢ Icc a b)) :
    (∫ x in (0 : ℝ)..T, ∫ y in a..b, (D₁ x y - D₂ x y)) =
      -∫ x in (0 : ℝ)..T, (A x b - A x a) := by
  have hprod (D : ℝ → ℝ → ℝ) (h : ContinuousOn (Function.uncurry D) (Icc 0 T ×ˢ Icc a b)) :
      Integrable (Function.uncurry D)
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have houter (D : ℝ → ℝ → ℝ) (h : ContinuousOn (Function.uncurry D) (Icc 0 T ×ˢ Icc a b)) :
      IntervalIntegrable (fun x => ∫ y in a..b, D x y) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    simp only [intervalIntegral.integral_of_le hab]
    exact (hprod D h).integral_prod_left
  have hline (D : ℝ → ℝ → ℝ) (h : ContinuousOn (Function.uncurry D) (Icc 0 T ×ˢ Icc a b))
      (x : ℝ) (hx : x ∈ Icc 0 T) : IntervalIntegrable (D x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact h.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)
  have hinner : ∀ x ∈ uIcc 0 T, (∫ y in a..b, (D₁ x y - D₂ x y)) =
      (∫ y in a..b, D₁ x y) - ∫ y in a..b, D₂ x y := by
    intro x hx
    rw [uIcc_of_le hT] at hx
    exact intervalIntegral.integral_sub (hline D₁ h₁ x hx) (hline D₂ h₂ x hx)
  have hftc : ∀ x ∈ uIcc 0 T, (∫ y in a..b, D₂ x y) = A x b - A x a := by
    intro x hx
    rw [uIcc_of_le hT] at hx
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => hA x hx y (by rwa [uIcc_of_le hab] at hy)) (hline D₂ h₂ x hx)
  have hD₁ : (∫ x in (0 : ℝ)..T, ∫ y in a..b, D₁ x y) = 0 := by
    calc
      _ = ∫ x in Ioc 0 T, ∫ y in Ioc a b, D₁ x y := by
        simp only [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hab]
      _ = ∫ y in Ioc a b, ∫ x in Ioc 0 T, D₁ x y := integral_integral_swap (hprod D₁ h₁)
      _ = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro y hy
        have hyI : y ∈ Icc a b := Ioc_subset_Icc_self hy
        have hint : IntervalIntegrable (fun x => D₁ x y) volume 0 T := by
          apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hT]
          exact h₁.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, hyI⟩)
        rw [← intervalIntegral.integral_of_le hT,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x hx => hB x (by rwa [uIcc_of_le hT] at hx) y hyI) hint, hpB, sub_self]
  rw [intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_sub (houter D₁ h₁) (houter D₂ h₂), hD₁, zero_sub,
    intervalIntegral.integral_congr hftc]

/-- Band flux of a smooth unit texture through a regular chart. -/
theorem haldane_texture_band_flux (a b : ℝ) (hab : a ≤ b) (X Y Z : P₂ → ℝ)
    (hx : ContDiff ℝ 2 X) (hy : ContDiff ℝ 2 Y) (hz : ContDiff ℝ 2 Z)
    (hu : ∀ k, X k^2 + Y k^2 + Z k^2 = 1)
    (hp : ∀ k : P₂, k.2 ∈ Icc a b → 1 + Z k ≠ 0)
    (hpx : Function.Periodic X (2 * Real.pi, 0)) (hpy : Function.Periodic Y (2 * Real.pi, 0))
    (hpz : Function.Periodic Z (2 * Real.pi, 0)) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in a..b, haldaneTextureCurvature X Y Z (x, y)) =
      -∫ x in (0 : ℝ)..(2 * Real.pi),
        (haldaneChartPotential (1, 0) X Y Z (x, b) - haldaneChartPotential (1, 0) X Y Z (x, a)) := by
  let A := haldaneChartPotential (1, 0) X Y Z
  let B := haldaneChartPotential (0, 1) X Y Z
  have hcont (v w : P₂) (k : P₂) (hk : k.2 ∈ Icc a b) :
      ContinuousAt (haldanePartial w (haldaneChartPotential v X Y Z)) k := by
    have h := (haldane_potential_contDiffAt v X Y Z hx hy hz k (hp k hk)).fderiv_right (m := 0) (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt.comp h.continuousAt
  have hinner : ∀ x ∈ uIcc 0 (2 * Real.pi),
      (∫ y in a..b, haldaneTextureCurvature X Y Z (x, y)) =
        ∫ y in a..b, (haldanePartial (1, 0) B (x, y) - haldanePartial (0, 1) A (x, y)) := by
    intro x _
    apply intervalIntegral.integral_congr
    intro y hyb
    rw [uIcc_of_le hab] at hyb
    exact hic_chart_curl_at X Y Z hx hy hz hu (x, y) (hp (x, y) hyb)
  rw [intervalIntegral.integral_congr hinner]
  apply haldane_band_curl_integral (2 * Real.pi) a b (by positivity) hab (fun x y => A (x, y))
    (fun x y => B (x, y)) (fun x y => haldanePartial (1, 0) B (x, y))
    (fun x y => haldanePartial (0, 1) A (x, y))
  · intro x _ y hyb
    exact (haldane_axis_derivative A (x, y)
      ((haldane_potential_contDiffAt _ X Y Z hx hy hz (x, y) (hp (x, y) hyb)).differentiableAt
        (by norm_num))).2
  · intro x _ y hyb
    exact (haldane_axis_derivative B (x, y)
      ((haldane_potential_contDiffAt _ X Y Z hx hy hz (x, y) (hp (x, y) hyb)).differentiableAt
        (by norm_num))).1
  · intro y
    simpa using haldane_potential_periodic (0, 1) (2 * Real.pi, 0) X Y Z hpx hpy hpz (0, y)
  · intro p hp'
    exact (hcont (0, 1) (1, 0) (p.1, p.2) hp'.2).continuousWithinAt
  · intro p hp'
    exact (hcont (1, 0) (0, 1) (p.1, p.2) hp'.2).continuousWithinAt

/-! ### The Haldane texture -/

/-- At a zero of the planar coefficients the sign of `sin k₂` fixes the
sign of the mass relative to `c`, in the opposite-mass region. -/
private theorem hic_valley_sign (m c : ℝ) (hm : m ^ 2 < 27 * c ^ 2) (k : P₂)
    (hX : haldaneAngleX k = 0) (hY : haldaneAngleY k = 0) :
    (0 ≤ Real.sin k.2 → haldaneAngleZ m c k * c < 0) ∧
      (Real.sin k.2 ≤ 0 → 0 < haldaneAngleZ m c k * c) := by
  obtain ⟨_, _, hy₂, hs, _, hmass⟩ := haldane_valley_mass_orientation m c
    (Real.cos k.1) (Real.sin k.1) (Real.cos k.2) (Real.sin k.2)
    (by linarith [Real.sin_sq_add_cos_sq k.1])
    (by linarith [Real.sin_sq_add_cos_sq k.2]) hX hY
  have hZ : haldaneAngleZ m c k * c = m * c + 6 * c ^ 2 * Real.sin k.1 := by
    rw [haldaneAngleZ, hmass]; ring
  have hw : (6 * c ^ 2 * Real.sin k.1) ^ 2 = 27 * c ^ 2 * c ^ 2 := by
    linear_combination 36 * c ^ 4 * hs
  have hlt : (m * c) ^ 2 < (6 * c ^ 2 * Real.sin k.1) ^ 2 := by
    rw [hw, mul_pow]
    exact mul_lt_mul_of_pos_right hm (by
      have hc : c ≠ 0 := by rintro rfl; nlinarith [sq_nonneg m]
      positivity)
  rw [hZ]
  constructor
  · intro h2
    have hw0 : 6 * c ^ 2 * Real.sin k.1 ≤ 0 := by
      have : Real.sin k.1 ≤ 0 := by linarith
      nlinarith [sq_nonneg c]
    by_contra hn
    push_neg at hn
    nlinarith
  · intro h2
    have hw0 : 0 ≤ 6 * c ^ 2 * Real.sin k.1 := by
      have : 0 ≤ Real.sin k.1 := by linarith
      positivity
    by_contra hn
    push_neg at hn
    nlinarith

/-- On the lines `sin k₂ = 0` the planar coefficients do not vanish. -/
private theorem hic_line_planar (k : P₂) (h : Real.sin k.2 = 0) :
    haldaneAngleX k ≠ 0 ∨ haldaneAngleY k ≠ 0 := by
  by_contra hn
  push_neg at hn
  obtain ⟨_, _, hy₂, hs, _, _⟩ := haldane_valley_mass_orientation 0 0
    (Real.cos k.1) (Real.sin k.1) (Real.cos k.2) (Real.sin k.2)
    (by linarith [Real.sin_sq_add_cos_sq k.1])
    (by linarith [Real.sin_sq_add_cos_sq k.2]) hn.1 hn.2
  have : Real.sin k.1 = 0 := by linarith
  rw [this] at hs
  norm_num at hs

private theorem hic_partial_angle (k : P₂) :
    haldanePartial (1, 0) haldaneAngleX k = -Real.sin k.1 ∧
      haldanePartial (1, 0) haldaneAngleY k = Real.cos k.1 := by
  have hX : DifferentiableAt ℝ haldaneAngleX k := by unfold haldaneAngleX; fun_prop
  have hY : DifferentiableAt ℝ haldaneAngleY k := by unfold haldaneAngleY; fun_prop
  constructor
  · refine (haldane_axis_derivative _ k hX).1.unique ?_
    unfold haldaneAngleX
    simpa using ((Real.hasDerivAt_cos k.1).const_add 1).add_const (Real.cos k.2)
  · refine (haldane_axis_derivative _ k hY).1.unique ?_
    unfold haldaneAngleY
    simpa using (Real.hasDerivAt_sin k.1).add_const (Real.sin k.2)

/-- The planar angular form along the line `k₂ = π` winds once. -/
private theorem hic_form_pi :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (haldaneAngleX (x, Real.pi) * haldanePartial (1, 0) haldaneAngleY (x, Real.pi) -
        haldaneAngleY (x, Real.pi) * haldanePartial (1, 0) haldaneAngleX (x, Real.pi)) /
        (haldaneAngleX (x, Real.pi) ^ 2 + haldaneAngleY (x, Real.pi) ^ 2)) = 2 * Real.pi := by
  have h : ∀ x : ℝ,
      (haldaneAngleX (x, Real.pi) * haldanePartial (1, 0) haldaneAngleY (x, Real.pi) -
        haldaneAngleY (x, Real.pi) * haldanePartial (1, 0) haldaneAngleX (x, Real.pi)) /
        (haldaneAngleX (x, Real.pi) ^ 2 + haldaneAngleY (x, Real.pi) ^ 2) = 1 := by
    intro x
    obtain ⟨h₁, h₂⟩ := hic_partial_angle (x, Real.pi)
    rw [h₁, h₂]
    simp only [haldaneAngleX, haldaneAngleY, Real.cos_pi, Real.sin_pi]
    have := Real.sin_sq_add_cos_sq x
    rw [div_eq_one_iff_eq (by nlinarith)]
    ring
  simp only [h, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]

/-- The planar angular form along the line `k₂ = 0` does not wind. -/
private theorem hic_form_zero :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (haldaneAngleX (x, 0) * haldanePartial (1, 0) haldaneAngleY (x, 0) -
        haldaneAngleY (x, 0) * haldanePartial (1, 0) haldaneAngleX (x, 0)) /
        (haldaneAngleX (x, 0) ^ 2 + haldaneAngleY (x, 0) ^ 2)) = 0 := by
  have hpos (x : ℝ) : 0 < 2 + Real.cos x := by linarith [Real.neg_one_le_cos x]
  have hden (x : ℝ) : 0 < (2 + Real.cos x) ^ 2 + Real.sin x ^ 2 := by
    have := hpos x; positivity
  let g : ℝ → ℝ := fun x => ((2 + Real.cos x) * Real.cos x + Real.sin x ^ 2) /
    ((2 + Real.cos x) ^ 2 + Real.sin x ^ 2)
  have h : ∀ x : ℝ,
      (haldaneAngleX (x, 0) * haldanePartial (1, 0) haldaneAngleY (x, 0) -
        haldaneAngleY (x, 0) * haldanePartial (1, 0) haldaneAngleX (x, 0)) /
        (haldaneAngleX (x, 0) ^ 2 + haldaneAngleY (x, 0) ^ 2) = g x := by
    intro x
    obtain ⟨h₁, h₂⟩ := hic_partial_angle (x, 0)
    rw [h₁, h₂]
    simp only [haldaneAngleX, haldaneAngleY, Real.cos_zero, Real.sin_zero, g]
    congr 1 <;> ring
  have hderiv (x : ℝ) :
      HasDerivAt (fun t => Real.arctan (Real.sin t / (2 + Real.cos t))) (g x) x := by
    have hq := (Real.hasDerivAt_sin x).div ((Real.hasDerivAt_cos x).const_add 2) (hpos x).ne'
    convert hq.arctan using 1
    simp only [g, Pi.div_apply]
    have h2 := (hpos x).ne'
    field_simp
    ring
  have hgc : Continuous g := by
    apply Continuous.div (by fun_prop) (by fun_prop) (fun x => (hden x).ne')
  simp only [h]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hgc.intervalIntegrable _ _)]
  simp [Real.sin_two_pi, Real.cos_two_pi]

set_option maxHeartbeats 1600000 in
/-- In the opposite-mass region the occupied-band Berry curvature of the Haldane
model integrates to `2π·sgn c` over the Brillouin torus. -/
theorem haldane_interior_berry_flux (m c : ℝ) (hm : m ^ 2 < 27 * c ^ 2) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      haldaneTextureCurvature
        (fun k => haldaneAngleX k / haldaneAngleRadius m c k)
        (fun k => haldaneAngleY k / haldaneAngleRadius m c k)
        (fun k => haldaneAngleZ m c k / haldaneAngleRadius m c k) (x, y)) =
      2 * Real.pi * (if 0 < c then 1 else -1) := by
  let R := haldaneAngleRadius m c
  let x (k : P₂) := haldaneAngleX k / R k
  let y (k : P₂) := haldaneAngleY k / R k
  let z (k : P₂) := haldaneAngleZ m c k / R k
  change (∫ a in (0 : ℝ)..(2 * Real.pi), ∫ b in (0 : ℝ)..(2 * Real.pi),
    haldaneTextureCurvature x y z (a, b)) = _
  have hc : c ≠ 0 := by rintro rfl; nlinarith [sq_nonneg m]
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
    rcases le_total 0 (Real.sin k.2) with h | h
    · have := (hic_valley_sign m c hm k hX hY).1 h
      rw [hZ, zero_mul] at this
      exact lt_irrefl _ this
    · have := (hic_valley_sign m c hm k hX hY).2 h
      rw [hZ, zero_mul] at this
      exact lt_irrefl _ this
  have hR (k : P₂) : 0 < R k := Real.sqrt_pos.mpr (hS k)
  have hR2 (k : P₂) : R k^2 = S k := Real.sq_sqrt (hS k).le
  have hX2 : ContDiff ℝ 2 haldaneAngleX := by unfold haldaneAngleX; fun_prop
  have hY2 : ContDiff ℝ 2 haldaneAngleY := by unfold haldaneAngleY; fun_prop
  have hZ2 : ContDiff ℝ 2 (haldaneAngleZ m c) := by
    unfold haldaneAngleZ haldaneMass; fun_prop
  have hRs : ContDiff ℝ 2 R := (((hX2.pow 2).add (hY2.pow 2)).add (hZ2.pow 2)).sqrt
    (fun k => (hS k).ne')
  have hx : ContDiff ℝ 2 x := hX2.div hRs (fun k => (hR k).ne')
  have hy : ContDiff ℝ 2 y := hY2.div hRs (fun k => (hR k).ne')
  have hz : ContDiff ℝ 2 z := hZ2.div hRs (fun k => (hR k).ne')
  have hny : ContDiff ℝ 2 (fun p => -y p) := hy.neg
  have hnz : ContDiff ℝ 2 (fun p => -z p) := hz.neg
  have hunit (k : P₂) : x k^2 + y k^2 + z k^2 = 1 := by
    simp only [x, y, z, div_pow]
    rw [← add_div, ← add_div]
    exact (div_eq_iff (sq_pos_of_pos (hR k)).ne').mpr (by simp only [one_mul, hR2, S])
  have hunit' (k : P₂) : x k^2 + (-y k)^2 + (-z k)^2 = 1 := by
    rw [neg_sq, neg_sq]; exact hunit k
  -- A pole of the texture is a zero of the planar coefficients with the
  -- corresponding mass sign.
  have hpole (k : P₂) (s : ℝ) (hs : s = 1 ∨ s = -1) (he : 1 + s * z k = 0) :
      haldaneAngleX k = 0 ∧ haldaneAngleY k = 0 ∧ s * haldaneAngleZ m c k < 0 := by
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have he' : R k + s * haldaneAngleZ m c k = 0 := by
      have h := congrArg (fun a : ℝ => a * R k) he
      simp only [z, add_mul, one_mul, zero_mul, mul_assoc,
        div_mul_cancel₀ _ (hR k).ne'] at h
      exact h
    have hz2 : R k^2 = haldaneAngleZ m c k^2 := by
      rw [show R k = -(s * haldaneAngleZ m c k) by linarith only [he'], neg_sq, mul_pow,
        hs2, one_mul]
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
    exact ⟨h0x, h0y, by linarith only [he', hR k]⟩
  have hper (d : P₂) (hd : d = (2 * Real.pi, 0) ∨ d = (0, 2 * Real.pi)) (k : P₂) :
      x (k + d) = x k ∧ y (k + d) = y k ∧ z (k + d) = z k := by
    rcases hd with rfl | rfl <;>
      simp [x, y, z, R, haldaneAngleRadius, haldaneAngleX, haldaneAngleY, haldaneAngleZ,
        haldaneMass, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hpx (d : P₂) (hd : d = (2 * Real.pi, 0) ∨ d = (0, 2 * Real.pi)) :
      Function.Periodic x d := fun k => (hper d hd k).1
  have hpy (d : P₂) (hd : d = (2 * Real.pi, 0) ∨ d = (0, 2 * Real.pi)) :
      Function.Periodic y d := fun k => (hper d hd k).2.1
  have hpz (d : P₂) (hd : d = (2 * Real.pi, 0) ∨ d = (0, 2 * Real.pi)) :
      Function.Periodic z d := fun k => (hper d hd k).2.2
  have hpny (d : P₂) (hd : d = (2 * Real.pi, 0) ∨ d = (0, 2 * Real.pi)) :
      Function.Periodic (fun p => -y p) d := fun k => by simp only [(hper d hd k).2.1]
  have hpnz (d : P₂) (hd : d = (2 * Real.pi, 0) ∨ d = (0, 2 * Real.pi)) :
      Function.Periodic (fun p => -z p) d := fun k => by simp only [(hper d hd k).2.2]
  -- The two charts and their edge potentials.
  let AN := haldaneChartPotential (1, 0) x y z
  let AS := haldaneChartPotential (1, 0) x (fun p => -y p) (fun p => -z p)
  have hNreg (k : P₂) (hk : Real.sin k.2 = 0) : 1 + z k ≠ 0 := by
    intro he
    obtain ⟨h0x, h0y, _⟩ := hpole k 1 (Or.inl rfl) (by linarith only [he])
    rcases hic_line_planar k hk with h | h <;> exact h (by assumption)
  have hSreg (k : P₂) (hk : Real.sin k.2 = 0) : 1 + -z k ≠ 0 := by
    intro he
    obtain ⟨h0x, h0y, _⟩ := hpole k (-1) (Or.inr rfl) (by linarith only [he])
    rcases hic_line_planar k hk with h | h <;> exact h (by assumption)
  have hlineN (b : ℝ) (hb : Real.sin b = 0) :
      IntervalIntegrable (fun a => AN (a, b)) volume 0 (2 * Real.pi) := by
    have hc : ∀ a : ℝ, ContinuousAt AN (a, b) := fun a =>
      (haldane_potential_contDiffAt (1, 0) x y z hx hy hz (a, b) (hNreg (a, b) hb)).continuousAt
    apply Continuous.intervalIntegrable
    rw [continuous_iff_continuousAt]
    intro a
    exact (hc a).comp (f := fun t : ℝ => (t, b)) (by fun_prop)
  have hlineS (b : ℝ) (hb : Real.sin b = 0) :
      IntervalIntegrable (fun a => AS (a, b)) volume 0 (2 * Real.pi) := by
    have hc : ∀ a : ℝ, ContinuousAt AS (a, b) := fun a =>
      (haldane_potential_contDiffAt (1, 0) x (fun p => -y p) (fun p => -z p) hx hny hnz (a, b)
        (hSreg (a, b) hb)).continuousAt
    apply Continuous.intervalIntegrable
    rw [continuous_iff_continuousAt]
    intro a
    exact (hc a).comp (f := fun t : ℝ => (t, b)) (by fun_prop)
  have hdiff (b : ℝ) (hb : Real.sin b = 0) (a : ℝ) :
      AN (a, b) - AS (a, b) =
        (haldaneAngleX (a, b) * haldanePartial (1, 0) haldaneAngleY (a, b) -
          haldaneAngleY (a, b) * haldanePartial (1, 0) haldaneAngleX (a, b)) /
          (haldaneAngleX (a, b) ^ 2 + haldaneAngleY (a, b) ^ 2) :=
    haldane_chart_connection_difference m c (a, b) (1, 0) (hic_line_planar (a, b) hb)
  have hIpi : (∫ a in (0 : ℝ)..(2 * Real.pi), AN (a, Real.pi)) -
      (∫ a in (0 : ℝ)..(2 * Real.pi), AS (a, Real.pi)) = 2 * Real.pi := by
    rw [← intervalIntegral.integral_sub (hlineN _ Real.sin_pi) (hlineS _ Real.sin_pi)]
    simp only [hdiff Real.pi Real.sin_pi]
    exact hic_form_pi
  have hI0 : (∫ a in (0 : ℝ)..(2 * Real.pi), AN (a, 0)) -
      (∫ a in (0 : ℝ)..(2 * Real.pi), AS (a, 0)) = 0 := by
    rw [← intervalIntegral.integral_sub (hlineN _ Real.sin_zero) (hlineS _ Real.sin_zero)]
    simp only [hdiff 0 Real.sin_zero]
    exact hic_form_zero
  have hN2pi (a : ℝ) : AN (a, 2 * Real.pi) = AN (a, 0) := by
    simpa using haldane_potential_periodic (1, 0) (0, 2 * Real.pi) x y z
      (hpx _ (Or.inr rfl)) (hpy _ (Or.inr rfl)) (hpz _ (Or.inr rfl)) (a, 0)
  have hS2pi (a : ℝ) : AS (a, 2 * Real.pi) = AS (a, 0) := by
    simpa using haldane_potential_periodic (1, 0) (0, 2 * Real.pi) x _ _
      (hpx _ (Or.inr rfl)) (hpny _ (Or.inr rfl)) (hpnz _ (Or.inr rfl)) (a, 0)
  -- Split the Brillouin zone into the bands `k₂ ∈ [0,π]` and `k₂ ∈ [π,2π]`.
  have hpartial (f : P₂ → ℝ) (hf : ContDiff ℝ 2 f) (v : P₂) : Continuous (haldanePartial v f) :=
    (haldane_partial_smooth v f hf).continuous
  have hcurv : Continuous (haldaneTextureCurvature x y z) := by
    have he : haldaneTextureCurvature x y z = fun k =>
        (x k * (haldanePartial (1, 0) y k * haldanePartial (0, 1) z k -
            haldanePartial (1, 0) z k * haldanePartial (0, 1) y k) +
          y k * (haldanePartial (1, 0) z k * haldanePartial (0, 1) x k -
            haldanePartial (1, 0) x k * haldanePartial (0, 1) z k) +
          z k * (haldanePartial (1, 0) x k * haldanePartial (0, 1) y k -
            haldanePartial (1, 0) y k * haldanePartial (0, 1) x k)) / 2 := by
      funext k
      simp only [haldaneTextureCurvature, haldane_occupied_curvature_formula, Complex.ofReal_re]
    rw [he]
    have := hpartial x hx (1, 0); have := hpartial x hx (0, 1)
    have := hpartial y hy (1, 0); have := hpartial y hy (0, 1)
    have := hpartial z hz (1, 0); have := hpartial z hz (0, 1)
    have := hx.continuous; have := hy.continuous; have := hz.continuous
    fun_prop
  have hcurv2 : Continuous (Function.uncurry fun a b => haldaneTextureCurvature x y z (a, b)) :=
    hcurv
  have houter (b₀ b₁ : ℝ) (hb : b₀ ≤ b₁) :
      IntervalIntegrable (fun a => ∫ b in b₀..b₁, haldaneTextureCurvature x y z (a, b))
        volume 0 (2 * Real.pi) := by
    have h2 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2]
    simp only [intervalIntegral.integral_of_le hb]
    have hprod : Integrable (Function.uncurry fun a b => haldaneTextureCurvature x y z (a, b))
        ((volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict (Ioc b₀ b₁))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hcurv2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact hprod.integral_prod_left
  have hsplit : (∫ a in (0 : ℝ)..(2 * Real.pi), ∫ b in (0 : ℝ)..(2 * Real.pi),
      haldaneTextureCurvature x y z (a, b)) =
      (∫ a in (0 : ℝ)..(2 * Real.pi), ∫ b in (0 : ℝ)..Real.pi,
        haldaneTextureCurvature x y z (a, b)) +
      ∫ a in (0 : ℝ)..(2 * Real.pi), ∫ b in Real.pi..(2 * Real.pi),
        haldaneTextureCurvature x y z (a, b) := by
    rw [← intervalIntegral.integral_add (houter 0 Real.pi Real.pi_pos.le)
      (houter Real.pi (2 * Real.pi) (by linarith [Real.pi_pos]))]
    apply intervalIntegral.integral_congr
    intro a _
    have hc' : Continuous fun b => haldaneTextureCurvature x y z (a, b) :=
      hcurv.comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc'.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)).symm
  -- Each band avoids one pole.
  have hsinlo (k : P₂) (hk : k.2 ∈ Icc 0 Real.pi) : 0 ≤ Real.sin k.2 :=
    Real.sin_nonneg_of_nonneg_of_le_pi hk.1 hk.2
  have hsinhi (k : P₂) (hk : k.2 ∈ Icc Real.pi (2 * Real.pi)) : Real.sin k.2 ≤ 0 := by
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := k.2 - Real.pi)
      (by linarith [hk.1]) (by linarith [hk.2])
    rw [Real.sin_sub_pi] at h
    linarith
  have hrot : (fun a b => haldaneTextureCurvature x (fun p => -y p) (fun p => -z p) (a, b)) =
      fun a b => haldaneTextureCurvature x y z (a, b) := by
    funext a b; exact haldane_rotated_curvature x y z (a, b)
  have hbandN (b₀ b₁ : ℝ) (hb : b₀ ≤ b₁) (hreg : ∀ k : P₂, k.2 ∈ Icc b₀ b₁ → 1 + z k ≠ 0) :
      (∫ a in (0 : ℝ)..(2 * Real.pi), ∫ b in b₀..b₁, haldaneTextureCurvature x y z (a, b)) =
        -∫ a in (0 : ℝ)..(2 * Real.pi), (AN (a, b₁) - AN (a, b₀)) :=
    haldane_texture_band_flux b₀ b₁ hb x y z hx hy hz hunit hreg
      (hpx _ (Or.inl rfl)) (hpy _ (Or.inl rfl)) (hpz _ (Or.inl rfl))
  have hbandS (b₀ b₁ : ℝ) (hb : b₀ ≤ b₁)
      (hreg : ∀ k : P₂, k.2 ∈ Icc b₀ b₁ → 1 + -z k ≠ 0) :
      (∫ a in (0 : ℝ)..(2 * Real.pi), ∫ b in b₀..b₁, haldaneTextureCurvature x y z (a, b)) =
        -∫ a in (0 : ℝ)..(2 * Real.pi), (AS (a, b₁) - AS (a, b₀)) := by
    have h := haldane_texture_band_flux b₀ b₁ hb x (fun p => -y p) (fun p => -z p) hx hny hnz hunit' hreg
      (hpx _ (Or.inl rfl)) (hpny _ (Or.inl rfl)) (hpnz _ (Or.inl rfl))
    simp only [haldane_rotated_curvature] at h
    exact h
  have hpi2 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
  rw [hsplit]
  by_cases hcpos : 0 < c
  · -- North pole only in the upper band, south pole only in the lower band.
    have hlo := hbandS 0 Real.pi Real.pi_pos.le (by
      intro k hk he
      obtain ⟨h0x, h0y, hneg⟩ := hpole k (-1) (Or.inr rfl) (by linarith only [he])
      have := (hic_valley_sign m c hm k h0x h0y).1 (hsinlo k hk)
      nlinarith)
    have hhi := hbandN Real.pi (2 * Real.pi) (by linarith [Real.pi_pos]) (by
      intro k hk he
      obtain ⟨h0x, h0y, hneg⟩ := hpole k 1 (Or.inl rfl) (by linarith only [he])
      have := (hic_valley_sign m c hm k h0x h0y).2 (hsinhi k hk)
      nlinarith)
    rw [hlo, hhi, if_pos hcpos]
    simp only [hN2pi]
    rw [intervalIntegral.integral_sub (hlineS _ Real.sin_pi) (hlineS _ Real.sin_zero),
      intervalIntegral.integral_sub (hlineN _ Real.sin_zero) (hlineN _ Real.sin_pi)]
    linarith [hIpi, hI0]
  · have hcneg : c < 0 := lt_of_le_of_ne (not_lt.mp hcpos) hc
    have hlo := hbandN 0 Real.pi Real.pi_pos.le (by
      intro k hk he
      obtain ⟨h0x, h0y, hneg⟩ := hpole k 1 (Or.inl rfl) (by linarith only [he])
      have := (hic_valley_sign m c hm k h0x h0y).1 (hsinlo k hk)
      nlinarith)
    have hhi := hbandS Real.pi (2 * Real.pi) (by linarith [Real.pi_pos]) (by
      intro k hk he
      obtain ⟨h0x, h0y, hneg⟩ := hpole k (-1) (Or.inr rfl) (by linarith only [he])
      have := (hic_valley_sign m c hm k h0x h0y).2 (hsinhi k hk)
      nlinarith)
    rw [hlo, hhi, if_neg hcpos]
    simp only [hS2pi]
    rw [intervalIntegral.integral_sub (hlineN _ Real.sin_pi) (hlineN _ Real.sin_zero),
      intervalIntegral.integral_sub (hlineS _ Real.sin_zero) (hlineS _ Real.sin_pi)]
    linarith [hIpi, hI0]

/-- At every gapped parameter the Chern number of the occupied Haldane band,
`(1/2π)∫Ω`, equals the signed valley index: `sgn c` in the opposite-mass
region and `0` in the exterior. -/
theorem haldane_chern_eq_valley_index (m c : ℝ) (hgap : m ^ 2 ≠ 27 * c ^ 2) :
    (1 / (2 * Real.pi)) *
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        haldaneTextureCurvature
          (fun k => haldaneAngleX k / haldaneAngleRadius m c k)
          (fun k => haldaneAngleY k / haldaneAngleRadius m c k)
          (fun k => haldaneAngleZ m c k / haldaneAngleRadius m c k) (x, y)) =
      haldaneNorthValleyIndex m c := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [haldane_north_valley_index m c hgap]
  rcases lt_or_gt_of_ne hgap with hin | hout
  · rw [haldane_interior_berry_flux m c hin, if_pos hin]
    by_cases hcpos : 0 < c
    · simp only [if_pos hcpos]; field_simp; norm_num
    · simp only [if_neg hcpos]; field_simp; push_cast; ring
  · rw [haldane_exterior_zero_berry_flux m c hout, if_neg (not_lt.mpr hout.le)]
    simp

end Coelestis.CondensedMatter
