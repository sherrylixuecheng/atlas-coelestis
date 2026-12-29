import Coelestis.CondensedMatter.HaldaneInteriorChern

/-!
# CD-12 · Integrality of the two-band Chern integral for a two-chart split

Version: a two-band Bloch Hamiltonian `d(k)·σ` through its normalized texture
`n = (X, Y, Z)`, a `C²` unit vector field on `ℝ²` that is `2π`-periodic in both
reduced momenta. The occupied-band Berry curvature is the projector curvature
`n·(∂₁n × ∂₂n)/2` of `HaldaneOccupiedCurvature`. The texture admits a horizontal
two-chart split: for some height `s ∈ [0, 2π]`, the north pole is avoided on
the band `k₂ ∈ [0, s]` and the south pole on the band `k₂ ∈ [s, 2π]`.

Theorem. Under these hypotheses the Brillouin-zone integral of the curvature is
`2π` times an integer. The Chern number `(1/2π)∫Ω` is an integer, the winding
number of the planar part `(X, Y)` along the line `k₂ = s` minus that along
`k₂ = 0`. With CD-12.4 the Kubo Hall conductance of such a texture is
`e²/h` times an integer, once the two curvature conventions are identified.

Proof. The band reduction of CD-14 (`haldane_texture_band_flux`), with the
south chart taken as the north chart of the rotated texture `(X, -Y, -Z)`. The
north–south potential difference on a line where both charts are regular is the
planar angular form. Its line integral is `2π` times an integer because, for a
`C¹` closed curve `γ` avoiding `0`, `γ · exp(-∫γ'/γ)` is constant.

Not covered: textures without such a split, rank-`r` projector families, and
the identification of `PointwiseEigenbasisData.berryCurvature` with the
projector curvature of a two-band family.
Catalogue: CD-12. Proof author: Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open MeasureTheory Set

namespace Coelestis.CondensedMatter

local notation "P₂" => ℝ × ℝ

/-- The logarithmic derivative of a `C¹` closed curve that avoids `0`
integrates to `2πi` times an integer. -/
theorem closed_curve_log_deriv_integer (γ γ' : ℝ → ℂ) (T : ℝ)
    (hd : ∀ t, HasDerivAt γ (γ' t) t) (hc : Continuous γ') (hne : ∀ t, γ t ≠ 0)
    (hper : γ T = γ 0) :
    ∃ n : ℤ, (∫ t in (0 : ℝ)..T, γ' t / γ t) = n * (2 * Real.pi * Complex.I) := by
  have hγ : Continuous γ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  let f : ℝ → ℂ := fun t => γ' t / γ t
  have hf : Continuous f := hc.div hγ hne
  let F : ℝ → ℂ := fun u => ∫ t in (0 : ℝ)..u, f t
  have hF (u : ℝ) : HasDerivAt F (f u) u := (hf.integral_hasStrictDerivAt 0 u).hasDerivAt
  let g : ℝ → ℂ := fun u => γ u * Complex.exp (-F u)
  have hg (u : ℝ) : HasDerivAt g 0 u := by
    have h := (hd u).mul (hF u).neg.cexp
    convert h using 1
    simp only [f]
    field_simp [hne u]
    ring
  have hconst : g T = g 0 :=
    is_const_of_deriv_eq_zero (fun u => (hg u).differentiableAt) (fun u => (hg u).deriv) T 0
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hexp : Complex.exp (-F T) = 1 := by
    have h : γ 0 * Complex.exp (-F T) = γ 0 * 1 := by
      have := hconst
      simp only [g, hF0, neg_zero, Complex.exp_zero, mul_one, hper] at this
      rw [this, mul_one]
    exact mul_left_cancel₀ (hne 0) h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
  refine ⟨-n, ?_⟩
  change F T = _
  push_cast
  linear_combination -hn

/-- The planar angular form of a `C¹` closed planar curve that avoids the
origin integrates to `2π` times an integer. -/
theorem closed_curve_angle_form_integer (x y x' y' : ℝ → ℝ) (T : ℝ)
    (hx : ∀ t, HasDerivAt x (x' t) t) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hcx : Continuous x') (hcy : Continuous y') (hne : ∀ t, x t ^ 2 + y t ^ 2 ≠ 0)
    (hpx : x T = x 0) (hpy : y T = y 0) :
    ∃ n : ℤ, (∫ t in (0 : ℝ)..T, (x t * y' t - y t * x' t) / (x t ^ 2 + y t ^ 2)) =
      2 * Real.pi * n := by
  let γ : ℝ → ℂ := fun t => (x t : ℂ) + (y t : ℂ) * Complex.I
  let γ' : ℝ → ℂ := fun t => (x' t : ℂ) + (y' t : ℂ) * Complex.I
  have hd (t : ℝ) : HasDerivAt γ (γ' t) t :=
    ((hx t).ofReal_comp).add (((hy t).ofReal_comp).mul_const Complex.I)
  have hc : Continuous γ' := by
    have := Complex.continuous_ofReal.comp hcx
    have := Complex.continuous_ofReal.comp hcy
    fun_prop
  have hγne (t : ℝ) : γ t ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [γ] at hre him
    exact hne t (by rw [hre, him]; ring)
  have hper : γ T = γ 0 := by simp only [γ, hpx, hpy]
  obtain ⟨n, hn⟩ := closed_curve_log_deriv_integer γ γ' T hd hc hγne hper
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hint : IntervalIntegrable (fun t => γ' t / γ t) volume 0 T :=
    (hc.div hγc hγne).intervalIntegrable _ _
  have him (t : ℝ) : (γ' t / γ t).im = (x t * y' t - y t * x' t) / (x t ^ 2 + y t ^ 2) := by
    simp only [γ, γ', Complex.div_im, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im]
    ring
  refine ⟨n, ?_⟩
  have h := Complex.imCLM.intervalIntegral_comp_comm hint
  simp only [Complex.imCLM_apply, him] at h
  rw [h, hn]
  simp <;> ring

/-- North minus south chart potential, wherever both charts are regular, is the
planar angular form of the texture. -/
theorem chart_potential_difference (v : P₂) (X Y Z : P₂ → ℝ) (k : P₂)
    (hu : X k ^ 2 + Y k ^ 2 + Z k ^ 2 = 1) (hN : 1 + Z k ≠ 0) (hS : 1 - Z k ≠ 0) :
    haldaneChartPotential v X Y Z k -
        haldaneChartPotential v X (fun p => -Y p) (fun p => -Z p) k =
      (X k * haldanePartial v Y k - Y k * haldanePartial v X k) / (X k ^ 2 + Y k ^ 2) := by
  have hneg : haldanePartial v (fun p => -Y p) k = -haldanePartial v Y k := by
    unfold haldanePartial
    rw [fderiv_fun_neg]
    rfl
  have hxy : X k ^ 2 + Y k ^ 2 = (1 + Z k) * (1 - Z k) := by linear_combination hu
  have hS' : 1 + -Z k ≠ 0 := by rwa [← sub_eq_add_neg]
  unfold haldaneChartPotential
  rw [hneg, hxy]
  field_simp
  ring

set_option maxHeartbeats 1600000 in
/-- For a smooth periodic unit texture with a horizontal two-chart split, the
Brillouin-zone integral of the occupied-band curvature is `2π` times an
integer. -/
theorem texture_berry_flux_integer_of_chart_split (X Y Z : P₂ → ℝ)
    (hx : ContDiff ℝ 2 X) (hy : ContDiff ℝ 2 Y) (hz : ContDiff ℝ 2 Z)
    (hu : ∀ k, X k ^ 2 + Y k ^ 2 + Z k ^ 2 = 1)
    (hpx : ∀ d ∈ ({(2 * Real.pi, 0), (0, 2 * Real.pi)} : Set P₂), Function.Periodic X d)
    (hpy : ∀ d ∈ ({(2 * Real.pi, 0), (0, 2 * Real.pi)} : Set P₂), Function.Periodic Y d)
    (hpz : ∀ d ∈ ({(2 * Real.pi, 0), (0, 2 * Real.pi)} : Set P₂), Function.Periodic Z d)
    (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 2 * Real.pi)
    (hS : ∀ k : P₂, k.2 ∈ Icc 0 s → 1 - Z k ≠ 0)
    (hN : ∀ k : P₂, k.2 ∈ Icc s (2 * Real.pi) → 1 + Z k ≠ 0) :
    ∃ C : ℤ, (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      haldaneTextureCurvature X Y Z (x, y)) = 2 * Real.pi * C := by
  have h1 : ((2 * Real.pi, 0) : P₂) ∈ ({(2 * Real.pi, 0), (0, 2 * Real.pi)} : Set P₂) := by simp
  have h2 : ((0, 2 * Real.pi) : P₂) ∈ ({(2 * Real.pi, 0), (0, 2 * Real.pi)} : Set P₂) := by simp
  have hny : ContDiff ℝ 2 (fun p => -Y p) := hy.neg
  have hnz : ContDiff ℝ 2 (fun p => -Z p) := hz.neg
  have hu' (k : P₂) : X k ^ 2 + (-Y k) ^ 2 + (-Z k) ^ 2 = 1 := by
    rw [neg_sq, neg_sq]; exact hu k
  let AN := haldaneChartPotential (1, 0) X Y Z
  let AS := haldaneChartPotential (1, 0) X (fun p => -Y p) (fun p => -Z p)
  -- Both charts are regular on the lines `k₂ = 0` and `k₂ = s`.
  have hreg (k : P₂) (hk : k.2 = 0 ∨ k.2 = s) : 1 + Z k ≠ 0 ∧ 1 - Z k ≠ 0 := by
    rcases hk with hk | hk
    · refine ⟨?_, hS k (by rw [hk]; exact ⟨le_rfl, hs₀⟩)⟩
      have h := hN (k.1, 2 * Real.pi) ⟨hs₁, le_rfl⟩
      have hp : Z (k.1, 2 * Real.pi) = Z k := by
        have := hpz _ h2 (k.1, 0)
        simp only [Prod.mk_add_mk, add_zero, zero_add] at this
        rw [this]
        congr 1
        exact Prod.ext rfl hk.symm
      rwa [hp] at h
    · exact ⟨hN k (by rw [hk]; exact ⟨le_rfl, hs₁⟩), hS k (by rw [hk]; exact ⟨hs₀, le_rfl⟩)⟩
  have hlineN (b : ℝ) (hb : b = 0 ∨ b = s) :
      IntervalIntegrable (fun a => AN (a, b)) volume 0 (2 * Real.pi) := by
    have hc : ∀ a : ℝ, ContinuousAt AN (a, b) := fun a =>
      (haldane_potential_contDiffAt (1, 0) X Y Z hx hy hz (a, b) (hreg (a, b) hb).1).continuousAt
    apply Continuous.intervalIntegrable
    rw [continuous_iff_continuousAt]
    intro a
    exact (hc a).comp (f := fun t : ℝ => (t, b)) (by fun_prop)
  have hlineS (b : ℝ) (hb : b = 0 ∨ b = s) :
      IntervalIntegrable (fun a => AS (a, b)) volume 0 (2 * Real.pi) := by
    have hc : ∀ a : ℝ, ContinuousAt AS (a, b) := fun a =>
      (haldane_potential_contDiffAt (1, 0) X (fun p => -Y p) (fun p => -Z p) hx hny hnz (a, b)
        (by rw [← sub_eq_add_neg]; exact (hreg (a, b) hb).2)).continuousAt
    apply Continuous.intervalIntegrable
    rw [continuous_iff_continuousAt]
    intro a
    exact (hc a).comp (f := fun t : ℝ => (t, b)) (by fun_prop)
  -- The line integral of the potential difference is a winding number.
  have hwind (b : ℝ) (hb : b = 0 ∨ b = s) : ∃ n : ℤ,
      (∫ a in (0 : ℝ)..(2 * Real.pi), AN (a, b)) -
        (∫ a in (0 : ℝ)..(2 * Real.pi), AS (a, b)) = 2 * Real.pi * n := by
    rw [← intervalIntegral.integral_sub (hlineN b hb) (hlineS b hb)]
    have hdiff (a : ℝ) : AN (a, b) - AS (a, b) =
        (X (a, b) * haldanePartial (1, 0) Y (a, b) - Y (a, b) * haldanePartial (1, 0) X (a, b)) /
          (X (a, b) ^ 2 + Y (a, b) ^ 2) :=
      chart_potential_difference (1, 0) X Y Z (a, b) (hu (a, b)) (hreg (a, b) hb).1
        (hreg (a, b) hb).2
    simp only [hdiff]
    have hder (f : P₂ → ℝ) (hf : ContDiff ℝ 2 f) (t : ℝ) :
        HasDerivAt (fun a => f (a, b)) (haldanePartial (1, 0) f (t, b)) t :=
      (haldane_axis_derivative f (t, b) (hf.contDiffAt.differentiableAt (by norm_num))).1
    have hcont (f : P₂ → ℝ) (hf : ContDiff ℝ 2 f) :
        Continuous fun t => haldanePartial (1, 0) f (t, b) :=
      (haldane_partial_smooth (1, 0) f hf).continuous.comp (by fun_prop)
    apply closed_curve_angle_form_integer (fun a => X (a, b)) (fun a => Y (a, b))
      (fun t => haldanePartial (1, 0) X (t, b)) (fun t => haldanePartial (1, 0) Y (t, b))
      (2 * Real.pi) (hder X hx) (hder Y hy) (hcont X hx) (hcont Y hy)
    · intro t
      have hxy : X (t, b) ^ 2 + Y (t, b) ^ 2 = (1 + Z (t, b)) * (1 - Z (t, b)) := by
        linear_combination hu (t, b)
      rw [hxy]
      exact mul_ne_zero (hreg (t, b) hb).1 (hreg (t, b) hb).2
    · simpa using hpx _ h1 (0, b)
    · simpa using hpy _ h1 (0, b)
  -- Split the Brillouin zone at `k₂ = s`.
  have hcurv : Continuous (haldaneTextureCurvature X Y Z) := by
    have he : haldaneTextureCurvature X Y Z = fun k =>
        (X k * (haldanePartial (1, 0) Y k * haldanePartial (0, 1) Z k -
            haldanePartial (1, 0) Z k * haldanePartial (0, 1) Y k) +
          Y k * (haldanePartial (1, 0) Z k * haldanePartial (0, 1) X k -
            haldanePartial (1, 0) X k * haldanePartial (0, 1) Z k) +
          Z k * (haldanePartial (1, 0) X k * haldanePartial (0, 1) Y k -
            haldanePartial (1, 0) Y k * haldanePartial (0, 1) X k)) / 2 := by
      funext k
      simp only [haldaneTextureCurvature, haldane_occupied_curvature_formula, Complex.ofReal_re]
    rw [he]
    have := (haldane_partial_smooth (1, 0) X hx).continuous
    have := (haldane_partial_smooth (0, 1) X hx).continuous
    have := (haldane_partial_smooth (1, 0) Y hy).continuous
    have := (haldane_partial_smooth (0, 1) Y hy).continuous
    have := (haldane_partial_smooth (1, 0) Z hz).continuous
    have := (haldane_partial_smooth (0, 1) Z hz).continuous
    have := hx.continuous; have := hy.continuous; have := hz.continuous
    fun_prop
  have hcurv2 : Continuous (Function.uncurry fun a b => haldaneTextureCurvature X Y Z (a, b)) :=
    hcurv
  have houter (b₀ b₁ : ℝ) (hb : b₀ ≤ b₁) :
      IntervalIntegrable (fun a => ∫ b in b₀..b₁, haldaneTextureCurvature X Y Z (a, b))
        volume 0 (2 * Real.pi) := by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi]
    simp only [intervalIntegral.integral_of_le hb]
    have hprod : Integrable (Function.uncurry fun a b => haldaneTextureCurvature X Y Z (a, b))
        ((volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict (Ioc b₀ b₁))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hcurv2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact hprod.integral_prod_left
  have hsplit : (∫ a in (0 : ℝ)..(2 * Real.pi), ∫ b in (0 : ℝ)..(2 * Real.pi),
      haldaneTextureCurvature X Y Z (a, b)) =
      (∫ a in (0 : ℝ)..(2 * Real.pi), ∫ b in (0 : ℝ)..s, haldaneTextureCurvature X Y Z (a, b)) +
      ∫ a in (0 : ℝ)..(2 * Real.pi), ∫ b in s..(2 * Real.pi),
        haldaneTextureCurvature X Y Z (a, b) := by
    rw [← intervalIntegral.integral_add (houter 0 s hs₀) (houter s (2 * Real.pi) hs₁)]
    apply intervalIntegral.integral_congr
    intro a _
    have hc' : Continuous fun b => haldaneTextureCurvature X Y Z (a, b) :=
      hcurv.comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc'.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)).symm
  have hlo : (∫ a in (0 : ℝ)..(2 * Real.pi), ∫ b in (0 : ℝ)..s,
      haldaneTextureCurvature X Y Z (a, b)) = -∫ a in (0 : ℝ)..(2 * Real.pi), (AS (a, s) - AS (a, 0)) := by
    have h := haldane_texture_band_flux 0 s hs₀ X (fun p => -Y p) (fun p => -Z p) hx hny hnz hu'
      (fun k hk => by rw [← sub_eq_add_neg]; exact hS k hk)
      (hpx _ h1) (fun k => by simp only [hpy _ h1 k]) (fun k => by simp only [hpz _ h1 k])
    simp only [haldane_rotated_curvature] at h
    exact h
  have hhi : (∫ a in (0 : ℝ)..(2 * Real.pi), ∫ b in s..(2 * Real.pi),
      haldaneTextureCurvature X Y Z (a, b)) =
        -∫ a in (0 : ℝ)..(2 * Real.pi), (AN (a, 2 * Real.pi) - AN (a, s)) :=
    haldane_texture_band_flux s (2 * Real.pi) hs₁ X Y Z hx hy hz hu hN
      (hpx _ h1) (hpy _ h1) (hpz _ h1)
  have hN2pi (a : ℝ) : AN (a, 2 * Real.pi) = AN (a, 0) := by
    simpa using haldane_potential_periodic (1, 0) (0, 2 * Real.pi) X Y Z
      (hpx _ h2) (hpy _ h2) (hpz _ h2) (a, 0)
  obtain ⟨n₀, hn₀⟩ := hwind 0 (Or.inl rfl)
  obtain ⟨n₁, hn₁⟩ := hwind s (Or.inr rfl)
  refine ⟨n₁ - n₀, ?_⟩
  rw [hsplit, hlo, hhi]
  simp only [hN2pi]
  rw [intervalIntegral.integral_sub (hlineS s (Or.inr rfl)) (hlineS 0 (Or.inl rfl)),
    intervalIntegral.integral_sub (hlineN 0 (Or.inl rfl)) (hlineN s (Or.inr rfl))]
  push_cast
  linarith [hn₀, hn₁]

end Coelestis.CondensedMatter
