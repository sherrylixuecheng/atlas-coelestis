import Mathlib

/-!
# NP-16 · Surface-energy coefficient `2/5` of the Bohr–Wheeler quadrupole deformation

NP-16 (`NuclearPhysics.BohrWheelerQuadrupole`) takes the quadratic energy change of a liquid
drop in one quadrupole mode, `(2/5 E_S − 1/5 E_C) α²`, as input. This module derives the
surface half: the coefficient `2/5` of the surface energy.

Setting. An axially symmetric surface `r = R(θ)` has area
`2π ∫₀^π R √(R² + R'²) sin θ dθ` (`axisymmetricArea`) and encloses the volume
`(2π/3) ∫₀^π R³ sin θ dθ` (`axisymmetricVolume`). The quadrupole shape of Bohr and Wheeler
(1939, Eq. (1) restricted to `n = 2`) is `R(θ) = R₀ λ (1 + α P₂(cos θ))`, with the scale
factor `λ = λ(α) > 0` fixed by incompressibility: the deformed drop has the volume `4πR₀³/3`
of the sphere (hypothesis `hVol`, for `|α| < 1/2`). The surface energy is the surface tension
times the area, so `E_S = 4πR₀²σ` for the sphere.

Result. `(A(α) − 4πR₀²)/α² → (2/5)·4πR₀²` as `α → 0`, i.e.
`A(α) = 4πR₀² (1 + (2/5) α² + o(α²))`, and the same for the surface energy.

Proof sketch. With `u = cos θ` the area is `2π R₀² λ² ∫₋₁¹ (1 + αP₂) √((1 + αP₂)² + 9α²u²(1 − u²)) du`
and the volume `(4π/3) R₀³ λ³ (1 + 3α²/5 + 2α³/35)`. For `a ≥ 1/2`, `b ≥ 0`,
`0 ≤ a² + b/2 − a√(a² + b) ≤ b²/2`; the polynomial part integrates to `2 + 8α²/5`, the error is
`O(α⁴)`. Incompressibility gives `λ³ = 1/(1 + 3α²/5 + 2α³/35)`, so
`(λ² − 1)/α² → −2/5`, and `2π R₀² (2·(−2/5) + 8/5) = (2/5)·4πR₀²`.

Not covered: the Coulomb coefficient `−1/5 E_C` (self-energy of the deformed uniformly
charged drop), higher multipoles and higher orders in `α`.

Catalogue: NP-16 (surface half of the assumed coefficients). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology

/-- The Legendre polynomial `P₂(u) = (3u² − 1)/2`. -/
noncomputable def legendreP2 (u : ℝ) : ℝ := (3 * u ^ 2 - 1) / 2

/-- Area of the axially symmetric surface `r = R(θ)`: `2π ∫₀^π R √(R² + R'²) sin θ dθ`. -/
noncomputable def axisymmetricArea (R : ℝ → ℝ) : ℝ :=
  2 * π * ∫ θ in (0 : ℝ)..π, R θ * √(R θ ^ 2 + deriv R θ ^ 2) * sin θ

/-- Volume enclosed by the axially symmetric surface `r = R(θ)`: `(2π/3) ∫₀^π R³ sin θ dθ`. -/
noncomputable def axisymmetricVolume (R : ℝ → ℝ) : ℝ :=
  2 * π / 3 * ∫ θ in (0 : ℝ)..π, R θ ^ 3 * sin θ

/-- The quadrupole-deformed liquid-drop surface `R(θ) = R₀ λ (1 + α P₂(cos θ))`. -/
noncomputable def quadrupoleShape (R₀ scale α : ℝ) (θ : ℝ) : ℝ :=
  R₀ * scale * (1 + α * legendreP2 (cos θ))

/-! Proof-only definitions and lemmas. -/

/-- The area integrand in the variable `u = cos θ`, with the scale `(R₀λ)²` removed. -/
private noncomputable def quadrupoleAreaKernel (α u : ℝ) : ℝ :=
  (1 + α * legendreP2 u) * √((1 + α * legendreP2 u) ^ 2 + 9 * α ^ 2 * (u ^ 2 * (1 - u ^ 2)))

/-- The volume factor `1 + 3α²/5 + 2α³/35`. -/
private noncomputable def quadrupoleVolumeFactor (α : ℝ) : ℝ := 1 + 3 / 5 * α ^ 2 + 2 / 35 * α ^ 3

private theorem hasDerivAt_quadrupoleShape (R₀ l α θ : ℝ) :
    HasDerivAt (quadrupoleShape R₀ l α) (-3 * R₀ * l * α * cos θ * sin θ) θ := by
  have hc := Real.hasDerivAt_cos θ
  have h := ((((hc.pow 2).const_mul 3).sub_const 1).div_const 2).const_mul α
    |>.const_add 1 |>.const_mul (R₀ * l)
  unfold quadrupoleShape legendreP2
  convert h using 1
  push_cast
  ring

private theorem continuous_quadrupoleAreaKernel (α : ℝ) :
    Continuous (quadrupoleAreaKernel α) := by
  unfold quadrupoleAreaKernel legendreP2
  fun_prop

/-- Substitution `u = cos θ`. -/
private theorem integral_cos_sub (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ θ in (0 : ℝ)..π, g (cos θ) * sin θ = ∫ u in (-1 : ℝ)..1, g u := by
  have h := integral_comp_mul_deriv (a := 0) (b := π) (f := cos) (f' := fun x => -sin x)
    (g := g) (fun x _ => Real.hasDerivAt_cos x) continuous_sin.neg.continuousOn hg
  rw [cos_zero, cos_pi] at h
  have h1 : ∫ θ in (0 : ℝ)..π, g (cos θ) * sin θ =
      -∫ θ in (0 : ℝ)..π, (g ∘ cos) θ * -sin θ := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext θ
    simp
  rw [h1, h, intervalIntegral.integral_symm, neg_neg]

/-- Polynomial integrals over `[-1, 1]`. -/
private theorem integral_even_poly (c₀ c₂ c₄ c₆ : ℝ) :
    ∫ u in (-1 : ℝ)..1, (c₀ + c₂ * u ^ 2 + c₄ * u ^ 4 + c₆ * u ^ 6) =
      2 * c₀ + 2 / 3 * c₂ + 2 / 5 * c₄ + 2 / 7 * c₆ := by
  have i0 : IntervalIntegrable (fun _ : ℝ => c₀) volume (-1) 1 := intervalIntegrable_const
  have i2 : IntervalIntegrable (fun u : ℝ => c₂ * u ^ 2) volume (-1) 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have i4 : IntervalIntegrable (fun u : ℝ => c₄ * u ^ 4) volume (-1) 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have i6 : IntervalIntegrable (fun u : ℝ => c₆ * u ^ 6) volume (-1) 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_add ((i0.add i2).add i4) i6,
    intervalIntegral.integral_add (i0.add i2) i4, intervalIntegral.integral_add i0 i2]
  simp only [intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
  norm_num
  ring

/-- The area of the quadrupole shape in the variable `u = cos θ`. -/
private theorem axisymmetricArea_quadrupoleShape (R₀ l α : ℝ) (hScale : 0 ≤ R₀ * l) :
    axisymmetricArea (quadrupoleShape R₀ l α) =
      2 * π * (R₀ * l) ^ 2 * ∫ u in (-1 : ℝ)..1, quadrupoleAreaKernel α u := by
  have hpt : ∀ θ, quadrupoleShape R₀ l α θ *
      √(quadrupoleShape R₀ l α θ ^ 2 + deriv (quadrupoleShape R₀ l α) θ ^ 2) * sin θ =
      (fun u => (R₀ * l) ^ 2 * quadrupoleAreaKernel α u) (cos θ) * sin θ := by
    intro θ
    rw [(hasDerivAt_quadrupoleShape R₀ l α θ).deriv]
    have hin : quadrupoleShape R₀ l α θ ^ 2 + (-3 * R₀ * l * α * cos θ * sin θ) ^ 2 =
        (R₀ * l) ^ 2 * ((1 + α * legendreP2 (cos θ)) ^ 2 +
          9 * α ^ 2 * (cos θ ^ 2 * (1 - cos θ ^ 2))) := by
      rw [← sin_sq]; simp only [quadrupoleShape]; ring
    rw [hin, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hScale]
    simp only [quadrupoleShape, quadrupoleAreaKernel]
    ring
  unfold axisymmetricArea
  simp_rw [hpt]
  rw [integral_cos_sub _ ((continuous_quadrupoleAreaKernel α).const_mul _),
    intervalIntegral.integral_const_mul]
  ring

/-- `0 ≤ a² + b/2 − a√(a² + b) ≤ b²/2` for `a ≥ 1/2`, `b ≥ 0`. -/
private theorem sqrt_expansion_bounds (a b : ℝ) (ha : 1 / 2 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a ^ 2 + b / 2 - a * √(a ^ 2 + b) ∧ a ^ 2 + b / 2 - a * √(a ^ 2 + b) ≤ b ^ 2 / 2 := by
  set t := √(a ^ 2 + b) with ht
  have ht2 : t ^ 2 = a ^ 2 + b := Real.sq_sqrt (by positivity)
  have hta : a ≤ t := by
    rw [ht]
    calc a = √(a ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ √(a ^ 2 + b) := Real.sqrt_le_sqrt (by linarith)
  have hid : a ^ 2 + b / 2 - a * t = (t - a) ^ 2 / 2 := by nlinarith
  have hle : t - a ≤ b := by nlinarith
  rw [hid]
  constructor
  · positivity
  · have : (t - a) ^ 2 ≤ b ^ 2 := by nlinarith
    linarith

private theorem legendreP2_bounds (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
    -1 / 2 ≤ legendreP2 u ∧ legendreP2 u ≤ 1 := by
  have h : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  unfold legendreP2
  constructor <;> nlinarith [sq_nonneg u]

/-- The area integral is `2 + 8α²/5` up to a nonnegative error of order `α⁴`. -/
private theorem areaKernel_integral_bounds (α : ℝ) (hα : |α| ≤ 1 / 2) :
    0 ≤ 2 + 8 / 5 * α ^ 2 - ∫ u in (-1 : ℝ)..1, quadrupoleAreaKernel α u ∧
      2 + 8 / 5 * α ^ 2 - ∫ u in (-1 : ℝ)..1, quadrupoleAreaKernel α u ≤ 81 / 16 * α ^ 4 := by
  set P : ℝ → ℝ := fun u => (1 + α * legendreP2 u) ^ 2 + 9 * α ^ 2 * (u ^ 2 * (1 - u ^ 2)) / 2
    with hP
  have hPcont : Continuous P := by rw [hP]; unfold legendreP2; fun_prop
  have hPint : ∫ u in (-1 : ℝ)..1, P u = 2 + 8 / 5 * α ^ 2 := by
    have hpoly : P = fun u => (1 - α / 2) ^ 2 + (2 * (1 - α / 2) * (3 / 2 * α) + 9 / 2 * α ^ 2) *
        u ^ 2 + ((3 / 2 * α) ^ 2 - 9 / 2 * α ^ 2) * u ^ 4 + 0 * u ^ 6 := by
      funext u; rw [hP]; unfold legendreP2; ring
    rw [hpoly, integral_even_poly]
    ring
  have hK := continuous_quadrupoleAreaKernel α
  have hdiff : 2 + 8 / 5 * α ^ 2 - ∫ u in (-1 : ℝ)..1, quadrupoleAreaKernel α u =
      ∫ u in (-1 : ℝ)..1, (P u - quadrupoleAreaKernel α u) := by
    rw [intervalIntegral.integral_sub (hPcont.intervalIntegrable _ _) (hK.intervalIntegrable _ _),
      hPint]
  have hα2 : α ^ 2 ≤ 1 / 4 := by
    have := sq_abs α
    nlinarith [abs_nonneg α]
  have hpt : ∀ u ∈ Icc (-1 : ℝ) 1, 0 ≤ P u - quadrupoleAreaKernel α u ∧
      P u - quadrupoleAreaKernel α u ≤ 81 / 32 * α ^ 4 := by
    intro u hu
    obtain ⟨hlo, hhi⟩ := legendreP2_bounds u hu
    have ha : 1 / 2 ≤ 1 + α * legendreP2 u := by
      have : |α * legendreP2 u| ≤ 1 / 2 := by
        rw [abs_mul]
        have hPabs : |legendreP2 u| ≤ 1 := abs_le.2 ⟨by linarith, hhi⟩
        nlinarith [abs_nonneg α, abs_nonneg (legendreP2 u)]
      linarith [neg_abs_le (α * legendreP2 u)]
    have hq0 : 0 ≤ u ^ 2 * (1 - u ^ 2) := by
      have : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      positivity
    have hq1 : u ^ 2 * (1 - u ^ 2) ≤ 1 / 4 := by nlinarith [sq_nonneg (u ^ 2 - 1 / 2)]
    have hb : 0 ≤ 9 * α ^ 2 * (u ^ 2 * (1 - u ^ 2)) := by positivity
    obtain ⟨h1, h2⟩ := sqrt_expansion_bounds (1 + α * legendreP2 u)
      (9 * α ^ 2 * (u ^ 2 * (1 - u ^ 2))) ha hb
    have heq : P u - quadrupoleAreaKernel α u = (1 + α * legendreP2 u) ^ 2 +
        9 * α ^ 2 * (u ^ 2 * (1 - u ^ 2)) / 2 - (1 + α * legendreP2 u) *
          √((1 + α * legendreP2 u) ^ 2 + 9 * α ^ 2 * (u ^ 2 * (1 - u ^ 2))) := by
      simp only [hP, quadrupoleAreaKernel]
    rw [heq]
    refine ⟨h1, h2.trans ?_⟩
    have hb2 : (9 * α ^ 2 * (u ^ 2 * (1 - u ^ 2))) ^ 2 ≤ (9 * α ^ 2 * (1 / 4)) ^ 2 := by
      apply pow_le_pow_left₀ hb
      exact mul_le_mul_of_nonneg_left hq1 (by positivity)
    nlinarith
  have hcd : Continuous (fun u => P u - quadrupoleAreaKernel α u) := hPcont.sub hK
  rw [hdiff]
  constructor
  · exact intervalIntegral.integral_nonneg (by norm_num) (fun u hu => (hpt u hu).1)
  · have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := -1) (b := 1)
      (by norm_num) (hcd.intervalIntegrable _ _)
      (intervalIntegrable_const (c := 81 / 32 * α ^ 4))
      (fun u hu => (hpt u hu).2)
    rw [intervalIntegral.integral_const] at hmono
    simp only [smul_eq_mul] at hmono
    linarith

/-- **Volume of the quadrupole shape.** `V = (4π/3)(R₀λ)³(1 + 3α²/5 + 2α³/35)`. -/
theorem axisymmetricVolume_quadrupoleShape (R₀ l α : ℝ) :
    axisymmetricVolume (quadrupoleShape R₀ l α) =
      4 * π / 3 * (R₀ * l) ^ 3 * (1 + 3 / 5 * α ^ 2 + 2 / 35 * α ^ 3) := by
  have hcont : Continuous (fun u : ℝ => (R₀ * l) ^ 3 * (1 + α * legendreP2 u) ^ 3) := by
    unfold legendreP2; fun_prop
  have hpt : ∀ θ, quadrupoleShape R₀ l α θ ^ 3 * sin θ =
      (fun u : ℝ => (R₀ * l) ^ 3 * (1 + α * legendreP2 u) ^ 3) (cos θ) * sin θ := by
    intro θ; simp only [quadrupoleShape]; ring
  unfold axisymmetricVolume
  simp_rw [hpt]
  rw [integral_cos_sub _ hcont]
  have hpoly : (fun u : ℝ => (R₀ * l) ^ 3 * (1 + α * legendreP2 u) ^ 3) = fun u =>
      (R₀ * l) ^ 3 * (1 - α / 2) ^ 3 + (R₀ * l) ^ 3 * (3 * (1 - α / 2) ^ 2 * (3 / 2 * α)) * u ^ 2 +
        (R₀ * l) ^ 3 * (3 * (1 - α / 2) * (3 / 2 * α) ^ 2) * u ^ 4 +
        (R₀ * l) ^ 3 * (3 / 2 * α) ^ 3 * u ^ 6 := by
    funext u; unfold legendreP2; ring
  rw [hpoly, integral_even_poly]
  ring

/-- **NP-16 surface half.** For the incompressible quadrupole deformation
`R(θ) = R₀ λ(α)(1 + α P₂(cos θ))` of a sphere of radius `R₀`, the surface area satisfies
`(A(α) − 4πR₀²)/α² → (2/5)·4πR₀²` as `α → 0`: `A(α) = 4πR₀²(1 + (2/5)α² + o(α²))`. -/
theorem bohrWheeler_quadrupole_area_coefficient (R₀ : ℝ) (hR₀ : 0 < R₀) (scale : ℝ → ℝ)
    (hVol : ∀ α, |α| < 1 / 2 → 0 < scale α ∧
      axisymmetricVolume (quadrupoleShape R₀ (scale α) α) = 4 * π / 3 * R₀ ^ 3) :
    Tendsto (fun α => (axisymmetricArea (quadrupoleShape R₀ (scale α) α) - 4 * π * R₀ ^ 2) /
      α ^ 2) (𝓝[≠] 0) (𝓝 (2 / 5 * (4 * π * R₀ ^ 2))) := by
  -- the near-zero region
  have hnear : ∀ᶠ α in 𝓝[≠] (0 : ℝ), |α| < 1 / 2 ∧ α ≠ 0 := by
    have h1 : ∀ᶠ α in 𝓝[≠] (0 : ℝ), |α| < 1 / 2 := by
      apply nhdsWithin_le_nhds
      have : Iio (1 / 2 : ℝ) ∈ 𝓝 |(0 : ℝ)| := by
        rw [abs_zero]; exact Iio_mem_nhds (by norm_num)
      exact continuous_abs.continuousAt.preimage_mem_nhds this
    filter_upwards [h1, self_mem_nhdsWithin] with α hα hne using ⟨hα, hne⟩
  -- the volume factor
  have hsPos : ∀ α, |α| < 1 / 2 → 0 < quadrupoleVolumeFactor α := by
    intro α hα
    have h3 : |α ^ 3| ≤ 1 / 8 := by
      rw [abs_pow]
      have := abs_nonneg α
      have : |α| ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ this hα.le 3
      linarith [this]
    unfold quadrupoleVolumeFactor
    nlinarith [neg_abs_le (α ^ 3), sq_nonneg α]
  have hcube : ∀ α, |α| < 1 / 2 → scale α ^ 3 * quadrupoleVolumeFactor α = 1 := by
    intro α hα
    obtain ⟨_, hv⟩ := hVol α hα
    rw [axisymmetricVolume_quadrupoleShape] at hv
    change 4 * π / 3 * (R₀ * scale α) ^ 3 * quadrupoleVolumeFactor α = 4 * π / 3 * R₀ ^ 3 at hv
    have hR3 : 0 < R₀ ^ 3 := by positivity
    have : 4 * π / 3 * R₀ ^ 3 * (scale α ^ 3 * quadrupoleVolumeFactor α) =
        4 * π / 3 * R₀ ^ 3 * 1 := by linear_combination hv
    have hc : 4 * π / 3 * R₀ ^ 3 ≠ 0 := by positivity
    exact mul_left_cancel₀ hc this
  -- the scale tends to one
  have hsT : Tendsto quadrupoleVolumeFactor (𝓝 0) (𝓝 1) := by
    have : Continuous quadrupoleVolumeFactor := by unfold quadrupoleVolumeFactor; fun_prop
    simpa [quadrupoleVolumeFactor] using this.tendsto 0
  have hlT : Tendsto scale (𝓝[≠] 0) (𝓝 1) := by
    have hinv : Tendsto (fun α => 1 / quadrupoleVolumeFactor α) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (hsT.mono_left nhdsWithin_le_nhds).inv₀ (by norm_num)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsub : Tendsto (fun α => ‖1 / quadrupoleVolumeFactor α - 1‖) (𝓝[≠] 0) (𝓝 0) := by
      rw [← tendsto_iff_norm_sub_tendsto_zero]; exact hinv
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsub
    filter_upwards [hnear] with α hα
    obtain ⟨hl, _⟩ := hVol α hα.1
    have hs := hsPos α hα.1
    have hc := hcube α hα.1
    have h1 : 1 / quadrupoleVolumeFactor α = scale α ^ 3 := by
      field_simp; linarith
    rw [h1, Real.norm_eq_abs, Real.norm_eq_abs]
    have hfac : scale α ^ 3 - 1 = (scale α - 1) * (scale α ^ 2 + scale α + 1) := by ring
    rw [hfac, abs_mul]
    have hpos : 1 ≤ |scale α ^ 2 + scale α + 1| := by
      rw [abs_of_pos (by positivity)]; nlinarith
    nlinarith [abs_nonneg (scale α - 1)]
  -- the area integral
  set I : ℝ → ℝ := fun α => ∫ u in (-1 : ℝ)..1, quadrupoleAreaKernel α u with hI
  set J : ℝ → ℝ := fun α => 2 + 8 / 5 * α ^ 2 - I α with hJ
  have hJb : ∀ α, |α| < 1 / 2 → 0 ≤ J α ∧ J α ≤ 81 / 16 * α ^ 4 := fun α hα =>
    areaKernel_integral_bounds α hα.le
  have hJT : Tendsto (fun α => J α / α ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hb : Tendsto (fun α : ℝ => 81 / 16 * α ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun α : ℝ => 81 / 16 * α ^ 2) (𝓝 0) (𝓝 (81 / 16 * 0 ^ 2)) :=
        ((continuous_const.mul (continuous_pow 2)).tendsto 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ hb
    · filter_upwards [hnear] with α hα
      exact div_nonneg (hJb α hα.1).1 (sq_nonneg α)
    · filter_upwards [hnear] with α hα
      rw [div_le_iff₀ (lt_of_le_of_ne (sq_nonneg α) (Ne.symm (pow_ne_zero 2 hα.2)))]
      have := (hJb α hα.1).2
      nlinarith
  have hIT : Tendsto I (𝓝[≠] 0) (𝓝 2) := by
    have hJ0 : Tendsto J (𝓝[≠] 0) (𝓝 0) := by
      have hsq : Tendsto (fun α : ℝ => α ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        have : Tendsto (fun α : ℝ => α ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      have := hJT.mul hsq
      rw [zero_mul] at this
      refine this.congr' ?_
      filter_upwards [hnear] with α hα
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hα.2)
    have hpoly : Tendsto (fun α : ℝ => 2 + 8 / 5 * α ^ 2) (𝓝[≠] 0) (𝓝 2) := by
      have : Tendsto (fun α : ℝ => 2 + 8 / 5 * α ^ 2) (𝓝 0) (𝓝 (2 + 8 / 5 * 0 ^ 2)) :=
        ((continuous_const.add (continuous_const.mul (continuous_pow 2))).tendsto 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    have := hpoly.sub hJ0
    rw [sub_zero] at this
    refine this.congr' (Eventually.of_forall fun α => ?_)
    simp only [hJ]; ring
  -- the explicit form near zero
  have hform : ∀ᶠ α in 𝓝[≠] (0 : ℝ),
      (axisymmetricArea (quadrupoleShape R₀ (scale α) α) - 4 * π * R₀ ^ 2) / α ^ 2 =
        2 * π * R₀ ^ 2 * (-(3 / 5 + 2 / 35 * α) / quadrupoleVolumeFactor α *
          ((scale α + 1) / (scale α ^ 2 + scale α + 1)) * I α + 8 / 5 - J α / α ^ 2) := by
    filter_upwards [hnear] with α hα
    obtain ⟨hl, _⟩ := hVol α hα.1
    have hs := hsPos α hα.1
    have hc := hcube α hα.1
    have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.2
    have hq : scale α ^ 2 + scale α + 1 ≠ 0 := by positivity
    rw [axisymmetricArea_quadrupoleShape R₀ (scale α) α (by positivity)]
    change (2 * π * (R₀ * scale α) ^ 2 * I α - 4 * π * R₀ ^ 2) / α ^ 2 = _
    have hJα : J α = 2 + 8 / 5 * α ^ 2 - I α := rfl
    rw [hJα]
    have hl2 : scale α ^ 2 - 1 = -(α ^ 2 * (3 / 5 + 2 / 35 * α)) / quadrupoleVolumeFactor α *
        ((scale α + 1) / (scale α ^ 2 + scale α + 1)) := by
      have h3 : scale α ^ 3 - 1 = -(α ^ 2 * (3 / 5 + 2 / 35 * α)) / quadrupoleVolumeFactor α := by
        rw [eq_div_iff hs.ne']
        unfold quadrupoleVolumeFactor at hc ⊢
        linear_combination hc
      rw [← h3]
      field_simp
      ring
    have hkey : 2 * π * (R₀ * scale α) ^ 2 * I α - 4 * π * R₀ ^ 2 =
        2 * π * R₀ ^ 2 * ((scale α ^ 2 - 1) * I α + (I α - 2)) := by ring
    rw [hkey, hl2]
    have hα0 : α ≠ 0 := hα.2
    field_simp [hα0, hs.ne', hq]
    ring
  -- the limit
  have hlim : Tendsto (fun α => 2 * π * R₀ ^ 2 * (-(3 / 5 + 2 / 35 * α) / quadrupoleVolumeFactor α *
      ((scale α + 1) / (scale α ^ 2 + scale α + 1)) * I α + 8 / 5 - J α / α ^ 2))
      (𝓝[≠] 0) (𝓝 (2 * π * R₀ ^ 2 * (-(3 / 5 + 2 / 35 * 0) / 1 *
        ((1 + 1) / (1 ^ 2 + 1 + 1)) * 2 + 8 / 5 - 0))) := by
    have hlin : Tendsto (fun α : ℝ => -(3 / 5 + 2 / 35 * α)) (𝓝[≠] 0)
        (𝓝 (-(3 / 5 + 2 / 35 * 0))) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).neg.tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hsT' := hsT.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have hfrac : Tendsto (fun α => (scale α + 1) / (scale α ^ 2 + scale α + 1)) (𝓝[≠] 0)
        (𝓝 ((1 + 1) / (1 ^ 2 + 1 + 1))) :=
      (hlT.add_const 1).div (((hlT.pow 2).add hlT).add_const 1) (by norm_num)
    exact tendsto_const_nhds.mul
      ((((hlin.div hsT' one_ne_zero).mul hfrac).mul hIT).add_const (8 / 5) |>.sub hJT)
  have hval : 2 * π * R₀ ^ 2 * (-(3 / 5 + 2 / 35 * 0) / 1 * ((1 + 1) / (1 ^ 2 + 1 + 1)) * 2 +
      8 / 5 - 0) = 2 / 5 * (4 * π * R₀ ^ 2) := by ring
  rw [hval] at hlim
  exact hlim.congr' (hform.mono fun α h => h.symm)

/-- **NP-16 surface coefficient.** With surface tension `σ`, the surface energy `σ A(α)` of the
incompressible quadrupole deformation exceeds the spherical value `E_S = 4πR₀²σ` by
`(2/5) E_S α² + o(α²)`. -/
theorem bohrWheeler_quadrupole_surface_energy (R₀ σ : ℝ) (hR₀ : 0 < R₀) (scale : ℝ → ℝ)
    (hVol : ∀ α, |α| < 1 / 2 → 0 < scale α ∧
      axisymmetricVolume (quadrupoleShape R₀ (scale α) α) = 4 * π / 3 * R₀ ^ 3) :
    Tendsto (fun α => (σ * axisymmetricArea (quadrupoleShape R₀ (scale α) α) -
      4 * π * R₀ ^ 2 * σ) / α ^ 2) (𝓝[≠] 0) (𝓝 (2 / 5 * (4 * π * R₀ ^ 2 * σ))) := by
  have h := (bohrWheeler_quadrupole_area_coefficient R₀ hR₀ scale hVol).const_mul σ
  have hv : σ * (2 / 5 * (4 * π * R₀ ^ 2)) = 2 / 5 * (4 * π * R₀ ^ 2 * σ) := by ring
  rw [hv] at h
  refine h.congr' (Eventually.of_forall fun α => ?_)
  ring

end Coelestis.NuclearPhysics
