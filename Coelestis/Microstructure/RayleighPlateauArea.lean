import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# MK-54 · Rayleigh–Plateau energy criterion for a perturbed liquid cylinder

**Theory.** Plateau's statics and Rayleigh (1878): a cylinder of radius `R` whose surface energy
is proportional to its area is unstable to axisymmetric perturbations of wavenumber `k` with
`k R < 1` (wavelength `λ = 2π/k > 2πR`) and stable to those with `k R > 1`. At fixed enclosed
volume the lateral area decreases for long waves and increases for short ones. The same area
criterion underlies the Nichols–Mullins analysis of a crystalline rod.

**Setting.** One period `0 ≤ z ≤ λ = 2π/k` (`wavePeriod k`) of the surface of revolution with
radius `r_ε(z) = a (1 + ε cos k z)` (`perturbedRadius R k ε z`), where
`a = R / √(1 + ε²/2)` (`perturbationAmplitude R ε`). The enclosed volume is
`V(ε) = π ∫₀^λ r_ε² dz` (`enclosedVolume`) and the lateral area is
`A(ε) = 2π ∫₀^λ r_ε √(1 + r_ε'²) dz` (`lateralArea`), with `r_ε'` the Mathlib `deriv`.

**Assumptions** (explicit hypotheses): the radius `R > 0` and the wavenumber `k > 0`
(`hRadius`, `hWavenumber`); the amplitude obeys `|ε| ≤ 1`, so `r_ε ≥ 0` (`hSmall`); and either
`k R < 1` (`hLongWave`) or `k R > 1` (`hShortWave`). The critical case `k R = 1`, a fourth-order
question, is excluded.

**Version.** The one-parameter family above (finite-dimensional, no PDE, no kinetics):
* `enclosedVolume_eq`: `V(ε) = π R² λ` for every `ε` (volume is preserved exactly);
* `lateralArea_unperturbed`: `A(0) = 2π R λ`;
* `lateralArea_second_order`: for `|ε| ≤ 1`,
  `|A(ε) − A(0) − (π R λ / 2) ((k R)² − 1) ε²| ≤ 2π λ (R + R³k² + R⁵k⁴) ε⁴`;
* `lateralArea_decreases_of_long_wave` (`k R < 1`) and `lateralArea_increases_of_short_wave`
  (`k R > 1`): there is `ε₀ > 0` with `A(ε) < A(0)`, respectively `A(ε) > A(0)`,
  for `0 < |ε| < ε₀`.

**Proof sketch.** `r_ε' = −a ε k sin k z`. Pointwise, `1 + x/2 − x²/2 ≤ √(1 + x) ≤ 1 + x/2` for
`x ≥ 0`, so the area integrand lies between `r (1 + r'²/2) − a (a ε k)⁴` and `r (1 + r'²/2)`.
After `u = k z`, the integrals `∫ cos = ∫ sin² cos = 0` and `∫ sin² = π` over one period give
`∫₀^λ r (1 + r'²/2) dz = λ (a + a³ ε² k² / 4)`. With `a² (1 + ε²/2) = R²`, `a ≤ R` and
`R − a ≤ R ε²/4`, the remainder is bounded by a multiple of `ε⁴`. The sign statements follow
because `(π R λ / 2) ((k R)² − 1)` is negative for `k R < 1` and positive for `k R > 1`.

**Not covered.** General volume-preserving perturbations (only the single cosine mode with the
stated amplitude normalization), non-axisymmetric modes, the critical case `k R = 1`, the
inviscid-jet growth rate of Rayleigh and the surface-diffusion kinetics of Nichols and Mullins.

Catalogue id: MK-?? (proposed; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

open MeasureTheory intervalIntegral

/-- Amplitude `a = R / √(1 + ε²/2)` that keeps the enclosed volume of the perturbed cylinder
equal to `π R² λ`. -/
noncomputable def perturbationAmplitude (R ε : ℝ) : ℝ :=
  R / Real.sqrt (1 + ε ^ 2 / 2)

/-- One wavelength `λ = 2π / k`. -/
noncomputable def wavePeriod (k : ℝ) : ℝ :=
  2 * Real.pi / k

/-- Radius `r_ε(z) = a (1 + ε cos k z)` of the axisymmetrically perturbed cylinder. -/
noncomputable def perturbedRadius (R k ε z : ℝ) : ℝ :=
  perturbationAmplitude R ε * (1 + ε * Real.cos (k * z))

/-- Volume `π ∫₀^λ r_ε(z)² dz` enclosed by one period of the perturbed cylinder. -/
noncomputable def enclosedVolume (R k ε : ℝ) : ℝ :=
  Real.pi * ∫ z in (0 : ℝ)..wavePeriod k, perturbedRadius R k ε z ^ 2

/-- Lateral area `2π ∫₀^λ r_ε(z) √(1 + r_ε'(z)²) dz` of one period of the perturbed cylinder. -/
noncomputable def lateralArea (R k ε : ℝ) : ℝ :=
  2 * Real.pi * ∫ z in (0 : ℝ)..wavePeriod k,
    perturbedRadius R k ε z * Real.sqrt (1 + deriv (perturbedRadius R k ε) z ^ 2)

/-! ### Proof-only helpers -/

/-- Integrand `r (1 + r'²/2)` in the variable `u = k z`. -/
private noncomputable def upperProfile (a ε k u : ℝ) : ℝ :=
  a * (1 + ε * Real.cos u) * (1 + (a * ε * k * Real.sin u) ^ 2 / 2)

/-- Integrand `r²` in the variable `u = k z`. -/
private noncomputable def squareProfile (a ε u : ℝ) : ℝ :=
  (a * (1 + ε * Real.cos u)) ^ 2

private lemma wavePeriod_pos {k : ℝ} (hk : 0 < k) : 0 < wavePeriod k :=
  div_pos (mul_pos two_pos Real.pi_pos) hk

private lemma mul_wavePeriod {k : ℝ} (hk : 0 < k) : k * wavePeriod k = 2 * Real.pi := by
  rw [wavePeriod, mul_div_assoc', mul_div_cancel_left₀ _ hk.ne']

private lemma integral_comp_wave (g : ℝ → ℝ) {k : ℝ} (hk : 0 < k) :
    (∫ z in (0 : ℝ)..wavePeriod k, g (k * z)) = k⁻¹ * ∫ u in (0 : ℝ)..2 * Real.pi, g u := by
  rw [intervalIntegral.integral_comp_mul_left g hk.ne', smul_eq_mul, mul_zero, mul_wavePeriod hk]

private lemma amp_pos {R : ℝ} (hR : 0 < R) (ε : ℝ) : 0 < perturbationAmplitude R ε :=
  div_pos hR (Real.sqrt_pos.2 (by positivity))

private lemma amp_sq (R ε : ℝ) :
    perturbationAmplitude R ε ^ 2 * (1 + ε ^ 2 / 2) = R ^ 2 := by
  have hpos : (0 : ℝ) < 1 + ε ^ 2 / 2 := by positivity
  rw [perturbationAmplitude, div_pow, Real.sq_sqrt hpos.le, div_mul_cancel₀ _ hpos.ne']

private lemma amp_zero (R : ℝ) : perturbationAmplitude R 0 = R := by
  simp [perturbationAmplitude]

private lemma deriv_perturbedRadius (R k ε z : ℝ) :
    deriv (perturbedRadius R k ε) z =
      -(perturbationAmplitude R ε * ε * k * Real.sin (k * z)) := by
  have hkz : HasDerivAt (fun y : ℝ => k * y) (k * 1) z := (hasDerivAt_id' z).const_mul k
  have h : HasDerivAt (perturbedRadius R k ε)
      (perturbationAmplitude R ε * (ε * (-Real.sin (k * z) * (k * 1)))) z :=
    ((hkz.cos.const_mul ε).const_add 1).const_mul (perturbationAmplitude R ε)
  rw [h.deriv]
  ring

private lemma integral_cos_two_pi (c : ℝ) :
    (∫ u in (0 : ℝ)..2 * Real.pi, c * Real.cos u) = 0 := by
  rw [intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_zero,
    sub_zero, mul_zero]

private lemma integral_sin_sq_cos_two_pi (c : ℝ) :
    (∫ u in (0 : ℝ)..2 * Real.pi, c * (Real.sin u ^ 2 * Real.cos u)) = 0 := by
  have h := integral_sin_pow_mul_cos_pow_odd (a := 0) (b := 2 * Real.pi) 2 0
  have hcs : (∫ u in (0 : ℝ)..2 * Real.pi, Real.sin u ^ 2 * Real.cos u) = 0 := by
    simpa using h
  rw [intervalIntegral.integral_const_mul, hcs, mul_zero]

private lemma integral_const_two_pi (c : ℝ) :
    (∫ _ in (0 : ℝ)..2 * Real.pi, c) = 2 * Real.pi * c := by
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

private lemma integral_upperProfile (a ε k : ℝ) (hk : 0 < k) :
    (∫ z in (0 : ℝ)..wavePeriod k, upperProfile a ε k (k * z)) =
      wavePeriod k * (a + a ^ 3 * ε ^ 2 * k ^ 2 / 4) := by
  rw [integral_comp_wave (upperProfile a ε k) hk]
  have hpt : ∀ u : ℝ, upperProfile a ε k u =
      (a + a * ε * Real.cos u + a ^ 3 * ε ^ 2 * k ^ 2 / 2 * Real.sin u ^ 2) +
        a ^ 3 * ε ^ 3 * k ^ 2 / 2 * (Real.sin u ^ 2 * Real.cos u) := by
    intro u
    unfold upperProfile
    ring
  have hcongr : (∫ u in (0 : ℝ)..2 * Real.pi, upperProfile a ε k u) =
      ∫ u in (0 : ℝ)..2 * Real.pi,
        ((a + a * ε * Real.cos u + a ^ 3 * ε ^ 2 * k ^ 2 / 2 * Real.sin u ^ 2) +
          a ^ 3 * ε ^ 3 * k ^ 2 / 2 * (Real.sin u ^ 2 * Real.cos u)) :=
    intervalIntegral.integral_congr (fun u _ => hpt u)
  have hc1 : IntervalIntegrable
      (fun u => a + a * ε * Real.cos u + a ^ 3 * ε ^ 2 * k ^ 2 / 2 * Real.sin u ^ 2)
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hc2 : IntervalIntegrable
      (fun u => a ^ 3 * ε ^ 3 * k ^ 2 / 2 * (Real.sin u ^ 2 * Real.cos u))
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hc11 : IntervalIntegrable (fun u => a + a * ε * Real.cos u) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hc12 : IntervalIntegrable (fun u => a ^ 3 * ε ^ 2 * k ^ 2 / 2 * Real.sin u ^ 2)
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hc111 : IntervalIntegrable (fun _ : ℝ => a) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hc112 : IntervalIntegrable (fun u => a * ε * Real.cos u) volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hsin : (∫ u in (0 : ℝ)..2 * Real.pi, a ^ 3 * ε ^ 2 * k ^ 2 / 2 * Real.sin u ^ 2) =
      a ^ 3 * ε ^ 2 * k ^ 2 / 2 * Real.pi := by
    rw [intervalIntegral.integral_const_mul, integral_sin_sq, Real.sin_zero, Real.cos_zero,
      Real.sin_two_pi, Real.cos_two_pi]
    ring
  rw [hcongr, intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_add hc11 hc12,
    intervalIntegral.integral_add hc111 hc112, integral_const_two_pi, integral_cos_two_pi, hsin,
    integral_sin_sq_cos_two_pi, wavePeriod]
  ring

private lemma integral_squareProfile (a ε k : ℝ) (hk : 0 < k) :
    (∫ z in (0 : ℝ)..wavePeriod k, squareProfile a ε (k * z)) =
      wavePeriod k * (a ^ 2 * (1 + ε ^ 2 / 2)) := by
  rw [integral_comp_wave (squareProfile a ε) hk]
  have hpt : ∀ u : ℝ, squareProfile a ε u =
      (a ^ 2 + 2 * a ^ 2 * ε * Real.cos u) + a ^ 2 * ε ^ 2 * Real.cos u ^ 2 := by
    intro u
    unfold squareProfile
    ring
  have hcongr : (∫ u in (0 : ℝ)..2 * Real.pi, squareProfile a ε u) =
      ∫ u in (0 : ℝ)..2 * Real.pi,
        ((a ^ 2 + 2 * a ^ 2 * ε * Real.cos u) + a ^ 2 * ε ^ 2 * Real.cos u ^ 2) :=
    intervalIntegral.integral_congr (fun u _ => hpt u)
  have hc1 : IntervalIntegrable (fun u => a ^ 2 + 2 * a ^ 2 * ε * Real.cos u)
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hc2 : IntervalIntegrable (fun u => a ^ 2 * ε ^ 2 * Real.cos u ^ 2)
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hc11 : IntervalIntegrable (fun _ : ℝ => a ^ 2) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hc12 : IntervalIntegrable (fun u => 2 * a ^ 2 * ε * Real.cos u)
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hcos : (∫ u in (0 : ℝ)..2 * Real.pi, a ^ 2 * ε ^ 2 * Real.cos u ^ 2) =
      a ^ 2 * ε ^ 2 * Real.pi := by
    rw [intervalIntegral.integral_const_mul, integral_cos_sq, Real.sin_zero, Real.cos_zero,
      Real.sin_two_pi, Real.cos_two_pi]
    ring
  rw [hcongr, intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_add hc11 hc12,
    integral_const_two_pi, integral_cos_two_pi, hcos, wavePeriod]
  ring

/-- `1 + x/2 − x²/2 ≤ √(1 + x) ≤ 1 + x/2` for `x ≥ 0`, multiplied by a radius `0 ≤ r ≤ 2a`,
with `x ≤ X`. -/
private lemma sqrt_bounds (r x a X : ℝ) (hr0 : 0 ≤ r) (hr2 : r ≤ 2 * a) (hx0 : 0 ≤ x)
    (hxX : x ≤ X) :
    r * (1 + x / 2) - a * X ^ 2 ≤ r * Real.sqrt (1 + x) ∧
      r * Real.sqrt (1 + x) ≤ r * (1 + x / 2) := by
  generalize hs : Real.sqrt (1 + x) = s
  have hs0 : 0 ≤ s := by
    rw [← hs]
    exact Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + x := by
    rw [← hs]
    exact Real.sq_sqrt (by linarith)
  have hup : s ≤ 1 + x / 2 := by linarith [sq_nonneg (s - 1)]
  have hlow : 1 + x / 2 - x ^ 2 / 2 ≤ s := by
    have hx : x = s ^ 2 - 1 := by linarith
    have hx2 : x ^ 2 = (s ^ 2 - 1) ^ 2 := by rw [hx]
    have key : 0 ≤ (s - 1) ^ 2 * (s ^ 2 + 2 * s) :=
      mul_nonneg (sq_nonneg (s - 1)) (add_nonneg (sq_nonneg s) (mul_nonneg zero_le_two hs0))
    linarith [key, hx, hx2]
  refine ⟨?_, mul_le_mul_of_nonneg_left hup hr0⟩
  have h1 : r * (1 + x / 2 - x ^ 2 / 2) ≤ r * s := mul_le_mul_of_nonneg_left hlow hr0
  have h2 : r * x ^ 2 ≤ 2 * a * X ^ 2 :=
    mul_le_mul hr2 (pow_le_pow_left₀ hx0 hxX 2) (sq_nonneg x) (by linarith)
  linarith

/-- Two-sided bound on the area integral of one period, for a general amplitude `a ≥ 0`. -/
private lemma integral_bounds (a ε k : ℝ) (ha : 0 ≤ a) (hk : 0 < k) (hε : |ε| ≤ 1) :
    wavePeriod k * (a + a ^ 3 * ε ^ 2 * k ^ 2 / 4) - wavePeriod k * (a * ((a * ε * k) ^ 2) ^ 2) ≤
        (∫ z in (0 : ℝ)..wavePeriod k,
          a * (1 + ε * Real.cos (k * z)) * Real.sqrt (1 + (a * ε * k * Real.sin (k * z)) ^ 2)) ∧
      (∫ z in (0 : ℝ)..wavePeriod k,
          a * (1 + ε * Real.cos (k * z)) * Real.sqrt (1 + (a * ε * k * Real.sin (k * z)) ^ 2)) ≤
        wavePeriod k * (a + a ^ 3 * ε ^ 2 * k ^ 2 / 4) := by
  have hL := wavePeriod_pos hk
  have hpt : ∀ z : ℝ,
      upperProfile a ε k (k * z) - a * ((a * ε * k) ^ 2) ^ 2 ≤
          a * (1 + ε * Real.cos (k * z)) * Real.sqrt (1 + (a * ε * k * Real.sin (k * z)) ^ 2) ∧
        a * (1 + ε * Real.cos (k * z)) * Real.sqrt (1 + (a * ε * k * Real.sin (k * z)) ^ 2) ≤
          upperProfile a ε k (k * z) := by
    intro z
    have hc := Real.abs_cos_le_one (k * z)
    have hprod : |ε| * |Real.cos (k * z)| ≤ 1 * 1 :=
      mul_le_mul hε hc (abs_nonneg _) zero_le_one
    rw [one_mul, ← abs_mul] at hprod
    have hec := abs_le.1 hprod
    have hr0 : 0 ≤ a * (1 + ε * Real.cos (k * z)) := mul_nonneg ha (by linarith [hec.1])
    have hr2 : a * (1 + ε * Real.cos (k * z)) ≤ 2 * a := by
      have := mul_le_mul_of_nonneg_left hec.2 ha
      linarith
    have hx0 : 0 ≤ (a * ε * k * Real.sin (k * z)) ^ 2 := sq_nonneg _
    have hxX : (a * ε * k * Real.sin (k * z)) ^ 2 ≤ (a * ε * k) ^ 2 := by
      have heq : (a * ε * k * Real.sin (k * z)) ^ 2 = (a * ε * k) ^ 2 * Real.sin (k * z) ^ 2 := by
        ring
      rw [heq]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.sin_sq_le_one (k * z))
    exact sqrt_bounds (a * (1 + ε * Real.cos (k * z))) ((a * ε * k * Real.sin (k * z)) ^ 2) a
      ((a * ε * k) ^ 2) hr0 hr2 hx0 hxX
  have hFc : Continuous fun z : ℝ =>
      a * (1 + ε * Real.cos (k * z)) * Real.sqrt (1 + (a * ε * k * Real.sin (k * z)) ^ 2) := by
    fun_prop
  have hUc : Continuous fun z : ℝ => upperProfile a ε k (k * z) := by
    unfold upperProfile
    fun_prop
  have hFi : IntervalIntegrable (fun z : ℝ =>
      a * (1 + ε * Real.cos (k * z)) * Real.sqrt (1 + (a * ε * k * Real.sin (k * z)) ^ 2))
      volume 0 (wavePeriod k) := hFc.intervalIntegrable _ _
  have hUi : IntervalIntegrable (fun z : ℝ => upperProfile a ε k (k * z))
      volume 0 (wavePeriod k) := hUc.intervalIntegrable _ _
  have hCi : IntervalIntegrable (fun _ : ℝ => a * ((a * ε * k) ^ 2) ^ 2)
      volume 0 (wavePeriod k) := continuous_const.intervalIntegrable _ _
  have hLi : IntervalIntegrable (fun z : ℝ => upperProfile a ε k (k * z) - a * ((a * ε * k) ^ 2) ^ 2)
      volume 0 (wavePeriod k) := hUi.sub hCi
  have hlow : (∫ z in (0 : ℝ)..wavePeriod k,
        (upperProfile a ε k (k * z) - a * ((a * ε * k) ^ 2) ^ 2)) ≤
      ∫ z in (0 : ℝ)..wavePeriod k,
        a * (1 + ε * Real.cos (k * z)) * Real.sqrt (1 + (a * ε * k * Real.sin (k * z)) ^ 2) :=
    intervalIntegral.integral_mono_on hL.le hLi hFi (fun z _ => (hpt z).1)
  have hupp : (∫ z in (0 : ℝ)..wavePeriod k,
        a * (1 + ε * Real.cos (k * z)) * Real.sqrt (1 + (a * ε * k * Real.sin (k * z)) ^ 2)) ≤
      ∫ z in (0 : ℝ)..wavePeriod k, upperProfile a ε k (k * z) :=
    intervalIntegral.integral_mono_on hL.le hFi hUi (fun z _ => (hpt z).2)
  have hsub : (∫ z in (0 : ℝ)..wavePeriod k,
        (upperProfile a ε k (k * z) - a * ((a * ε * k) ^ 2) ^ 2)) =
      wavePeriod k * (a + a ^ 3 * ε ^ 2 * k ^ 2 / 4) -
        wavePeriod k * (a * ((a * ε * k) ^ 2) ^ 2) := by
    rw [intervalIntegral.integral_sub hUi hCi, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, integral_upperProfile a ε k hk]
  rw [hsub] at hlow
  rw [integral_upperProfile a ε k hk] at hupp
  exact ⟨hlow, hupp⟩

private lemma lateralArea_eq (R k ε : ℝ) :
    lateralArea R k ε = 2 * Real.pi * ∫ z in (0 : ℝ)..wavePeriod k,
      perturbationAmplitude R ε * (1 + ε * Real.cos (k * z)) *
        Real.sqrt (1 + (perturbationAmplitude R ε * ε * k * Real.sin (k * z)) ^ 2) := by
  unfold lateralArea
  congr 1
  apply intervalIntegral.integral_congr
  intro z _
  simp only [deriv_perturbedRadius, neg_sq, perturbedRadius]

private lemma lateralArea_bounds (R k ε : ℝ) (hR : 0 < R) (hk : 0 < k) (hε : |ε| ≤ 1) :
    2 * Real.pi * (wavePeriod k * (perturbationAmplitude R ε +
        perturbationAmplitude R ε ^ 3 * ε ^ 2 * k ^ 2 / 4) -
      wavePeriod k * (perturbationAmplitude R ε *
        ((perturbationAmplitude R ε * ε * k) ^ 2) ^ 2)) ≤ lateralArea R k ε ∧
    lateralArea R k ε ≤ 2 * Real.pi * (wavePeriod k * (perturbationAmplitude R ε +
        perturbationAmplitude R ε ^ 3 * ε ^ 2 * k ^ 2 / 4)) := by
  obtain ⟨hlo, hhi⟩ := integral_bounds (perturbationAmplitude R ε) ε k (amp_pos hR ε).le hk hε
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [lateralArea_eq]
  exact ⟨mul_le_mul_of_nonneg_left hlo hpi, mul_le_mul_of_nonneg_left hhi hpi⟩

/-- The algebra of the second-order estimate, for an amplitude with `a² (1 + ε²/2) = R²`. -/
private lemma second_order_algebra (R k ε a L A : ℝ) (hR : 0 < R) (ha : 0 < a) (hL : 0 < L)
    (hsq : a ^ 2 * (1 + ε ^ 2 / 2) = R ^ 2)
    (hlo : 2 * Real.pi * (L * (a + a ^ 3 * ε ^ 2 * k ^ 2 / 4) -
      L * (a * ((a * ε * k) ^ 2) ^ 2)) ≤ A)
    (hhi : A ≤ 2 * Real.pi * (L * (a + a ^ 3 * ε ^ 2 * k ^ 2 / 4))) :
    |A - 2 * Real.pi * R * L - Real.pi * R * L / 2 * ((k * R) ^ 2 - 1) * ε ^ 2| ≤
      2 * Real.pi * L * (R + R ^ 3 * k ^ 2 + R ^ 5 * k ^ 4) * ε ^ 4 := by
  have ht : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hsqle : a ^ 2 ≤ R ^ 2 := by linarith [mul_nonneg (sq_nonneg a) ht]
  have haR : a ≤ R := (abs_le_of_sq_le_sq' hsqle hR.le).2
  -- `R − a ≤ a ε² / 4 ≤ R ε² / 4`.
  have hRa1 : R - a ≤ a * ε ^ 2 / 4 := by
    have h1 : 2 * a * R ≤ R ^ 2 + a ^ 2 := by linarith [sq_nonneg (R - a)]
    have h2 : a * (R - a) ≤ a * (a * ε ^ 2 / 4) := by linarith
    exact le_of_mul_le_mul_left h2 ha
  have hRa2 : R - a ≤ R * ε ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_right haR (by positivity : (0 : ℝ) ≤ ε ^ 2 / 4)
    linarith
  -- `E₁ = a − R + R ε²/4` lies in `[0, R ε⁴ / 8]`.
  have hE1lo : 0 ≤ a - R + R * ε ^ 2 / 4 := by linarith
  have hid : 4 * (R + a) * (a - R + R * ε ^ 2 / 4) = ε ^ 2 * (R - a) * (R + 2 * a) := by
    linear_combination 4 * hsq
  have h3 : (R + a) * (4 * (a - R + R * ε ^ 2 / 4)) ≤ (R + a) * (2 * ε ^ 2 * (R - a)) := by
    linarith [hid, mul_nonneg (mul_nonneg ht (sub_nonneg.2 haR)) hR.le]
  have h4 : 4 * (a - R + R * ε ^ 2 / 4) ≤ 2 * ε ^ 2 * (R - a) :=
    le_of_mul_le_mul_left h3 (by linarith)
  have hE1hi : a - R + R * ε ^ 2 / 4 ≤ R * ε ^ 4 / 8 := by
    have := mul_le_mul_of_nonneg_left hRa2 ht
    linarith
  -- `E₂ = (a³ − R³) k² ε² / 4` lies in `[−3 R³ k² ε⁴ / 16, 0]`.
  have ha3 : a ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ ha.le haR 3
  have hR3 : R ^ 3 - a ^ 3 ≤ 3 * R ^ 3 * ε ^ 2 / 4 := by
    have hq0 : 0 ≤ R ^ 2 + R * a + a ^ 2 := by positivity
    have hq : R ^ 2 + R * a + a ^ 2 ≤ 3 * R ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left haR hR.le, mul_le_mul haR haR ha.le hR.le]
    have := mul_le_mul hRa2 hq hq0 (by positivity : (0 : ℝ) ≤ R * ε ^ 2 / 4)
    linarith
  have hk2 : (0 : ℝ) ≤ k ^ 2 * ε ^ 2 / 4 := by positivity
  have hE2hi : (a ^ 3 - R ^ 3) * k ^ 2 * ε ^ 2 / 4 ≤ 0 := by
    have := mul_le_mul_of_nonneg_right ha3 hk2
    linarith
  have hE2lo : -(3 * R ^ 3 * k ^ 2 * ε ^ 4 / 16) ≤ (a ^ 3 - R ^ 3) * k ^ 2 * ε ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_right hR3 hk2
    linarith
  -- The quartic term `a (a ε k)⁴ ≤ R⁵ k⁴ ε⁴`.
  have h5 : a * ((a * ε * k) ^ 2) ^ 2 ≤ R ^ 5 * k ^ 4 * ε ^ 4 := by
    have hp := pow_le_pow_left₀ ha.le haR 5
    have := mul_le_mul_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ k ^ 4 * ε ^ 4)
    linarith
  have hW1 : (a - R + R * ε ^ 2 / 4) + (a ^ 3 - R ^ 3) * k ^ 2 * ε ^ 2 / 4 ≤ R * ε ^ 4 / 8 := by
    linarith
  have hW2 : -((3 * R ^ 3 * k ^ 2 / 16 + R ^ 5 * k ^ 4) * ε ^ 4) ≤
      (a - R + R * ε ^ 2 / 4) + (a ^ 3 - R ^ 3) * k ^ 2 * ε ^ 2 / 4 -
        a * ((a * ε * k) ^ 2) ^ 2 := by
    linarith
  have hP : 0 ≤ 2 * Real.pi * L := by positivity
  have hU := mul_le_mul_of_nonneg_left hW1 hP
  have hD := mul_le_mul_of_nonneg_left hW2 hP
  have hn1 : 0 ≤ 2 * Real.pi * L * (R * ε ^ 4) := by positivity
  have hn2 : 0 ≤ 2 * Real.pi * L * (R ^ 3 * k ^ 2 * ε ^ 4) := by positivity
  have hn3 : 0 ≤ 2 * Real.pi * L * (R ^ 5 * k ^ 4 * ε ^ 4) := by positivity
  rw [abs_le]
  constructor
  · linarith
  · linarith

private lemma neg_of_quadratic (F : ℝ → ℝ) (κ C : ℝ) (hC : 0 < C) (hκ : κ < 0)
    (hF : ∀ ε : ℝ, |ε| ≤ 1 → |F ε - κ * ε ^ 2| ≤ C * ε ^ 4) :
    ∃ ε₀ > 0, ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ → F ε < 0 := by
  refine ⟨min 1 (-κ / C), lt_min one_pos (div_pos (neg_pos.mpr hκ) hC), ?_⟩
  intro ε hne hlt
  have h1 : |ε| < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : |ε| < -κ / C := lt_of_lt_of_le hlt (min_le_right _ _)
  have hpos : 0 < ε ^ 2 := by positivity
  have hsq : ε ^ 2 ≤ |ε| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ε]
  have h3 : C * ε ^ 2 < -κ := by
    have h4 : ε ^ 2 < -κ / C := lt_of_le_of_lt hsq h2
    have h5 := mul_lt_mul_of_pos_left h4 hC
    have h6 : C * (-κ / C) = -κ := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hC.ne']
    linarith
  have hF' := abs_le.mp (hF ε h1.le)
  linarith [hF'.2, mul_pos hpos (by linarith : 0 < -κ - C * ε ^ 2)]

private lemma pos_of_quadratic (F : ℝ → ℝ) (κ C : ℝ) (hC : 0 < C) (hκ : 0 < κ)
    (hF : ∀ ε : ℝ, |ε| ≤ 1 → |F ε - κ * ε ^ 2| ≤ C * ε ^ 4) :
    ∃ ε₀ > 0, ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ → 0 < F ε := by
  refine ⟨min 1 (κ / C), lt_min one_pos (div_pos hκ hC), ?_⟩
  intro ε hne hlt
  have h1 : |ε| < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : |ε| < κ / C := lt_of_lt_of_le hlt (min_le_right _ _)
  have hpos : 0 < ε ^ 2 := by positivity
  have hsq : ε ^ 2 ≤ |ε| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ε]
  have h3 : C * ε ^ 2 < κ := by
    have h4 : ε ^ 2 < κ / C := lt_of_le_of_lt hsq h2
    have h5 := mul_lt_mul_of_pos_left h4 hC
    have h6 : C * (κ / C) = κ := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hC.ne']
    linarith
  have hF' := abs_le.mp (hF ε h1.le)
  linarith [hF'.1, mul_pos hpos (by linarith : 0 < κ - C * ε ^ 2)]

/-! ### Main results -/

/-- The amplitude normalization preserves the enclosed volume exactly:
`π ∫₀^λ r_ε² dz = π R² λ` for every `ε`. -/
theorem enclosedVolume_eq (R k ε : ℝ) (hWavenumber : 0 < k) :
    enclosedVolume R k ε = Real.pi * R ^ 2 * wavePeriod k := by
  have hI : (∫ z in (0 : ℝ)..wavePeriod k, perturbedRadius R k ε z ^ 2) =
      wavePeriod k * (perturbationAmplitude R ε ^ 2 * (1 + ε ^ 2 / 2)) :=
    integral_squareProfile (perturbationAmplitude R ε) ε k hWavenumber
  rw [enclosedVolume, hI, amp_sq]
  ring

/-- The unperturbed cylinder: `A(0) = 2π R λ`. -/
theorem lateralArea_unperturbed (R k : ℝ) (hRadius : 0 < R) (hWavenumber : 0 < k) :
    lateralArea R k 0 = 2 * Real.pi * R * wavePeriod k := by
  obtain ⟨hlo, hhi⟩ := lateralArea_bounds R k 0 hRadius hWavenumber (by simp)
  rw [amp_zero] at hlo hhi
  apply le_antisymm
  · linarith
  · linarith

/-- Second-order area change with an explicit quartic remainder: for `|ε| ≤ 1`,
`|A(ε) − A(0) − (π R λ / 2) ((k R)² − 1) ε²| ≤ 2π λ (R + R³k² + R⁵k⁴) ε⁴`. -/
theorem lateralArea_second_order (R k : ℝ) (hRadius : 0 < R) (hWavenumber : 0 < k) (ε : ℝ)
    (hSmall : |ε| ≤ 1) :
    |lateralArea R k ε - lateralArea R k 0 -
        Real.pi * R * wavePeriod k / 2 * ((k * R) ^ 2 - 1) * ε ^ 2| ≤
      2 * Real.pi * wavePeriod k * (R + R ^ 3 * k ^ 2 + R ^ 5 * k ^ 4) * ε ^ 4 := by
  obtain ⟨hlo, hhi⟩ := lateralArea_bounds R k ε hRadius hWavenumber hSmall
  rw [lateralArea_unperturbed R k hRadius hWavenumber]
  exact second_order_algebra R k ε (perturbationAmplitude R ε) (wavePeriod k) (lateralArea R k ε)
    hRadius (amp_pos hRadius ε) (wavePeriod_pos hWavenumber) (amp_sq R ε) hlo hhi

/-- Rayleigh–Plateau instability: for long waves `k R < 1`, small volume-preserving perturbations
decrease the lateral area. -/
theorem lateralArea_decreases_of_long_wave (R k : ℝ) (hRadius : 0 < R) (hWavenumber : 0 < k)
    (hLongWave : k * R < 1) :
    ∃ ε₀ > 0, ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ → lateralArea R k ε < lateralArea R k 0 := by
  have hL := wavePeriod_pos hWavenumber
  have hC : 0 < 2 * Real.pi * wavePeriod k * (R + R ^ 3 * k ^ 2 + R ^ 5 * k ^ 4) := by
    positivity
  have hκ : Real.pi * R * wavePeriod k / 2 * ((k * R) ^ 2 - 1) < 0 := by
    have hkR0 : 0 < k * R := mul_pos hWavenumber hRadius
    have hkR : (k * R) ^ 2 < 1 := by nlinarith
    have hpos : 0 < Real.pi * R * wavePeriod k / 2 := by positivity
    exact mul_neg_of_pos_of_neg hpos (by linarith)
  obtain ⟨ε₀, hε₀, h⟩ := neg_of_quadratic (fun ε => lateralArea R k ε - lateralArea R k 0) _ _
    hC hκ (fun ε hε => lateralArea_second_order R k hRadius hWavenumber ε hε)
  exact ⟨ε₀, hε₀, fun ε hne hlt => sub_neg.mp (h ε hne hlt)⟩

/-- Rayleigh–Plateau stability: for short waves `k R > 1`, small volume-preserving perturbations
increase the lateral area. -/
theorem lateralArea_increases_of_short_wave (R k : ℝ) (hRadius : 0 < R) (hWavenumber : 0 < k)
    (hShortWave : 1 < k * R) :
    ∃ ε₀ > 0, ∀ ε : ℝ, ε ≠ 0 → |ε| < ε₀ → lateralArea R k 0 < lateralArea R k ε := by
  have hL := wavePeriod_pos hWavenumber
  have hC : 0 < 2 * Real.pi * wavePeriod k * (R + R ^ 3 * k ^ 2 + R ^ 5 * k ^ 4) := by
    positivity
  have hκ : 0 < Real.pi * R * wavePeriod k / 2 * ((k * R) ^ 2 - 1) := by
    have hkR : 1 < (k * R) ^ 2 := by nlinarith
    have hpos : 0 < Real.pi * R * wavePeriod k / 2 := by positivity
    exact mul_pos hpos (by linarith)
  obtain ⟨ε₀, hε₀, h⟩ := pos_of_quadratic (fun ε => lateralArea R k ε - lateralArea R k 0) _ _
    hC hκ (fun ε hε => lateralArea_second_order R k hRadius hWavenumber ε hε)
  exact ⟨ε₀, hε₀, fun ε hne hlt => sub_pos.mp (h ε hne hlt)⟩

end Coelestis.Microstructure
