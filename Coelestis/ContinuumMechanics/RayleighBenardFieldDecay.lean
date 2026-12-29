import Mathlib
import Coelestis.ContinuumMechanics.RayleighBenardModeDecay

/-!
# FL-20 · Uniform modal decay and `L²` decay of the whole field below onset

`ContinuumMechanics.RayleighBenardModeDecay` shows that each vertical sine mode of the linear
free–free Rayleigh–Bénard initial-value problem decays below `Ra = 27π⁴/4`, with constants that
depend on the mode. This module makes the rate and the constant uniform in the mode number and
sums over modes with Parseval's identity for the sine series.

Setting (as in `rayleigh_benard_mode_energy_decay`). Horizontal wavenumber `k > 0`,
`L = d²/dz² − k²` (`rayleighBenardVertical k`), momentum `∂ₜ(Lw) = Pr L²w − Pr Ra k² θ`, heat
`∂ₜθ = Lθ + w` for `t > 0`, `0 ≤ z ≤ 1`, stress-free isothermal plates `w = Lw = θ = 0`.
Explicit regularity: `w(t)`, `Lw(t)`, `θ(t)` are `C²` in `z`; `Lw`, `θ` jointly continuous; the
time derivatives `∂ₜ(Lw)`, `∂ₜθ` exist for `t > 0` and are jointly continuous there.

Results.
* `rayleigh_sine_parseval`: for continuous `u` with `u(0) = 0`,
  `∑ₙ 2 (∫₀¹ u sin nπz)² = ∫₀¹ u²` (odd extension and Parseval on `[−1, 1]`).
* `rayleigh_benard_uniform_mode_decay`: for `Pr > 0`, `Ra < 27π⁴/4` there are `K, c > 0` such that
  for every `n ≥ 1` and `t ≥ 0`, `Wₙ(t)² + Θₙ(t)² ≤ K (Wₙ(0)² + Θₙ(0)²) e^{−ct}`.
* `rayleigh_benard_field_l2_decay`: hence `∫₀¹ (w² + θ²)(t) ≤ K e^{−ct} ∫₀¹ (w² + θ²)(0)`.

Proof sketch. The mode system is `Ẇ = −Pr a W + β Θ`, `Θ̇ = W − a Θ` with `a = k² + n²π²`,
`β = Pr Ra k²/a`. With `a₁ = k² + π²` and the FL-40 margin `Ra k² < a₁³`, the weight
`γ = Pr Ra k²/a₁` (if `Ra > 0`) or `γ = Pr a₁² − β` (if `Ra ≤ 0`) lies in a fixed interval and makes
`W² + γΘ²` decrease at a rate independent of `n`, since `a ≥ a₁` only strengthens the damping.

Not covered: the sum over horizontal wavenumbers, existence of solutions, rigid plates,
nonlinear stability.

Catalogue: FL-20 (initial-value problem, uniform rate and field decay). Written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-! Parseval for the sine series. -/

/-- **Parseval for the sine series on `[0, 1]`.** For continuous `u` with `u(0) = 0`,
`∑ₙ 2 (∫₀¹ u(z) sin(nπz) dz)² = ∫₀¹ u²`. -/
theorem rayleigh_sine_parseval (u : ℝ → ℝ) (hu : Continuous u) (h₀ : u 0 = 0) :
    HasSum (fun n : ℕ => 2 * rayleighSineCoefficient n u ^ 2) (∫ z in (0 : ℝ)..1, u z ^ 2) := by
  let f := fun x : ℝ => if 0 ≤ x then (u x : ℂ) else -(u (-x) : ℂ)
  have hf : Continuous f := by
    apply (Complex.continuous_ofReal.comp hu).if _ ((Complex.continuous_ofReal.comp
      (hu.comp continuous_neg)).neg)
    intro x hx
    change x ∈ frontier (Ici (0 : ℝ)) at hx
    rw [frontier_Ici, mem_singleton_iff] at hx
    simp [hx, h₀]
  have hneg (x : ℝ) : f (-x) = -(f x) := by
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [f, h.not_ge, neg_nonneg.mpr h.le]
    · simp [f, h₀]
    · simp [f, h.le, neg_neg, show ¬ 0 ≤ -x by linarith]
  have hab : (-1 : ℝ) < -1 + 2 := by norm_num
  haveI : IsFiniteMeasure (volume.restrict (Ioc (-1 : ℝ) (-1 + 2))) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := -1 + 2)).exists_bound_of_continuousOn
    hf.continuousOn
  have hL2 : MemLp f 2 (volume.restrict (Ioc (-1 : ℝ) (-1 + 2))) :=
    MemLp.of_bound hf.aestronglyMeasurable C
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hC x ⟨hx.1.le, hx.2⟩)
  have hP := AddCircle.hasSum_sq_fourierCoeffOn hab hL2
  letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  -- the integer sine coefficients
  let S : ℤ → ℝ := fun n => ∫ x in (0 : ℝ)..1, u x * Real.sin ((n : ℝ) * Real.pi * x)
  have hcoef (n : ℤ) : ‖AddCircle.fourierCoeffOn hab f n‖ ^ 2 = S n ^ 2 := by
    let K := fun x : ℝ => AddCircle.fourier (-n) (x : AddCircle (2 : ℝ))
    let H := fun x : ℝ => K x * f x
    have hK : Continuous K := (AddCircle.fourier (-n)).continuous.comp
      (AddCircle.continuous_mk' _)
    have hH : Continuous H := hK.mul hf
    have hFourier : AddCircle.fourierCoeffOn hab f n =
        (1 / (2 : ℝ)) • (∫ x in (-1 : ℝ)..1, H x) := by
      rw [AddCircle.fourierCoeffOn_eq_integral]
      norm_num [H, K, smul_eq_mul]
    have hPair (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) :
        H (-x) + H x =
          (-2 * Complex.I) * ((u x * Real.sin ((n : ℝ) * Real.pi * x) : ℝ) : ℂ) := by
      have hx' : 0 ≤ x := by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        exact hx.1
      have hExp (x : ℝ) : K x = Complex.exp ((-(n : ℝ) * Real.pi * x : ℝ) * Complex.I) := by
        dsimp only [K]
        rw [AddCircle.fourier_coe_apply]
        push_cast
        congr 1
        ring
      change K (-x) * f (-x) + K x * f x = _
      rw [hneg, hExp, hExp]
      have he : -(n : ℝ) * Real.pi * -x = (n : ℝ) * Real.pi * x := by ring
      rw [he, show -(n : ℝ) * Real.pi * x = -((n : ℝ) * Real.pi * x) by ring]
      simp only [Complex.exp_ofReal_mul_I, Real.sin_neg, Real.cos_neg, f, if_pos hx']
      simp only [Complex.ofReal_mul, Complex.ofReal_neg]
      ring
    have hInt : (∫ x in (-1 : ℝ)..1, H x) = (-2 * Complex.I) * (S n : ℂ) := by
      calc
        _ = (∫ x in (-1 : ℝ)..0, H x) + ∫ x in (0 : ℝ)..1, H x :=
          (integral_add_adjacent_intervals (hH.intervalIntegrable _ _)
            (hH.intervalIntegrable _ _)).symm
        _ = ∫ x in (0 : ℝ)..1, H (-x) + H x := by
          have hnegInt : IntervalIntegrable (fun x : ℝ => H (-x)) volume 0 1 :=
            (hH.comp continuous_neg).intervalIntegrable _ _
          rw [intervalIntegral.integral_add hnegInt (hH.intervalIntegrable _ _),
            intervalIntegral.integral_comp_neg]
          norm_num
        _ = _ := by
          rw [integral_congr hPair, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_ofReal]
    rw [hFourier, hInt]
    simp only [Complex.real_smul, norm_mul, Complex.norm_real, Complex.norm_I, norm_neg]
    norm_num
    rw [mul_pow, mul_pow, sq_abs]
    ring
  simp only [hcoef] at hP
  have hN := hP.nat_add_neg
  have hS0 : S 0 = 0 := by simp [S]
  have hSneg (n : ℕ) : S (-(n : ℤ)) ^ 2 = S n ^ 2 := by
    have : S (-(n : ℤ)) = -S n := by
      simp only [S, Int.cast_neg, neg_mul, Real.sin_neg, mul_neg]
      rw [intervalIntegral.integral_neg]
    rw [this, neg_sq]
  have hSnat (n : ℕ) : S n = rayleighSineCoefficient n u := by
    simp [S, rayleighSineCoefficient]
  -- the total
  have hTotal : ((-1 + 2 - -1 : ℝ))⁻¹ • (∫ x in (-1 : ℝ)..(-1 + 2), ‖f x‖ ^ 2) =
      ∫ z in (0 : ℝ)..1, u z ^ 2 := by
    have hn2 : Continuous fun x => ‖f x‖ ^ 2 := (hf.norm).pow 2
    have hpos : ∀ x ∈ uIcc (0 : ℝ) 1, ‖f x‖ ^ 2 = u x ^ 2 := by
      intro x hx
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      simp [f, hx.1, sq_abs]
    have hsplit : (∫ x in (-1 : ℝ)..1, ‖f x‖ ^ 2) = 2 * ∫ z in (0 : ℝ)..1, u z ^ 2 := by
      rw [← integral_add_adjacent_intervals (hn2.intervalIntegrable (-1) 0)
        (hn2.intervalIntegrable 0 1)]
      have hl : (∫ x in (-1 : ℝ)..0, ‖f x‖ ^ 2) = ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 := by
        have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
          (fun x => ‖f x‖ ^ 2)
        simp only [hneg, norm_neg, neg_zero] at hc
        exact hc.symm
      rw [hl, integral_congr hpos]
      ring
    norm_num
    rw [hsplit]
    ring
  rw [hTotal, hS0] at hN
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hN
  convert hN using 1
  funext n
  rw [hSneg n, hSnat n]
  ring

/-! Proof-only lemmas. The sine-coefficient and Lyapunov lemmas come from
`RayleighBenardModeDecay`. -/

/-- Uniform Lyapunov weight: one interval of weights and one rate serve every `a ≥ a₁`. -/
private theorem uniform_lyapunov_weight (k Pr Ra : ℝ) (hk : 0 < k) (hPr : 0 < Pr)
    (hmargin : Ra * k ^ 2 < (k ^ 2 + Real.pi ^ 2) ^ 3) :
    ∃ γlo > 0, ∃ γhi > 0, ∃ μ > 0, ∀ a ≥ k ^ 2 + Real.pi ^ 2, ∃ γ, γlo ≤ γ ∧ γ ≤ γhi ∧
      ∀ W Θ : ℝ, -(Pr * a) * W ^ 2 + (Pr * Ra * k ^ 2 / a + γ) * W * Θ - γ * a * Θ ^ 2 ≤
        -μ * (W ^ 2 + γ * Θ ^ 2) := by
  set a₁ := k ^ 2 + Real.pi ^ 2 with ha₁
  have ha₁0 : 0 < a₁ := by positivity
  by_cases hRa : 0 < Ra
  · set g := Pr * Ra * k ^ 2 / a₁ with hg
    have hg0 : 0 < g := by positivity
    have hgc : g < Pr * a₁ ^ 2 := by
      rw [hg, div_lt_iff₀ ha₁0]
      have := mul_lt_mul_of_pos_left hmargin hPr
      nlinarith
    obtain ⟨μ₀, hμ₀, hq⟩ := quadratic_negDef (Pr * a₁) (2 * g) (g * a₁) g (by positivity)
      (by positivity) hg0 (by nlinarith)
    refine ⟨g, hg0, g, hg0, μ₀, hμ₀, fun a ha => ⟨g, le_rfl, le_rfl, fun W Θ => ?_⟩⟩
    have ha0 : 0 < a := lt_of_lt_of_le ha₁0 ha
    have hβ0 : 0 ≤ Pr * Ra * k ^ 2 / a := by positivity
    have hβg : Pr * Ra * k ^ 2 / a ≤ g := by
      rw [hg]; exact div_le_div_of_nonneg_left (by positivity) ha₁0 ha
    have hcross : (Pr * Ra * k ^ 2 / a + g) * W * Θ ≤ 2 * g * (|W| * |Θ|) := by
      calc (Pr * Ra * k ^ 2 / a + g) * W * Θ ≤ |(Pr * Ra * k ^ 2 / a + g) * W * Θ| := le_abs_self _
        _ = (Pr * Ra * k ^ 2 / a + g) * (|W| * |Θ|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith)]; ring
        _ ≤ 2 * g * (|W| * |Θ|) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h1 : -(Pr * a) * W ^ 2 ≤ -(Pr * a₁) * W ^ 2 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hPr.le) (sq_nonneg W)
      linarith
    have h3 : -(g * a) * Θ ^ 2 ≤ -(g * a₁) * Θ ^ 2 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hg0.le) (sq_nonneg Θ)
      linarith
    have hQ := hq |W| |Θ|
    rw [sq_abs, sq_abs] at hQ
    nlinarith
  · push_neg at hRa
    set η := Pr * a₁ ^ 2 with hη
    have hη0 : 0 < η := by positivity
    set B := Pr * (-Ra) * k ^ 2 / a₁ with hB
    have hnegRa : 0 ≤ -Ra := by linarith
    have hnum : 0 ≤ Pr * (-Ra) * k ^ 2 := mul_nonneg (mul_nonneg hPr.le hnegRa) (sq_nonneg k)
    have hB0 : 0 ≤ B := by rw [hB]; exact div_nonneg hnum ha₁0.le
    obtain ⟨μ₀, hμ₀, hq⟩ := quadratic_negDef (Pr * a₁) η (η * a₁) η (by positivity)
      (by positivity) hη0 (by rw [hη]; nlinarith [mul_pos hPr (pow_pos ha₁0 2)])
    have hηB : 0 < η + B := by linarith
    refine ⟨η, hη0, η + B, hηB, μ₀ * η / (η + B), by positivity, fun a ha => ?_⟩
    have ha0 : 0 < a := lt_of_lt_of_le ha₁0 ha
    set β := Pr * Ra * k ^ 2 / a with hβ
    have hβ0 : β ≤ 0 := by
      rw [hβ]; apply div_nonpos_of_nonpos_of_nonneg _ ha0.le
      have : Pr * Ra ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hPr.le hRa
      nlinarith [sq_nonneg k]
    have hβB : -β ≤ B := by
      rw [hβ, hB, ← neg_div]
      have : -(Pr * Ra * k ^ 2) = Pr * (-Ra) * k ^ 2 := by ring
      rw [this]
      exact div_le_div_of_nonneg_left hnum ha₁0 ha
    refine ⟨η - β, by linarith, by linarith, fun W Θ => ?_⟩
    have hcross : (β + (η - β)) * W * Θ ≤ η * (|W| * |Θ|) := by
      have : (β + (η - β)) * W * Θ = η * (W * Θ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_mul W Θ).le) hη0.le
    have h1 : -(Pr * a) * W ^ 2 ≤ -(Pr * a₁) * W ^ 2 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hPr.le) (sq_nonneg W)
      linarith
    have h3 : -((η - β) * a) * Θ ^ 2 ≤ -(η * a₁) * Θ ^ 2 := by
      have : η * a₁ ≤ (η - β) * a := by nlinarith
      nlinarith [sq_nonneg Θ]
    have hQ := hq |W| |Θ|
    rw [sq_abs, sq_abs] at hQ
    have hfrac : μ₀ * η / (η + B) * (W ^ 2 + (η - β) * Θ ^ 2) ≤ μ₀ * (W ^ 2 + η * Θ ^ 2) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hηB]
      have hγ : η - β ≤ η + B := by linarith
      nlinarith [sq_nonneg W, sq_nonneg Θ, mul_nonneg hμ₀.le (sq_nonneg W),
        mul_nonneg (mul_nonneg hμ₀.le hη0.le) (mul_nonneg (by linarith : 0 ≤ η + B - (η - β))
          (sq_nonneg Θ)), mul_nonneg hμ₀.le hB0, mul_nonneg (mul_nonneg hμ₀.le hB0) (sq_nonneg W)]
    nlinarith

/-- **FL-20 · decay rate uniform in the mode number.** Under the hypotheses of
`rayleigh_benard_mode_energy_decay` (linear free–free problem at wavenumber `k > 0`, `Pr > 0`,
`Ra < 27π⁴/4`), there are `K, c > 0` such that every sine mode `n ≥ 1` obeys
`Wₙ(t)² + Θₙ(t)² ≤ K (Wₙ(0)² + Θₙ(0)²) e^{−ct}` for `t ≥ 0`. -/
theorem rayleigh_benard_uniform_mode_decay (k Pr Ra : ℝ) (hk : 0 < k) (hPr : 0 < Pr)
    (hRa : Ra < 27 * Real.pi ^ 4 / 4)
    (w θ wDot θDot : ℝ → ℝ → ℝ)
    (hw : ∀ t, ContDiff ℝ 2 (w t))
    (hLw : ∀ t, ContDiff ℝ 2 (rayleighBenardVertical k (w t)))
    (hθ : ∀ t, ContDiff ℝ 2 (θ t))
    (hw₀ : ∀ t, w t 0 = 0) (hw₁ : ∀ t, w t 1 = 0)
    (hLw₀ : ∀ t, rayleighBenardVertical k (w t) 0 = 0)
    (hLw₁ : ∀ t, rayleighBenardVertical k (w t) 1 = 0)
    (hθ₀ : ∀ t, θ t 0 = 0) (hθ₁ : ∀ t, θ t 1 = 0)
    (hLwJoint : Continuous (fun p : ℝ × ℝ => rayleighBenardVertical k (w p.1) p.2))
    (hθJoint : Continuous (fun p : ℝ × ℝ => θ p.1 p.2))
    (hwDotCont : ContinuousOn (fun p : ℝ × ℝ => wDot p.1 p.2) (Ioi 0 ×ˢ univ))
    (hθDotCont : ContinuousOn (fun p : ℝ × ℝ => θDot p.1 p.2) (Ioi 0 ×ˢ univ))
    (hwDot : ∀ t > 0, ∀ z, HasDerivAt (fun s => rayleighBenardVertical k (w s) z) (wDot t z) t)
    (hθDot : ∀ t > 0, ∀ z, HasDerivAt (fun s => θ s z) (θDot t z) t)
    (hMomentum : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, wDot t z =
      Pr * rayleighBenardVertical k (rayleighBenardVertical k (w t)) z - Pr * Ra * k ^ 2 * θ t z)
    (hHeat : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, θDot t z = rayleighBenardVertical k (θ t) z + w t z) :
    ∃ K > 0, ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ∀ t ≥ 0,
      rayleighSineCoefficient n (w t) ^ 2 + rayleighSineCoefficient n (θ t) ^ 2 ≤
        K * (rayleighSineCoefficient n (w 0) ^ 2 + rayleighSineCoefficient n (θ 0) ^ 2) *
          Real.exp (-c * t) := by
  have hmargin : Ra * k ^ 2 < (k ^ 2 + Real.pi ^ 2) ^ 3 := by
    have hlow := rayleigh_benard_free_free_neutral_lower_bound hk (le_refl 1)
    simp only [Nat.cast_one, one_mul] at hlow
    have hk2 : 0 < k ^ 2 := by positivity
    have : Ra < (k ^ 2 + Real.pi ^ 2) ^ 3 / k ^ 2 := lt_of_lt_of_le hRa hlow
    rwa [lt_div_iff₀ hk2] at this
  obtain ⟨γlo, hγlo, γhi, hγhi, μ, hμ, hLyap⟩ := uniform_lyapunov_weight k Pr Ra hk hPr hmargin
  set K := max 1 γhi / min 1 γlo with hK
  have hmin : 0 < min 1 γlo := lt_min one_pos hγlo
  refine ⟨K, by positivity, 2 * μ, by positivity, fun n hn t ht => ?_⟩
  set a : ℝ := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have ha₁ : a ≥ k ^ 2 + Real.pi ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : Real.pi ^ 2 ≤ ((n : ℝ) * Real.pi) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      rw [mul_pow]
      calc Real.pi ^ 2 = 1 * Real.pi ^ 2 := (one_mul _).symm
        _ ≤ (n : ℝ) ^ 2 * Real.pi ^ 2 := mul_le_mul_of_nonneg_right hn1 (sq_nonneg _)
    linarith
  obtain ⟨γ, hγl, hγh, hQ⟩ := hLyap a ha₁
  have hγ0 : 0 < γ := lt_of_lt_of_le hγlo hγl
  set X : ℝ → ℝ := fun t => rayleighSineCoefficient n (rayleighBenardVertical k (w t)) with hX
  set Θ : ℝ → ℝ := fun t => rayleighSineCoefficient n (θ t) with hΘ
  have hW : ∀ t, rayleighSineCoefficient n (w t) = -(X t / a) := by
    intro t
    have h := sine_project_vertical n k (w t) (hw t) (hw₀ t) (hw₁ t)
    simp only [hX]
    rw [h]
    field_simp
    rw [ha]
    ring
  have hXD : ∀ t > 0, HasDerivAt X (-(Pr * a) * X t - Pr * Ra * k ^ 2 * Θ t) t := by
    intro t ht
    have hd := hasDerivAt_sineCoefficient n (fun s z => rayleighBenardVertical k (w s) z) wDot
      t ht (fun s => continuous_vertical k (w s) (hw s)) hwDotCont hwDot
    convert hd using 1
    rw [sineCoefficient_congr n (wDot t)
      (fun z => Pr * rayleighBenardVertical k (rayleighBenardVertical k (w t)) z +
        (-(Pr * Ra * k ^ 2)) * θ t z) (fun z hz => by rw [hMomentum t ht z hz]; ring),
      sineCoefficient_linear n _ _ _ _ (continuous_vertical k _ (hLw t)) (hθ t).continuous,
      sine_project_vertical n k _ (hLw t) (hLw₀ t) (hLw₁ t)]
    simp only [hX, hΘ, ha]
    ring
  have hΘD : ∀ t > 0, HasDerivAt Θ (-a * Θ t - X t / a) t := by
    intro t ht
    have hd := hasDerivAt_sineCoefficient n θ θDot t ht (fun s => (hθ s).continuous)
      hθDotCont hθDot
    convert hd using 1
    rw [sineCoefficient_congr n (θDot t)
      (fun z => 1 * rayleighBenardVertical k (θ t) z + 1 * w t z)
      (fun z hz => by rw [hHeat t ht z hz]; ring),
      sineCoefficient_linear n _ _ _ _ (continuous_vertical k _ (hθ t)) (hw t).continuous,
      sine_project_vertical n k _ (hθ t) (hθ₀ t) (hθ₁ t), hW t]
    simp only [hΘ, ha]
    ring
  -- Lyapunov function in `W = −X/a`
  set V : ℝ → ℝ := fun t => (X t / a) ^ 2 + γ * Θ t ^ 2 with hV
  have hXc : Continuous X := continuous_sineCoefficient n _ hLwJoint
  have hΘc : Continuous Θ := continuous_sineCoefficient n θ hθJoint
  have hVc : Continuous V := by
    simp only [hV]; exact ((hXc.div_const a).pow 2).add (continuous_const.mul (hΘc.pow 2))
  set V' : ℝ → ℝ := fun t => 2 * (X t / a) * ((-(Pr * a) * X t - Pr * Ra * k ^ 2 * Θ t) / a) +
    γ * (2 * Θ t * (-a * Θ t - X t / a)) with hV'
  have hVD : ∀ t > 0, HasDerivAt V (V' t) t := by
    intro t ht
    have h1 := ((hXD t ht).div_const a).pow 2
    have h2 := ((hΘD t ht).pow 2).const_mul γ
    convert h1.add h2 using 1
    simp only [hV']
    push_cast
    ring
  have hVle : ∀ t > 0, V' t ≤ -(2 * μ) * V t := by
    intro t _
    have hq := hQ (-(X t / a)) (Θ t)
    have hid : V' t = 2 * (-(Pr * a) * (-(X t / a)) ^ 2 +
        (Pr * Ra * k ^ 2 / a + γ) * (-(X t / a)) * Θ t - γ * a * Θ t ^ 2) := by
      simp only [hV']
      field_simp
      ring
    rw [hid]
    simp only [hV]
    have : (-(X t / a)) ^ 2 = (X t / a) ^ 2 := neg_sq _
    rw [this] at hq
    nlinarith [hq]
  have hdecay := decay_of_deriv_le V V' (2 * μ) hVc hVD hVle t ht
  have hsq : ∀ s, rayleighSineCoefficient n (w s) ^ 2 = (X s / a) ^ 2 := by
    intro s; rw [hW s]; ring
  rw [hsq t, hsq 0]
  simp only [hV] at hdecay
  set A := (X t / a) ^ 2
  set A0 := (X 0 / a) ^ 2
  have hA : 0 ≤ A := sq_nonneg _
  have hA0 : 0 ≤ A0 := sq_nonneg _
  have hT : 0 ≤ Θ t ^ 2 := sq_nonneg _
  have hT0 : 0 ≤ Θ 0 ^ 2 := sq_nonneg _
  have he : 0 < Real.exp (-(2 * μ) * t) := Real.exp_pos _
  have hlo : min 1 γlo * (A + Θ t ^ 2) ≤ A + γ * Θ t ^ 2 := by
    have h1 : min 1 γlo ≤ 1 := min_le_left _ _
    have h2 : min 1 γlo ≤ γ := (min_le_right _ _).trans hγl
    nlinarith
  have hhi : A0 + γ * Θ 0 ^ 2 ≤ max 1 γhi * (A0 + Θ 0 ^ 2) := by
    have h1 : 1 ≤ max 1 γhi := le_max_left _ _
    have h2 : γ ≤ max 1 γhi := hγh.trans (le_max_right _ _)
    nlinarith
  have hchain : min 1 γlo * (A + Θ t ^ 2) ≤
      max 1 γhi * (A0 + Θ 0 ^ 2) * Real.exp (-(2 * μ) * t) :=
    hlo.trans (hdecay.trans (mul_le_mul_of_nonneg_right hhi he.le))
  rw [hK, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hmin]
  linarith

/-- **FL-20 · `L²` decay of the whole field below onset.** Under the same hypotheses, there are
`K, c > 0` with `∫₀¹ (w(t)² + θ(t)²) ≤ K e^{−ct} ∫₀¹ (w(0)² + θ(0)²)` for every `t ≥ 0`. -/
theorem rayleigh_benard_field_l2_decay (k Pr Ra : ℝ) (hk : 0 < k) (hPr : 0 < Pr)
    (hRa : Ra < 27 * Real.pi ^ 4 / 4)
    (w θ wDot θDot : ℝ → ℝ → ℝ)
    (hw : ∀ t, ContDiff ℝ 2 (w t))
    (hLw : ∀ t, ContDiff ℝ 2 (rayleighBenardVertical k (w t)))
    (hθ : ∀ t, ContDiff ℝ 2 (θ t))
    (hw₀ : ∀ t, w t 0 = 0) (hw₁ : ∀ t, w t 1 = 0)
    (hLw₀ : ∀ t, rayleighBenardVertical k (w t) 0 = 0)
    (hLw₁ : ∀ t, rayleighBenardVertical k (w t) 1 = 0)
    (hθ₀ : ∀ t, θ t 0 = 0) (hθ₁ : ∀ t, θ t 1 = 0)
    (hLwJoint : Continuous (fun p : ℝ × ℝ => rayleighBenardVertical k (w p.1) p.2))
    (hθJoint : Continuous (fun p : ℝ × ℝ => θ p.1 p.2))
    (hwDotCont : ContinuousOn (fun p : ℝ × ℝ => wDot p.1 p.2) (Ioi 0 ×ˢ univ))
    (hθDotCont : ContinuousOn (fun p : ℝ × ℝ => θDot p.1 p.2) (Ioi 0 ×ˢ univ))
    (hwDot : ∀ t > 0, ∀ z, HasDerivAt (fun s => rayleighBenardVertical k (w s) z) (wDot t z) t)
    (hθDot : ∀ t > 0, ∀ z, HasDerivAt (fun s => θ s z) (θDot t z) t)
    (hMomentum : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, wDot t z =
      Pr * rayleighBenardVertical k (rayleighBenardVertical k (w t)) z - Pr * Ra * k ^ 2 * θ t z)
    (hHeat : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, θDot t z = rayleighBenardVertical k (θ t) z + w t z) :
    ∃ K > 0, ∃ c > 0, ∀ t ≥ 0,
      ∫ z in (0 : ℝ)..1, (w t z ^ 2 + θ t z ^ 2) ≤
        K * (∫ z in (0 : ℝ)..1, (w 0 z ^ 2 + θ 0 z ^ 2)) * Real.exp (-c * t) := by
  obtain ⟨K, hK, c, hc, hmode⟩ := rayleigh_benard_uniform_mode_decay k Pr Ra hk hPr hRa w θ wDot
    θDot hw hLw hθ hw₀ hw₁ hLw₀ hLw₁ hθ₀ hθ₁ hLwJoint hθJoint hwDotCont hθDotCont hwDot hθDot
    hMomentum hHeat
  refine ⟨K, hK, c, hc, fun t ht => ?_⟩
  have hsum : ∀ s, HasSum (fun n : ℕ => 2 * (rayleighSineCoefficient n (w s) ^ 2 +
      rayleighSineCoefficient n (θ s) ^ 2)) (∫ z in (0 : ℝ)..1, (w s z ^ 2 + θ s z ^ 2)) := by
    intro s
    have h := (rayleigh_sine_parseval (w s) (hw s).continuous (hw₀ s)).add
      (rayleigh_sine_parseval (θ s) (hθ s).continuous (hθ₀ s))
    have hI : (∫ z in (0 : ℝ)..1, (w s z ^ 2 + θ s z ^ 2)) =
        (∫ z in (0 : ℝ)..1, w s z ^ 2) + ∫ z in (0 : ℝ)..1, θ s z ^ 2 :=
      intervalIntegral.integral_add (f := fun z => w s z ^ 2) (g := fun z => θ s z ^ 2)
        (((hw s).continuous.pow 2).intervalIntegrable _ _)
        (((hθ s).continuous.pow 2).intervalIntegrable _ _)
    rw [hI]
    convert h using 1
    funext n; ring
  have hR := (hsum 0).mul_left (K * Real.exp (-c * t))
  have hle := hasSum_le (fun n => ?_) (hsum t) hR
  · calc _ ≤ _ := hle
      _ = _ := by ring
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [rayleighSineCoefficient]
    · have := hmode n hn t ht
      have he : 0 < Real.exp (-c * t) := Real.exp_pos _
      nlinarith

end Coelestis.ContinuumMechanics
