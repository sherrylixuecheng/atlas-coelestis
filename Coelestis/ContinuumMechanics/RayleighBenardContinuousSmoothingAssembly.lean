import Coelestis.ContinuumMechanics.RayleighBenardContinuousPlateAssembly
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# FL-20 · Gaussian smoothing on the continuous horizontal layer

The exact positive-vertical multiplier retains diffusion at the full
three-dimensional frequency. Square-integrable physical initial data
therefore yield absolutely integrable Cartesian coefficients after
every strictly positive time, with integrable polynomial bounds on
positive time strips. The vertical-constant heat sector has its own
horizontal bound.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter MeasureTheory
open scoped BigOperators NNReal ENNReal Matrix Matrix.Norms.Operator lp
namespace Coelestis.ContinuumMechanics

/-- Squared physical frequency in the dual coordinates of Mathlib's Fourier transform. -/
noncomputable def rayleighContinuousDualA (q : RayleighContinuousFrequency) : ℝ :=
  rayleighContinuousA ((2 * Real.pi) • q.1, q.2)

/-- The actual Cartesian positive-mode coefficient representative at a dual frequency. -/
noncomputable def rayleighContinuousEvolvedPlateCoefficient (Pr Ra t : ℝ)
    (f : RayleighContinuousFrequency → RayleighContinuousFibre)
    (q : RayleighContinuousFrequency) (i : Fin 5) : ℂ :=
  ∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra q i j *
    rayleighPositiveUnpack (rayleighContinuousMultiplier Pr Ra t
      ((2 * Real.pi) • q.1, q.2) (f q)) j

open private rayleighContinuousA_pos rayleighContinuousS_bounds rayleighFibreEnergy
  rayleighFibreEnergy_eq rayleighModalEnergy_estimate from
  Coelestis.ContinuumMechanics.RayleighBenardContinuousMultiplier

/-- The actual normalized multiplier retains full horizontal and vertical Gaussian decay. -/
theorem rayleigh_continuous_multiplier_gaussian (Pr Ra t : ℝ) (hPr : 0 < Pr) (ht : 0 ≤ t)
    (q : RayleighContinuousFrequency) (x : RayleighContinuousFibre) :
    ‖rayleighContinuousMultiplier Pr Ra t q x‖ ≤
      2 * Real.exp ((|Pr * Ra + 1| / 2 - min Pr 1 * rayleighContinuousA q) * t) * ‖x‖ := by
  let a := rayleighContinuousA q
  let s := rayleighContinuousS q
  let m := |Pr * Ra + 1|
  let d := min Pr 1
  let W (r : ℝ) := (rayleighContinuousMultiplier Pr Ra r q x).1
  have ha : 0 < a := rayleighContinuousA_pos q
  have hs := rayleighContinuousS_bounds q
  have hW (r : ℝ) : HasDerivAt W ((rayleighContinuousGenerator Pr Ra q).mulVec (W r)) r :=
    rayleigh_continuous_longitudinal_deriv Pr Ra r q x
  have hRe (r : ℝ) (i : Fin 2) : HasDerivAt (fun u => (W u i).re)
      (((rayleighContinuousGenerator Pr Ra q).mulVec (W r)) i).re r := by
    let L := Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i)
    exact L.hasFDerivAt.comp_hasDerivAt r (hW r)
  have hIm (r : ℝ) (i : Fin 2) : HasDerivAt (fun u => (W u i).im)
      (((rayleighContinuousGenerator Pr Ra q).mulVec (W r)) i).im r := by
    let L := Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i)
    exact L.hasFDerivAt.comp_hasDerivAt r (hW r)
  let V (r : ℝ) := rayleighFibreEnergy (W r)
  let V' (r : ℝ) :=
    let z := W r
    let y := (rayleighContinuousGenerator Pr Ra q).mulVec z
    2 * (z 0).re * (y 0).re + 2 * (z 0).im * (y 0).im +
      (2 * (z 1).re * (y 1).re + 2 * (z 1).im * (y 1).im)
  have hV (r : ℝ) : HasDerivAt V (V' r) r := by
    simpa only [V, V', rayleighFibreEnergy, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_def, Pi.pow_def] using
      (((hRe r 0).pow 2).add ((hIm r 0).pow 2)).add
        (((hRe r 1).pow 2).add ((hIm r 1).pow 2))
  have hCross (u v : ℝ) :
      2 * u * (-(Pr * a) * u + Pr * Ra * s * v) + 2 * v * (-a * v + s * u) ≤
        (m - 2 * d * a) * (u ^ 2 + v ^ 2) := by
    have h := rayleighModalEnergy_estimate Pr Ra 0 s u v hPr.le le_rfl hs.1 hs.2
    simp only [mul_zero, neg_zero, zero_mul, zero_add] at h
    have h₁ := mul_le_mul_of_nonneg_right (min_le_left Pr 1) (by positivity : 0 ≤ a * u ^ 2)
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right Pr 1) (by positivity : 0 ≤ a * v ^ 2)
    dsimp only [m, d]
    nlinarith only [h, h₁, h₂]
  have hIneq (r : ℝ) : V' r ≤ (m - 2 * d * a) * V r := by
    have hr := hCross (W r 0).re (W r 1).re
    have hi := hCross (W r 0).im (W r 1).im
    have hRow₀ :
        ((rayleighContinuousGenerator Pr Ra q).mulVec (W r)) 0 =
          Complex.ofReal (-(Pr * a)) * W r 0 + Complex.ofReal (Pr * Ra * s) * W r 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rfl
    have hRow₁ :
        ((rayleighContinuousGenerator Pr Ra q).mulVec (W r)) 1 =
          Complex.ofReal s * W r 0 + Complex.ofReal (-a) * W r 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rfl
    dsimp only [V', V, rayleighFibreEnergy]
    rw [hRow₀, hRow₁]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linarith
  have hE := decay_of_deriv_le V V' (2 * d * a - m)
    (continuous_iff_continuousAt.2 fun r => (hV r).continuousAt)
    (fun r _ => hV r) (fun r _ => by simpa only [neg_sub] using hIneq r) t ht
  simp only [neg_sub, V, rayleighFibreEnergy_eq, W, rayleigh_continuous_multiplier_zero] at hE
  let e := Real.exp ((m / 2 - d * a) * t)
  have he : e ^ 2 = Real.exp ((m - 2 * d * a) * t) := by
    rw [show e = Real.exp ((m / 2 - d * a) * t) from rfl, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hPart₀ : ‖x.1 0‖ ≤ ‖x‖ := (norm_le_pi_norm x.1 0).trans (le_max_left _ _)
  have hPart₁ : ‖x.1 1‖ ≤ ‖x‖ := (norm_le_pi_norm x.1 1).trans (le_max_left _ _)
  rw [← he] at hE
  have hBoundEnergy :
      ‖(W t) 0‖ ^ 2 + ‖(W t) 1‖ ^ 2 ≤ (2 * e * ‖x‖) ^ 2 := by
    apply hE.trans
    calc
      _ ≤ (2 * ‖x‖ ^ 2) * e ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith [sq_le_sq₀ (norm_nonneg _) (norm_nonneg x) |>.2 hPart₀,
          sq_le_sq₀ (norm_nonneg _) (norm_nonneg x) |>.2 hPart₁]
      _ ≤ _ := by nlinarith [sq_nonneg (e * ‖x‖)]
  have hePos : 0 ≤ e := (Real.exp_pos _).le
  have hPos : 0 ≤ 2 * e * ‖x‖ := by positivity
  have hLong : ‖W t‖ ≤ 2 * e * ‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg hPos).2
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) hPos).1
    fin_cases i
    · change ‖W t 0‖ ^ 2 ≤ _
      linarith [sq_nonneg ‖W t 1‖]
    · change ‖W t 1‖ ^ 2 ≤ _
      linarith [sq_nonneg ‖W t 0‖]
  have hHeat : ‖(rayleighContinuousMultiplier Pr Ra t q x).2‖ ≤ e * ‖x‖ := by
    change ‖Complex.ofReal (Real.exp (-(Pr * a) * t)) * x.2‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    have hRate : -(Pr * a) ≤ m / 2 - d * a := by
      have hd := mul_le_mul_of_nonneg_right (min_le_left Pr 1) ha.le
      have hm : 0 ≤ m := abs_nonneg _
      change d * a ≤ Pr * a at hd
      linarith
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hRate ht))
      (le_max_right _ _) (norm_nonneg _) hePos
  change max ‖W t‖ ‖(rayleighContinuousMultiplier Pr Ra t q x).2‖ ≤ 2 * e * ‖x‖
  exact max_le hLong (hHeat.trans (by nlinarith [mul_nonneg hePos (norm_nonneg x)]))


private theorem rayleighContinuousDualA_nonneg (q : RayleighContinuousFrequency) :
    0 ≤ rayleighContinuousDualA q := (rayleighContinuousA_pos _).le

open private rayleighContinuousA_continuous from
  Coelestis.ContinuumMechanics.RayleighBenardContinuousMultiplier

private theorem rayleighContinuousDualA_continuous : Continuous rayleighContinuousDualA := by
  exact rayleighContinuousA_continuous.comp
    (((continuous_const : Continuous (fun _ : RayleighContinuousFrequency => 2 * Real.pi)).smul
      continuous_fst).prodMk continuous_snd)

private theorem rayleigh_horizontal_gaussian_integrable (b : ℝ) (hb : 0 < b) :
    Integrable (fun ξ : RayleighHorizontalFrequency => Real.exp (-b * ‖ξ‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (b : ℂ)) (by simpa using hb) 0 (0 : RayleighHorizontalFrequency)).norm
  refine h.congr (ae_of_all _ fun ξ => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp, ← Complex.ofReal_pow,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem rayleigh_dual_gaussian_integrable (c : ℝ) (hc : 0 < c) :
    Integrable (fun q => Real.exp (-c * rayleighContinuousDualA q)) rayleighContinuousSpectralMeasure := by
  let b := c * (2 * Real.pi) ^ 2
  have hb : 0 < b := by dsimp [b]; positivity [Real.pi_pos]
  have hGauss := rayleigh_horizontal_gaussian_integrable b hb
  have hVert : Integrable (fun n : ℕ => Real.exp (-c * (((n : ℝ) + 1) * Real.pi) ^ 2))
      Measure.count := by
    apply integrable_count_iff.mpr
    have hSum := Real.summable_exp_nat_mul_iff.mpr
      (neg_lt_zero.mpr (mul_pos hc (sq_pos_of_pos Real.pi_pos)))
    refine hSum.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro n
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    rw [mul_pow]
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hnn : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    have hf := mul_le_mul_of_nonpos_left hnn (neg_nonpos.mpr (mul_nonneg hc.le (sq_nonneg Real.pi)))
    convert hf using 1 <;> ring
  refine (hGauss.mul_prod hVert).congr (ae_of_all _ fun q => ?_)
  change Real.exp (-b * ‖q.1‖ ^ 2) * Real.exp (-c * (((q.2 : ℝ) + 1) * Real.pi) ^ 2) = _
  rw [← Real.exp_add]
  congr 1
  simp only [rayleighContinuousDualA, rayleighContinuousA, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, b]
  ring

private theorem rayleigh_dual_gaussian_memLp (c : ℝ) (hc : 0 < c) :
    MemLp (fun q => Real.exp (-c * rayleighContinuousDualA q)) 2 rayleighContinuousSpectralMeasure := by
  have hm : AEStronglyMeasurable (fun q => Real.exp (-c * rayleighContinuousDualA q))
      rayleighContinuousSpectralMeasure :=
    (Real.continuous_exp.comp (rayleighContinuousDualA_continuous.const_mul (-c))).measurable.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  refine (rayleigh_dual_gaussian_integrable (2 * c) (by positivity)).congr (ae_of_all _ fun q => ?_)
  change Real.exp (-(2 * c) * rayleighContinuousDualA q) = Real.exp (-c * rayleighContinuousDualA q) ^ 2
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem rayleigh_polynomial_gaussian (d A : ℝ) (hd : 0 < d) (hA : 0 ≤ A) (m : ℕ) :
    (1 + A) ^ m * Real.exp (-d * A) ≤
      ((m.factorial : ℝ) / (d / 2) ^ m * Real.exp (d / 2)) * Real.exp (-(d / 2) * A) := by
  let k := (d / 2) ^ m
  have hk : 0 < k := by dsimp only [k]; positivity
  have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hp := Real.pow_div_factorial_le_exp (d / 2 * (1 + A))
    (show 0 ≤ d / 2 * (1 + A) by positivity) m
  rw [mul_pow, div_le_iff₀ hf] at hp
  have h₁ : (1 + A) ^ m ≤ (m.factorial : ℝ) / k * Real.exp (d / 2 * (1 + A)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    simpa only [k, mul_comm] using hp
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans_eq ?_
  calc
    _ = (m.factorial : ℝ) / k * Real.exp (d / 2 * (1 + A) + -d * A) := by
      rw [mul_assoc, Real.exp_add]
    _ = (m.factorial : ℝ) / k * Real.exp (d / 2 + -(d / 2) * A) := by
      congr 2
      ring
    _ = _ := by rw [Real.exp_add, ← mul_assoc]

open private rayleighContinuousPlateSymbols_bound from
  Coelestis.ContinuumMechanics.RayleighBenardContinuousPlateAssembly

private theorem rayleighPositiveUnpack_norm_le (u : RayleighContinuousFibre) (i : Fin 3) :
    ‖rayleighPositiveUnpack u i‖ ≤ ‖u‖ := by
  fin_cases i
  · exact (norm_le_pi_norm u.1 0).trans (le_max_left _ _)
  · exact (norm_le_pi_norm u.1 1).trans (le_max_left _ _)
  · exact le_max_right _ _

set_option maxHeartbeats 900000 in
/-- All Cartesian positive-mode coefficients and their polynomial frequency
weights have one integrable bound on any strictly positive time strip. -/
theorem rayleigh_continuous_positive_plate_strip_envelope (Pr Ra τ T : ℝ)
    (hPr : 0 < Pr) (hτ : 0 < τ)
    (f : RayleighContinuousFrequency → RayleighContinuousFibre)
    (hf : MemLp f 2 rayleighContinuousSpectralMeasure) (m : ℕ) :
    ∃ E : RayleighContinuousFrequency → ℝ, Integrable E rayleighContinuousSpectralMeasure ∧
      (∀ q, 0 ≤ E q) ∧
      ∀ (t : ℝ), τ ≤ t → t ≤ T → ∀ (q : RayleighContinuousFrequency) (i : Fin 5),
        (1 + rayleighContinuousDualA q) ^ m *
          ‖rayleighContinuousEvolvedPlateCoefficient Pr Ra t f q i‖ ≤ E q := by
  let D := min Pr 1
  let c := D * τ
  let γ := |Pr * Ra + 1| / 2
  let C := max 1 (|Pr * Ra| / Real.pi)
  let K := ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (c / 2)
  let B := 6 * C * Real.exp (γ * T)
  have hc : 0 < c := mul_pos (lt_min hPr one_pos) hτ
  have hγ : 0 ≤ γ := div_nonneg (abs_nonneg _) (by norm_num)
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let E := fun q => (B * K) * (Real.exp (-(c / 2) * rayleighContinuousDualA q) * ‖f q‖)
  have hInt := ((rayleigh_dual_gaussian_memLp (c / 2) (half_pos hc)).integrable_mul hf.norm).const_mul (B * K)
  refine ⟨E, hInt, fun q => by dsimp only [E]; positivity, ?_⟩
  intro t ht hT q i
  let A := rayleighContinuousDualA q
  let u := rayleighContinuousMultiplier Pr Ra t ((2 * Real.pi) • q.1, q.2) (f q)
  have hA : 0 ≤ A := rayleighContinuousDualA_nonneg q
  have hExp : Real.exp ((γ - D * A) * t) ≤ Real.exp (γ * T) * Real.exp (-c * A) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hγt := mul_le_mul_of_nonneg_left hT hγ
    have hDt := mul_le_mul_of_nonneg_left ht (show 0 ≤ D * A from mul_nonneg (lt_min hPr one_pos).le hA)
    dsimp only [c]
    nlinarith only [hγt, hDt]
  have hU : ‖u‖ ≤ (2 * Real.exp (γ * T) * Real.exp (-c * A)) * ‖f q‖ := by
    refine (rayleigh_continuous_multiplier_gaussian Pr Ra t hPr (hτ.le.trans ht) _ _).trans ?_
    change 2 * Real.exp ((γ - D * A) * t) * ‖f q‖ ≤ _
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg _)
  have hOut : ‖rayleighContinuousEvolvedPlateCoefficient Pr Ra t f q i‖ ≤ 3 * (C * ‖u‖) := by
    exact (norm_sum_le _ _).trans (by
      calc
        _ ≤ ∑ _ : Fin 3, C * ‖u‖ := Finset.sum_le_sum fun j _ => by
          rw [norm_mul]
          exact mul_le_mul (rayleighContinuousPlateSymbols_bound Pr Ra q i j)
            (rayleighPositiveUnpack_norm_le u j) (norm_nonneg _) hC
        _ = _ := by simp)
  calc
    _ ≤ (1 + A)^m * (3 * (C * ‖u‖)) :=
      mul_le_mul_of_nonneg_left hOut (by positivity)
    _ ≤ (1 + A)^m * (3 * (C * ((2 * Real.exp (γ * T) * Real.exp (-c * A)) * ‖f q‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hC)
        (by norm_num)) (by positivity)
    _ = B * ‖f q‖ * ((1 + A)^m * Real.exp (-c * A)) := by dsimp only [B]; ring
    _ ≤ B * ‖f q‖ * (K * Real.exp (-(c / 2) * A)) :=
      mul_le_mul_of_nonneg_left (rayleigh_polynomial_gaussian c A hc hA m) (by positivity)
    _ = _ := by dsimp only [E, A]; ring

open private rayleighPositivePack_memLp from
  Coelestis.ContinuumMechanics.RayleighBenardContinuousAssembly

/-- The packed initial Fourier coefficients belong to the product spectral
space for arbitrary square-integrable physical-horizontal coefficient data. -/
theorem rayleigh_continuous_physical_initial_pack_memLp
    (u₀ : Fin 3 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2) :
    MemLp (fun q : RayleighContinuousFrequency =>
      rayleighPositivePack (fun i =>
        Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ)) (u₀ i) q.1 q.2))
      2 rayleighContinuousSpectralMeasure := by
  let F := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
  obtain ⟨B, hB⟩ := rayleigh_continuous_sequence_product_plancherel
  let S (i : Fin 3) := B (F (u₀ i))
  refine MemLp.ae_eq ?_ (rayleighPositivePack_memLp S)
  filter_upwards [ae_all_iff.2 (fun i : Fin 3 => hB (F (u₀ i)))] with q hq
  exact congrArg rayleighPositivePack (funext hq)

/-- A vertical derivative weight has a common integrable strip envelope for
the actual evolved coefficients. -/
theorem rayleigh_continuous_positive_plate_vertical_envelope (Pr Ra τ T : ℝ)
    (hPr : 0 < Pr) (hτ : 0 < τ)
    (f : RayleighContinuousFrequency → RayleighContinuousFibre)
    (hf : MemLp f 2 rayleighContinuousSpectralMeasure) (m : ℕ) :
    ∃ E : RayleighContinuousFrequency → ℝ, Integrable E rayleighContinuousSpectralMeasure ∧
      (∀ q, 0 ≤ E q) ∧
      ∀ (t : ℝ), τ ≤ t → t ≤ T → ∀ (q : RayleighContinuousFrequency) (i : Fin 5),
        (((q.2 : ℝ) + 1) * Real.pi) ^ m *
          ‖rayleighContinuousEvolvedPlateCoefficient Pr Ra t f q i‖ ≤ E q := by
  obtain ⟨E, hE, hE₀, hDom⟩ :=
    rayleigh_continuous_positive_plate_strip_envelope Pr Ra τ T hPr hτ f hf m
  refine ⟨E, hE, hE₀, fun t ht hT q i => ?_⟩
  let β := ((q.2 : ℝ) + 1) * Real.pi
  have hβ₀ : 0 ≤ β := by dsimp only [β]; positivity [Real.pi_pos]
  have hβ : β ≤ 1 + rayleighContinuousDualA q := by
    change β ≤ 1 + (‖(2 * Real.pi) • q.1‖ ^ 2 + β ^ 2)
    nlinarith [sq_nonneg ‖(2 * Real.pi) • q.1‖, sq_nonneg (β - 1 / 2)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ₀ hβ _) (norm_nonneg _)).trans
    (hDom t ht hT q i)

private theorem rayleigh_horizontal_gaussian_memLp (c : ℝ) (hc : 0 < c) :
    MemLp (fun ξ : RayleighHorizontalFrequency => Real.exp (-(c / 2) * ‖ξ‖ ^ 2)) 2 volume := by
  have hNorm : Continuous (fun ξ : RayleighHorizontalFrequency => ‖ξ‖ ^ 2) :=
    continuous_norm.pow 2
  have hMeas : AEStronglyMeasurable
      (fun ξ : RayleighHorizontalFrequency => Real.exp (-(c / 2) * ‖ξ‖ ^ 2)) volume :=
    (Real.continuous_exp.comp (hNorm.const_mul (-(c / 2)))).measurable.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hMeas).mpr
  refine (rayleigh_horizontal_gaussian_integrable c hc).congr (ae_of_all _ fun ξ => ?_)
  change Real.exp (-c * ‖ξ‖ ^ 2) = Real.exp (-(c / 2) * ‖ξ‖ ^ 2) ^ 2
  rw [pow_two (Real.exp (-(c / 2) * ‖ξ‖ ^ 2)), ← Real.exp_add]
  congr 1
  ring

private theorem rayleigh_transverse_zero_weighted_bound (d τ t A : ℝ) (hd : 0 < d)
    (hτ : 0 < τ) (ht : τ ≤ t) (hA : 0 ≤ A) (m : ℕ) :
    let c := d * τ
    let K := ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (c / 2)
    (1 + A) ^ m * Real.exp (-d * A * t) ≤ K * Real.exp (-(c / 2) * A) := by
  let c := d * τ
  have hr : -d * A ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) hA
  have hExp : Real.exp (-d * A * t) ≤ Real.exp (-c * A) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -d * A * τ := mul_le_mul_of_nonpos_left ht hr
      _ = _ := by dsimp only [c]; ring
  exact (mul_le_mul_of_nonneg_left hExp (pow_nonneg (add_nonneg zero_le_one hA) m)).trans
    (rayleigh_polynomial_gaussian c A (mul_pos hd hτ) hA m)

private theorem rayleigh_transverse_zero_norm (d t : ℝ)
    (ξ : RayleighHorizontalFrequency) (x : ℂ) :
    ‖rayleighContinuousTransverseZero d t ξ x‖ =
      Real.exp (-d * ‖ξ‖ ^ 2 * t) * ‖x‖ := by
  unfold rayleighContinuousTransverseZero
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos (-(d * ‖ξ‖ ^ 2) * t)).le]
  rw [neg_mul d (‖ξ‖ ^ 2)]

/-- The actual vertical-constant heat coefficient and all its polynomial
horizontal weights have one integrable bound on a positive time strip. -/
theorem rayleigh_continuous_transverse_zero_strip_envelope (Pr τ : ℝ)
    (hPr : 0 < Pr) (hτ : 0 < τ)
    (u₀ : Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency)) (m : ℕ) :
    let F := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency ℂ
    ∃ E : RayleighHorizontalFrequency → ℝ, Integrable E ∧ (∀ ξ, 0 ≤ E ξ) ∧
      ∀ (t : ℝ), τ ≤ t → ∀ ξ : RayleighHorizontalFrequency,
        (1 + ‖ξ‖ ^ 2) ^ m *
          ‖rayleighContinuousTransverseZero (Pr * (2 * Real.pi) ^ 2) t ξ (F u₀ ξ)‖ ≤ E ξ := by
  let F := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency ℂ
  let d := Pr * (2 * Real.pi) ^ 2
  let c := d * τ
  let K := ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (c / 2)
  have hd : 0 < d := by dsimp only [d]; positivity [Real.pi_pos]
  have hc : 0 < c := mul_pos hd hτ
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let E := fun ξ : RayleighHorizontalFrequency =>
    K * (Real.exp (-(c / 2) * ‖ξ‖ ^ 2) * ‖F u₀ ξ‖)
  have hInit : MemLp (fun ξ : RayleighHorizontalFrequency => ‖F u₀ ξ‖) 2 volume :=
    (Lp.memLp (F u₀)).norm
  have hInt : Integrable E := ((rayleigh_horizontal_gaussian_memLp c hc).integrable_mul hInit).const_mul K
  refine ⟨E, hInt, fun ξ => by dsimp only [E]; positivity, fun t ht ξ => ?_⟩
  rw [rayleigh_transverse_zero_norm]
  have h := rayleigh_transverse_zero_weighted_bound d τ t (‖ξ‖ ^ 2) hd hτ ht (sq_nonneg _) m
  calc
    _ = ((1 + ‖ξ‖ ^ 2) ^ m * Real.exp (-d * ‖ξ‖ ^ 2 * t)) * ‖F u₀ ξ‖ :=
      (mul_assoc _ _ _).symm
    _ ≤ (K * Real.exp (-(c / 2) * ‖ξ‖ ^ 2)) * ‖F u₀ ξ‖ :=
      mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = E ξ := mul_assoc _ _ _

open private rayleighContinuousPlateSymbols_measurable from
  Coelestis.ContinuumMechanics.RayleighBenardContinuousPlateAssembly

set_option maxHeartbeats 500000 in
/-- The coefficient representatives are strongly measurable in the product
frequency variable, including for nonsmooth square-integrable data. -/
theorem rayleigh_continuous_evolved_plate_coefficient_measurable (Pr Ra t : ℝ)
    (f : RayleighContinuousFrequency → RayleighContinuousFibre)
    (hf : MemLp f 2 rayleighContinuousSpectralMeasure) (i : Fin 5) :
    AEStronglyMeasurable (fun q => rayleighContinuousEvolvedPlateCoefficient Pr Ra t f q i)
      rayleighContinuousSpectralMeasure := by
  have hXi : Continuous (fun q : RayleighContinuousFrequency => ((2 * Real.pi) • q.1, q.2)) :=
    ((continuous_const : Continuous (fun _ : RayleighContinuousFrequency => 2 * Real.pi)).smul
      continuous_fst).prodMk continuous_snd
  let Z := RayleighContinuousFrequency × RayleighContinuousFibre
  have hTime : Continuous (fun z : Z => (t, z)) := continuous_const.prodMk continuous_id
  have hEvolve : Continuous (fun z : Z => rayleighContinuousMultiplier Pr Ra t z.1 z.2) := by
    have hComp := (rayleigh_continuous_multiplier_continuous Pr Ra).comp hTime
    exact hComp
  have hPair : AEStronglyMeasurable
      (fun q : RayleighContinuousFrequency => (((2 * Real.pi) • q.1, q.2), f q) : _ → Z)
      rayleighContinuousSpectralMeasure :=
    hXi.measurable.aestronglyMeasurable.prodMk hf.aestronglyMeasurable
  have hU : AEStronglyMeasurable (fun q =>
      rayleighContinuousMultiplier Pr Ra t ((2 * Real.pi) • q.1, q.2) (f q))
      rayleighContinuousSpectralMeasure := by
    have hComp := hEvolve.comp_aestronglyMeasurable hPair
    exact hComp
  have hProj (j : Fin 3) : Continuous (fun x : RayleighContinuousFibre => rayleighPositiveUnpack x j) := by
    fin_cases j
    · change Continuous (fun x : RayleighContinuousFibre => x.1 0)
      exact (continuous_apply (0 : Fin 2)).comp continuous_fst
    · change Continuous (fun x : RayleighContinuousFibre => x.1 1)
      exact (continuous_apply (1 : Fin 2)).comp continuous_fst
    · exact continuous_snd
  unfold rayleighContinuousEvolvedPlateCoefficient
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
    ((rayleighContinuousPlateSymbols_measurable Pr Ra i j).aestronglyMeasurable).mul
      ((hProj j).comp_aestronglyMeasurable hU)

/-- The vertically weighted actual coefficients are absolutely integrable
over the horizontal frequencies and positive vertical modes. -/
theorem rayleigh_continuous_positive_plate_vertical_integrable (Pr Ra t : ℝ)
    (hPr : 0 < Pr) (ht : 0 < t) (f : RayleighContinuousFrequency → RayleighContinuousFibre)
    (hf : MemLp f 2 rayleighContinuousSpectralMeasure) (m : ℕ) (i : Fin 5) :
    Integrable (fun q : RayleighContinuousFrequency =>
      ((((q.2 : ℝ) + 1) * Real.pi) ^ m : ℝ) • rayleighContinuousEvolvedPlateCoefficient Pr Ra t f q i)
      rayleighContinuousSpectralMeasure := by
  obtain ⟨E, hE, -, hDom⟩ :=
    rayleigh_continuous_positive_plate_vertical_envelope Pr Ra t t hPr ht f hf m
  have hZ : Continuous (fun q : RayleighContinuousFrequency => (((q.2 : ℝ) + 1) * Real.pi) ^ m) :=
    (continuous_of_discreteTopology :
      Continuous (fun n : ℕ => (((n : ℝ) + 1) * Real.pi) ^ m)).comp continuous_snd
  refine hE.mono' (hZ.measurable.aestronglyMeasurable.smul
    (rayleigh_continuous_evolved_plate_coefficient_measurable Pr Ra t f hf i)) (ae_of_all _ fun q => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity [Real.pi_pos])]
  exact hDom t le_rfl le_rfl q i

end Coelestis.ContinuumMechanics
