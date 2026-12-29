import Coelestis.ContinuumMechanics.RayleighBenardActiveStabilityAssembly
import Coelestis.ContinuumMechanics.RayleighBenardContinuousAssembly
import Mathlib.Analysis.ODE.ExistUnique

/-!
# FL-20 · Continuous-horizontal onset and active energy

The common below-threshold longitudinal kinetic and temperature energy
decays under the actual continuous positive-mode multiplier and its
Plancherel evolution. Above the threshold, a positive-measure horizontal
band in the fundamental vertical mode supplies a growing square-
integrable wavepacket. The vertical-constant shear sector has a separate
heat evolution.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped NNReal ENNReal Matrix Matrix.Norms.Operator lp Topology Topology

namespace Coelestis.ContinuumMechanics

/-- Larger active characteristic root at the angular horizontal frequency. -/
noncomputable def rayleighContinuousGrowthRate (Pr Ra : ℝ) (q : RayleighContinuousFrequency) : ℝ :=
  let a := rayleighContinuousA q
  let s := rayleighContinuousS q
  (Real.sqrt (((Pr - 1) * a) ^ 2 + 4 * Pr * Ra * s ^ 2) - (Pr + 1) * a) / 2

/-- A real eigenvector in the original normalized active coordinates. -/
noncomputable def rayleighContinuousGrowingVector (Pr Ra : ℝ) (q : RayleighContinuousFrequency) :
    RayleighContinuousFibre :=
  (![Complex.ofReal (rayleighContinuousGrowthRate Pr Ra q + rayleighContinuousA q),
    Complex.ofReal (rayleighContinuousS q)], 0)

/-- A uniform weighted energy bound for the actual continuous active
multiplier, below the free–free onset. -/
theorem rayleigh_continuous_active_multiplier_decay (Pr Ra : ℝ) (hPr : 0 < Pr)
    (hRa : Ra < 27 * Real.pi ^ 4 / 4) :
    ∃ γ > 0, ∃ c > 0, ∀ (q : RayleighContinuousFrequency), q.1 ≠ 0 →
      ∀ (x : RayleighContinuousFibre) (t : ℝ), 0 ≤ t →
        let u := (rayleighContinuousMultiplier Pr Ra t q x).1
        ‖u 0‖ ^ 2 + γ * ‖u 1‖ ^ 2 ≤ (‖x.1 0‖ ^ 2 + γ * ‖x.1 1‖ ^ 2) * Real.exp (-c * t) := by
  obtain ⟨γ, hγ, μ, hμ, hDecay⟩ := rayleigh_benard_active_modal_decay Pr Ra hPr hRa
  let c := 2 * μ * Real.pi ^ 2
  have hc : 0 < c := by dsimp only [c]; positivity [Real.pi_pos]
  refine ⟨γ, hγ, c, hc, fun q hq x t ht => ?_⟩
  let k := ‖q.1‖
  let n := q.2 + 1
  let a := rayleighContinuousA q
  let s := rayleighContinuousS q
  let U (r : ℝ) := (rayleighContinuousMultiplier Pr Ra r q x).1
  have hk : 0 < k := norm_pos_iff.mpr hq
  have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have ha : k ^ 2 + ((n : ℝ) * Real.pi) ^ 2 = a := by simp [a, rayleighContinuousA, k, n]
  have hODE (r : ℝ) :
      HasDerivAt (fun τ => U τ 0) (Complex.ofReal (-(Pr * a)) * U r 0 +
        Complex.ofReal (Pr * Ra * s) * U r 1) r ∧
      HasDerivAt (fun τ => U τ 1) (Complex.ofReal s * U r 0 - Complex.ofReal a * U r 1) r := by
    have h := rayleigh_continuous_longitudinal_deriv Pr Ra r q x
    have h₀ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt.comp_hasDerivAt r h
    have h₁ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt.comp_hasDerivAt r h
    refine ⟨h₀.congr_deriv ?_, h₁.congr_deriv ?_⟩
    · change ((rayleighContinuousGenerator Pr Ra q).mulVec (U r)) 0 = _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rfl
    · change ((rayleighContinuousGenerator Pr Ra q).mulVec (U r)) 1 = _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg]
      rfl
  have hModal := hDecay k n hk hn (fun r => U r 0) (fun r => U r 1)
  simp only [ha] at hModal
  have hEnergy := hModal hODE t ht
  simp only [U, rayleigh_continuous_multiplier_zero] at hEnergy
  have hπ : Real.pi ≤ ((q.2 : ℝ) + 1) * Real.pi := by
    have hNat : 0 ≤ (q.2 : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hNat Real.pi_pos.le]
  have hLower : Real.pi ^ 2 ≤ a :=
    (pow_le_pow_left₀ Real.pi_pos.le hπ 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hExp : Real.exp (-(2 * μ * a) * t) ≤ Real.exp (-c * t) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (neg_le_neg (mul_le_mul_of_nonneg_left hLower (by positivity))) ht
  exact hEnergy.trans (mul_le_mul_of_nonneg_left hExp (by positivity))

private theorem rayleigh_L2_norm_sq_integral {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (f : Lp ℂ 2 ν) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K]
  change (∫ x, ((‖f x‖ : ℝ) : ℂ) ^ 2 ∂ν).re = _
  simp_rw [← Complex.ofReal_pow]
  rw [integral_complex_ofReal, Complex.ofReal_re]

/-- The actual Plancherel evolution of arbitrary positive-mode data has
uniform exponential decay in the weighted active energy below onset. -/
theorem rayleigh_continuous_active_physical_decay (Pr Ra : ℝ) (hPr : 0 < Pr)
    (hRa : Ra < 27 * Real.pi ^ 4 / 4) :
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let F := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    ∃ γ > 0, ∃ c > 0, ∀ (u₀ : Fin 3 → H),
      ∃ (u : ℝ≥0 → Fin 3 → H), Continuous u ∧ u 0 = u₀ ∧
        (∀ t : ℝ≥0, ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), ∀ (n : ℕ) (i : Fin 3),
          F (u t i) η n = rayleighPositiveUnpack
            (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • η, n)
              (rayleighPositivePack (fun j => F (u₀ j) η n))) i) ∧
        ∀ t : ℝ≥0, ‖u t 0‖ ^ 2 + γ * ‖u t 1‖ ^ 2 ≤
          (‖u₀ 0‖ ^ 2 + γ * ‖u₀ 1‖ ^ 2) * Real.exp (-c * (t : ℝ)) := by
  let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
  let F := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
  let ν := rayleighContinuousSpectralMeasure
  obtain ⟨γ, hγ, c, hc, hDecay⟩ := rayleigh_continuous_active_multiplier_decay Pr Ra hPr hRa
  refine ⟨γ, hγ, c, hc, fun u₀ => ?_⟩
  obtain ⟨B, u, hB, hu, hu₀, hU⟩ := rayleigh_continuous_positive_coefficients_physical Pr Ra hPr.le u₀
  refine ⟨u, hu, hu₀, fun t => ?_, fun t => ?_⟩
  · have hRep (v : Fin 3 → H) :
        ∀ᵐ q ∂ν, ∀ i : Fin 3, B (F (v i)) q = F (v i) q.1 q.2 :=
      ae_all_iff.2 (fun i => hB (F (v i)))
    have hUnpack : ∀ᵐ q ∂ν, ∀ i : Fin 3,
        F (u t i) q.1 q.2 = rayleighPositiveUnpack
          (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • q.1, q.2)
            (rayleighPositivePack (fun j => F (u₀ j) q.1 q.2))) i := by
      filter_upwards [ae_all_iff.2 (hU t), hRep (u t), hRep u₀] with q hq hqt hq₀
      intro i
      simp only [← hqt, ← hq₀]
      exact hq i
    exact (Measure.ae_ae_of_ae_prod hUnpack).mono fun ξ hξ => Measure.ae_count_iff.1 hξ
  · let a (i : Fin 3) := B (F (u t i))
    let b (i : Fin 3) := B (F (u₀ i))
    let e := Real.exp (-c * (t : ℝ))
    have hAxis : ∀ᵐ q ∂ν, q.1 ≠ 0 := by
      have h : ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency), ξ ≠ 0 := by
        simp [ae_iff, measure_singleton]
      exact Measure.quasiMeasurePreserving_fst.ae h
    have hIneq : ∀ᵐ q ∂ν, ‖a 0 q‖ ^ 2 + γ * ‖a 1 q‖ ^ 2 ≤
        (‖b 0 q‖ ^ 2 + γ * ‖b 1 q‖ ^ 2) * e := by
      filter_upwards [hAxis, hU t 0, hU t 1] with q hq h₀ h₁
      have hNe : (2 * Real.pi) • q.1 ≠ 0 :=
        smul_ne_zero (ne_of_gt (by positivity [Real.pi_pos] : 0 < 2 * Real.pi)) hq
      rw [h₀, h₁]
      exact hDecay ((2 * Real.pi) • q.1, q.2) hNe _ t t.coe_nonneg
    have hInt (f : Lp ℂ 2 ν) : Integrable (fun q => ‖f q‖ ^ 2) ν :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    have hEnergy := integral_mono_ae ((hInt (a 0)).add ((hInt (a 1)).const_mul γ))
      (((hInt (b 0)).add ((hInt (b 1)).const_mul γ)).mul_const e) hIneq
    simp only [Pi.add_apply, integral_mul_const] at hEnergy
    rw [integral_add (hInt (a 0)) ((hInt (a 1)).const_mul γ),
      integral_add (hInt (b 0)) ((hInt (b 1)).const_mul γ)] at hEnergy
    simp only [integral_const_mul, ← rayleigh_L2_norm_sq_integral] at hEnergy
    simpa only [a, b, e, LinearIsometryEquiv.norm_map] using hEnergy


open private rayleighContinuousA_pos rayleighContinuousA_continuous rayleighContinuousS_continuous from
  Coelestis.ContinuumMechanics.RayleighBenardContinuousMultiplier

private theorem rayleigh_continuous_growth_rate_continuous (Pr Ra : ℝ) :
    Continuous (rayleighContinuousGrowthRate Pr Ra) := by
  have hA := rayleighContinuousA_continuous
  have hS := rayleighContinuousS_continuous
  exact ((((hA.const_mul (Pr - 1)).pow 2).add ((hS.pow 2).const_mul (4 * Pr * Ra))).sqrt.sub
    (hA.const_mul (Pr + 1))).div_const 2

private theorem rayleigh_continuous_growing_vector_continuous (Pr Ra : ℝ) :
    Continuous (rayleighContinuousGrowingVector Pr Ra) := by
  apply Continuous.prodMk _ continuous_const
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun q => Complex.ofReal (rayleighContinuousGrowthRate Pr Ra q + rayleighContinuousA q))
    exact Complex.continuous_ofReal.comp ((rayleigh_continuous_growth_rate_continuous Pr Ra).add
      rayleighContinuousA_continuous)
  · change Continuous (fun q => Complex.ofReal (rayleighContinuousS q))
    exact Complex.continuous_ofReal.comp rayleighContinuousS_continuous

private theorem rayleigh_continuous_growth_rate_characteristic (Pr Ra : ℝ)
    (hPr : 0 < Pr) (hRa : 0 ≤ Ra) (q : RayleighContinuousFrequency) :
    let rate := rayleighContinuousGrowthRate Pr Ra q
    let a := rayleighContinuousA q
    let s := rayleighContinuousS q
    (rate + Pr * a) * (rate + a) = Pr * Ra * s ^ 2 := by
  let a := rayleighContinuousA q
  let s := rayleighContinuousS q
  have hD : 0 ≤ ((Pr - 1) * a) ^ 2 + 4 * Pr * Ra * s ^ 2 := by positivity
  have hSq := Real.sq_sqrt hD
  unfold rayleighContinuousGrowthRate
  change ((Real.sqrt _ - (Pr + 1) * a) / 2 + Pr * a) *
    ((Real.sqrt _ - (Pr + 1) * a) / 2 + a) = Pr * Ra * s ^ 2
  nlinarith only [hSq]

private theorem rayleigh_continuous_multiplier_on_growing_vector (Pr Ra t : ℝ)
    (hPr : 0 < Pr) (hRa : 0 ≤ Ra) (q : RayleighContinuousFrequency) :
    rayleighContinuousMultiplier Pr Ra t q (rayleighContinuousGrowingVector Pr Ra q) =
      Real.exp (rayleighContinuousGrowthRate Pr Ra q * t) • rayleighContinuousGrowingVector Pr Ra q := by
  let rate := rayleighContinuousGrowthRate Pr Ra q
  let a := rayleighContinuousA q
  let s := rayleighContinuousS q
  let x := rayleighContinuousGrowingVector Pr Ra q
  let M := rayleighContinuousGenerator Pr Ra q
  have hChar : (rate + Pr * a) * (rate + a) = Pr * Ra * s ^ 2 :=
    rayleigh_continuous_growth_rate_characteristic Pr Ra hPr hRa q
  have hEigen : M.mulVec x.1 = rate • x.1 := by
    funext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h : -(Pr * a) * (rate + a) + (Pr * Ra * s) * s = rate * (rate + a) := by
        linear_combination -hChar
      change Complex.ofReal (-(Pr * a)) * Complex.ofReal (rate + a) +
        Complex.ofReal (Pr * Ra * s) * Complex.ofReal s = rate • Complex.ofReal (rate + a)
      rw [Complex.real_smul]
      exact_mod_cast h
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h : s * (rate + a) + (-a) * s = rate * s := by ring
      change Complex.ofReal s * Complex.ofReal (rate + a) + Complex.ofReal (-a) * Complex.ofReal s =
        rate • Complex.ofReal s
      rw [Complex.real_smul]
      exact_mod_cast h
  let L : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
    (Matrix.mulVecLin M).restrictScalars ℝ |>.toContinuousLinearMap
  have hL (y : Fin 2 → ℂ) : L y = M.mulVec y := rfl
  let U (r : ℝ) := (rayleighContinuousMultiplier Pr Ra r q x).1
  let V (r : ℝ) := Real.exp (rate * r) • x.1
  have hU (r : ℝ) : HasDerivAt U (L (U r)) r := rayleigh_continuous_longitudinal_deriv Pr Ra r q x
  have hV (r : ℝ) : HasDerivAt V (L (V r)) r := by
    have h := (((hasDerivAt_id r).const_mul rate).exp).smul_const x.1
    refine h.congr_deriv ?_
    change (Real.exp (rate * r) * (rate * 1)) • x.1 = L (Real.exp (rate * r) • x.1)
    rw [map_smul, hL, hEigen, smul_smul, mul_one]
  have hEq : U = V :=
    ODE_solution_unique_univ (v := fun _ => L) (s := fun _ => Set.univ) (t₀ := 0)
      (fun _ => L.lipschitzWith.lipschitzOnWith)
      (fun r => ⟨hU r, Set.mem_univ _⟩) (fun r => ⟨hV r, Set.mem_univ _⟩)
      (by simp [U, V, rayleigh_continuous_multiplier_zero])
  apply Prod.ext
  · exact congrFun hEq t
  · change _ * (0 : ℂ) = Real.exp (rate * t) • (0 : ℂ)
    simp

private theorem rayleigh_continuous_critical_growth_positive (Pr Ra : ℝ)
    (hPr : 0 < Pr) (hRa : 27 * Real.pi ^ 4 / 4 < Ra) :
    let k := Real.pi / Real.sqrt 2
    let ξ : RayleighHorizontalFrequency := PiLp.single 2 0 k
    0 < rayleighContinuousGrowthRate Pr Ra (ξ, 0) := by
  let k := Real.pi / Real.sqrt 2
  let ξ : RayleighHorizontalFrequency := PiLp.single 2 0 k
  let q : RayleighContinuousFrequency := (ξ, 0)
  obtain ⟨hk, hmin⟩ := rayleigh_benard_free_free_neutral_minimum
  have hkξ : ‖ξ‖ = k := by rw [show ξ = PiLp.single 2 0 k from rfl, PiLp.norm_single,
    Real.norm_eq_abs, abs_of_pos hk]
  let a := rayleighContinuousA q
  let s := rayleighContinuousS q
  have ha := rayleighContinuousA_pos q
  have ha' : a = k ^ 2 + Real.pi ^ 2 := by simp [a, q, rayleighContinuousA, hkξ]
  have hs : s ^ 2 = k ^ 2 / a := by
    change (‖ξ‖ / Real.sqrt a) ^ 2 = _
    rw [hkξ, div_pow, Real.sq_sqrt ha.le]
  have hthr : a ^ 3 / k ^ 2 < Ra := by
    rw [ha']
    simpa only [one_mul, ← hmin] using hRa
  have hGap : Pr * a ^ 2 < Pr * Ra * s ^ 2 := by
    rw [hs, ← mul_div_assoc, lt_div_iff₀ ha]
    have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ (sq_pos_of_pos hk)).mp hthr) hPr
    nlinarith only [h]
  have hD : ((Pr + 1) * a) ^ 2 < ((Pr - 1) * a) ^ 2 + 4 * Pr * Ra * s ^ 2 := by
    nlinarith only [hGap]
  have hroot := (Real.lt_sqrt (by positivity : 0 ≤ (Pr + 1) * a)).mpr hD
  change 0 < (Real.sqrt (((Pr - 1) * a) ^ 2 + 4 * Pr * Ra * s ^ 2) - (Pr + 1) * a) / 2
  linarith

/-- Above the free–free threshold there is a nonzero square-integrable
wavepacket supported in a single fundamental-mode horizontal ball.
The exact forward multiplier evolves it with a strictly positive common
exponential lower rate. Frequencies are angular in this spectral statement. -/
theorem rayleigh_continuous_supercritical_wavepacket (Pr Ra : ℝ) (hPr : 0 < Pr)
    (hRa : 27 * Real.pi ^ 4 / 4 < Ra) :
    let ν := rayleighContinuousSpectralMeasure
    ∃ δ > 0, ∃ (ξ₀ : RayleighHorizontalFrequency) (r : ℝ), 0 < r ∧
      ∃ f : Lp RayleighContinuousFibre 2 ν, f ≠ 0 ∧
        (∀ᵐ q ∂ν, (q.1 ∉ Metric.ball ξ₀ r ∨ q.2 ≠ 0) → f q = 0) ∧
        ∃ U : ℝ≥0 → Lp RayleighContinuousFibre 2 ν, Continuous U ∧ U 0 = f ∧
          (∀ t : ℝ≥0, U t =ᵐ[ν] fun q => rayleighContinuousMultiplier Pr Ra t q (f q)) ∧
          ∀ t : ℝ≥0, Real.exp (δ * (t : ℝ)) * ‖f‖ ≤ ‖U t‖ := by
  let ν := rayleighContinuousSpectralMeasure
  let ξ₀ : RayleighHorizontalFrequency := PiLp.single 2 0 (Real.pi / Real.sqrt 2)
  let q₀ : RayleighContinuousFrequency := (ξ₀, 0)
  let rate := rayleighContinuousGrowthRate Pr Ra
  let X := rayleighContinuousGrowingVector Pr Ra
  let δ := rate q₀ / 2
  let C := ‖X q₀‖ + 1
  have hrate : 0 < rate q₀ := rayleigh_continuous_critical_growth_positive Pr Ra hPr hRa
  have hδ : 0 < δ := half_pos hrate
  have hRa₀ : 0 ≤ Ra := le_of_lt ((by positivity [Real.pi_pos] : 0 < 27 * Real.pi ^ 4 / 4).trans hRa)
  have hEmbed : Continuous (fun ξ : RayleighHorizontalFrequency => (ξ, (0 : ℕ))) :=
    continuous_id.prodMk continuous_const
  have hOpen₁ : ∀ᶠ ξ in 𝓝 ξ₀, δ < rate (ξ, 0) := by
    have hδ' : δ < rate q₀ := by dsimp only [δ]; linarith
    have hCont : Continuous (fun ξ : RayleighHorizontalFrequency => rate (ξ, 0)) :=
      (rayleigh_continuous_growth_rate_continuous Pr Ra).comp hEmbed
    exact (hCont.continuousAt (x := ξ₀)).eventually (lt_mem_nhds hδ')
  have hOpen₂ : ∀ᶠ ξ in 𝓝 ξ₀, ‖X (ξ, 0)‖ < C := by
    have hC : ‖X q₀‖ < C := lt_add_one _
    have hCont : Continuous (fun ξ : RayleighHorizontalFrequency => ‖X (ξ, 0)‖) :=
      ((rayleigh_continuous_growing_vector_continuous Pr Ra).comp hEmbed).norm
    exact (hCont.continuousAt (x := ξ₀)).eventually (gt_mem_nhds hC)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.1 (hOpen₁.and hOpen₂)
  let B := Metric.ball ξ₀ r ×ˢ ({0} : Set ℕ)
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet.prod (measurableSet_singleton 0)
  have hVol : ν B = (volume : Measure RayleighHorizontalFrequency) (Metric.ball ξ₀ r) := by
    dsimp only [ν, B, rayleighContinuousSpectralMeasure]
    rw [Measure.prod_prod, Measure.count_singleton, mul_one]
  have hBpos : 0 < ν B := by rw [hVol]; exact Metric.measure_ball_pos volume ξ₀ hr
  have hBfin : ν B ≠ ∞ := by rw [hVol]; exact measure_ball_lt_top.ne
  let f := B.indicator X
  have hMem : MemLp f 2 ν := by
    refine (memLp_indicator_const 2 hB.nullMeasurableSet C (Or.inr hBfin)).mono
      ((rayleigh_continuous_growing_vector_continuous Pr Ra).measurable.indicator hB).aestronglyMeasurable
        (.of_forall fun q => ?_)
    by_cases hq : q ∈ B
    · have h0 : q.2 = 0 := hq.2
      simp only [f, Set.indicator_of_mem hq]
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [C]; positivity)]
      have h := (hBall hq.1).2.le
      rwa [show (q.1, 0) = q from Prod.ext rfl h0.symm] at h
    · simp [f, Set.indicator_of_notMem hq]
  let F := hMem.toLp f
  have hF := hMem.coeFn_toLp
  have hFne : F ≠ 0 := by
    intro hzero
    have hAE := Lp.eq_zero_iff_ae_eq_zero.mp hzero
    have hAE' : ∀ᵐ q ∂ν, q ∉ B := by
      filter_upwards [hAE, hF] with q hz hf hq
      have h0 : q.2 = 0 := hq.2
      have hL : δ < rate q := by
        have h := (hBall hq.1).1
        rwa [show (q.1, 0) = q from Prod.ext rfl h0.symm] at h
      have hX : X q = 0 := by simpa only [f, Set.indicator_of_mem hq, Pi.zero_apply] using hf.symm.trans hz
      have hA : 0 < rayleighContinuousA q := rayleighContinuousA_pos q
      have hFirst : Complex.ofReal (rate q + rayleighContinuousA q) = 0 :=
        congrArg (fun y : RayleighContinuousFibre => y.1 0) hX
      have hPos : 0 < rate q + rayleighContinuousA q := add_pos (hδ.trans hL) hA
      exact hPos.ne' (Complex.ofReal_eq_zero.mp hFirst)
    exact hBpos.ne' (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hAE')
  obtain ⟨U, hU, hTraj⟩ := rayleigh_continuous_spectral_evolution Pr Ra hPr.le F (Lp.memLp F)
  have hInitial : U 0 = F := by
    apply Lp.ext
    filter_upwards [hTraj 0] with q hq
    simpa only [NNReal.coe_zero, rayleigh_continuous_multiplier_zero] using hq
  refine ⟨δ, hδ, ξ₀, r, hr, F, hFne, ?_, U, hU, hInitial, hTraj, ?_⟩
  · filter_upwards [hF] with q hq hout
    have hqOut : q ∉ B := by
      intro h
      exact hout.elim (fun hn => hn h.1) (fun hn => hn h.2)
    rw [hq, show f q = 0 from Set.indicator_of_notMem hqOut X]
  · intro t
    let e := Real.exp (δ * (t : ℝ))
    have hIneq : ∀ᵐ q ∂ν, ‖(e • F) q‖ ≤ ‖U t q‖ := by
      filter_upwards [Lp.coeFn_smul e F, hF, hTraj t] with q hEq hFq hT
      rw [hEq, Pi.smul_apply, hT, hFq]
      by_cases hq : q ∈ B
      · simp only [f, Set.indicator_of_mem hq]
        rw [rayleigh_continuous_multiplier_on_growing_vector Pr Ra t hPr hRa₀]
        have h0 : q.2 = 0 := hq.2
        have hL : δ ≤ rate q := by
          have h := (hBall hq.1).1.le
          rwa [show (q.1, 0) = q from Prod.ext rfl h0.symm] at h
        have hExp : e ≤ Real.exp (rate q * (t : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hL t.coe_nonneg)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right hExp (norm_nonneg _)
      · simp [f, Set.indicator_of_notMem hq]
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), e] using
      (Lp.norm_le_norm_of_ae_le hIneq)

end Coelestis.ContinuumMechanics
