import Coelestis.Electromagnetism.SilverMuellerMaxwellCutoff

/-!
# EL-45 · Lorentz reciprocity for radiating fields under the Silver–Müller condition (proof)

Statements, setting, assumptions and what is not covered:
`CoelestisStatements/Electromagnetism/SilverMuellerPowerBalance.lean`.

**Proof sketch.** Let `S = E × H̄`. Where `ε = ε₀ · 1`, `μ = μ₀ · 1` with real constants,
`J = 0` and `ω` is real, `∇ · S = H̄ · (∇ × E) − E · (∇ × H̄) = iω (μ₀ |H|² − ε₀ |E|²)` is purely
imaginary. With the EL-64 cutoff `φ_R(x) = χ(‖x‖²/R²)` and its weight
`w_R(x) = −χ'(‖x‖²/R²) · 2/R² ≥ 0`, integration by parts gives
`∫ w_R Re(x · S) = Re ∫ φ_R ∇ · S = ∫ Re ∇ · S =: P` for every `R ≥ R₀`, a radius-independent
outgoing power. Expanding `|r|²` for `r = aE − b(H × x̂)` gives
`a² |E|² ≤ |r|² + 2ab Re(x̂ · S)`. Multiplying by `w_R ‖x‖` and integrating, the residual term is
`O(δ(R)²)` because `w_R ‖x‖ ≤ 4K/R` is supported on the shell of volume `O(R³)`, so
`a² ∫ w_R ‖x‖ |E|² ≤ M` for large `R`. The derivative of `χ` is bounded away from zero on
`[6/5, 19/5]`, and the weights at the two radii `9R/10` and `6R/5` together are at least `c/R`
on the shell `R ≤ ‖x‖ ≤ 2R`; hence `R⁻¹ ∫_{shell} ‖E‖² ≤ 2M/(c a²)`. This is the shell energy
hypothesis of EL-64.6; the local identity comes from EL-22.2 as in EL-72.

Catalogue id EL-45. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Matrix
open scoped Topology

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## The cutoff profile -/

private lemma pb_contDiff_cutoffProfile : ContDiff ℝ 1 cutoffProfile := by
  unfold cutoffProfile
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

private lemma pb_cutoffProfile_eq_one {t : ℝ} (ht : t ≤ 1) : cutoffProfile t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

private lemma pb_cutoffProfile_eq_zero {t : ℝ} (ht : 4 ≤ t) : cutoffProfile t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

private lemma pb_deriv_cutoffProfile_eq_zero {t : ℝ} (ht : t < 1 ∨ 4 < t) :
    deriv cutoffProfile t = 0 := by
  rcases ht with ht | ht
  · have : cutoffProfile =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds ht] with s hs using pb_cutoffProfile_eq_one (le_of_lt hs)
    rw [this.deriv_eq]; simp
  · have : cutoffProfile =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using pb_cutoffProfile_eq_zero (le_of_lt hs)
    rw [this.deriv_eq]; simp

private lemma pb_exists_bound_deriv_cutoffProfile :
    ∃ K, 0 ≤ K ∧ ∀ t, |deriv cutoffProfile t| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    (pb_contDiff_cutoffProfile.continuous_deriv le_rfl).continuousOn
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 1 ⟨le_rfl, by norm_num⟩)
  refine ⟨K, hK0, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (1 : ℝ) 4
  · exact hK t ht
  · rw [pb_deriv_cutoffProfile_eq_zero]
    · simpa using hK0
    · simp only [Set.mem_Icc, not_and_or, not_le] at ht; exact ht

/-- On `(0, 1)` the smooth transition is `1 / (1 + exp (1/u − 1/(1 − u)))`. -/
private lemma pb_smoothTransition_eq {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    Real.smoothTransition u = (1 + Real.exp (u⁻¹ - (1 - u)⁻¹))⁻¹ := by
  have hp : 0 < 1 - u := by linarith
  simp only [Real.smoothTransition, expNegInvGlue, not_le.2 h0, not_le.2 hp, ↓reduceIte]
  rw [Real.exp_sub, Real.exp_neg, Real.exp_neg]
  have hA := Real.exp_pos u⁻¹
  have hB := Real.exp_pos (1 - u)⁻¹
  field_simp

private lemma pb_deriv_smoothTransition_pos {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    0 < deriv Real.smoothTransition u := by
  have hp : 0 < 1 - u := by linarith
  set q : ℝ := u⁻¹ - (1 - u)⁻¹
  set q' : ℝ := -(u ^ 2)⁻¹ - -(-1 : ℝ) / (1 - u) ^ 2
  have hq : HasDerivAt (fun v : ℝ => v⁻¹ - (1 - v)⁻¹) q' u :=
    (hasDerivAt_inv h0.ne').sub (((hasDerivAt_id' u).const_sub 1).inv hp.ne')
  have hden : (1 + Real.exp q) ≠ 0 := by positivity
  have hh : HasDerivAt (fun v : ℝ => (1 + Real.exp (v⁻¹ - (1 - v)⁻¹))⁻¹)
      (-(Real.exp q * q') / (1 + Real.exp q) ^ 2) u :=
    (hq.exp.const_add 1).inv hden
  have heq : Real.smoothTransition =ᶠ[𝓝 u] fun v : ℝ => (1 + Real.exp (v⁻¹ - (1 - v)⁻¹))⁻¹ := by
    filter_upwards [Ioo_mem_nhds h0 h1] with v hv using pb_smoothTransition_eq hv.1 hv.2
  rw [(hh.congr_of_eventuallyEq heq).deriv]
  have hq'neg : q' < 0 := by
    have h2 : 0 < (u ^ 2)⁻¹ := by positivity
    have h3 : 0 < 1 / (1 - u) ^ 2 := by positivity
    have : q' = -(u ^ 2)⁻¹ - 1 / (1 - u) ^ 2 := by simp only [q']; ring
    linarith
  have : 0 < -(Real.exp q * q') := by
    have := Real.exp_pos q
    nlinarith
  positivity

private lemma pb_hasDerivAt_cutoffProfile (t : ℝ) :
    HasDerivAt cutoffProfile (deriv Real.smoothTransition ((4 - t) / 3) * (-1 / 3)) t := by
  have hST : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((4 - t) / 3))
      ((4 - t) / 3) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ => (4 - s) / 3) (-1 / 3) t := by
    simpa using ((hasDerivAt_id' t).const_sub 4).div_const 3
  exact hST.comp t hlin

private lemma pb_deriv_cutoffProfile_nonpos (t : ℝ) : deriv cutoffProfile t ≤ 0 := by
  rw [(pb_hasDerivAt_cutoffProfile t).deriv]
  have := Real.smoothTransition.monotone.deriv_nonneg (x := (4 - t) / 3)
  nlinarith

private lemma pb_deriv_cutoffProfile_neg {t : ℝ} (h1 : 1 < t) (h4 : t < 4) :
    deriv cutoffProfile t < 0 := by
  rw [(pb_hasDerivAt_cutoffProfile t).deriv]
  have := pb_deriv_smoothTransition_pos (u := (4 - t) / 3) (by linarith) (by linarith)
  nlinarith

private lemma pb_exists_neg_bound_deriv_cutoffProfile :
    ∃ c, 0 < c ∧ ∀ s ∈ Set.Icc (6 / 5 : ℝ) (19 / 5), deriv cutoffProfile s ≤ -c := by
  obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_Icc (a := (6 / 5 : ℝ)) (b := 19 / 5)).exists_isMaxOn
    (Set.nonempty_Icc.2 (by norm_num))
    (pb_contDiff_cutoffProfile.continuous_deriv le_rfl).continuousOn
  refine ⟨-deriv cutoffProfile s₀,
    neg_pos.2 (pb_deriv_cutoffProfile_neg (by linarith [hs₀.1]) (by linarith [hs₀.2])),
    fun s hs => ?_⟩
  rw [neg_neg]
  exact hmax hs

/-! ## The radial cutoff and its weight -/

private lemma pb_hasFDerivAt_radialCutoff (R : ℝ) (x : R3) :
    HasFDerivAt (radialCutoff R)
      (deriv cutoffProfile (‖x‖ ^ 2 / R ^ 2) • ((R ^ 2)⁻¹ • (2 • innerSL ℝ x))) x := by
  have h1 : HasFDerivAt (fun y : R3 => ‖y‖ ^ 2 / R ^ 2) ((R ^ 2)⁻¹ • (2 • innerSL ℝ x)) x := by
    have := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (R ^ 2)⁻¹
    convert this using 1
    funext y; simp [div_eq_inv_mul]
  have h2 : HasDerivAt cutoffProfile (deriv cutoffProfile (‖x‖ ^ 2 / R ^ 2)) (‖x‖ ^ 2 / R ^ 2) :=
    ((pb_contDiff_cutoffProfile.differentiable (by norm_num)) _).hasDerivAt
  exact h2.comp_hasFDerivAt x h1

private lemma pb_fderiv_radialCutoff_single (R : ℝ) (x : R3) (i : Fin 3) :
    fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) =
      deriv cutoffProfile (‖x‖ ^ 2 / R ^ 2) * (2 * x i / R ^ 2) := by
  rw [(pb_hasFDerivAt_radialCutoff R x).fderiv]
  simp only [_root_.smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right, smul_eq_mul]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, one_mul, conj_trivial]
  ring

/-- The nonnegative cutoff weight `w_R(x) = −χ'(‖x‖²/R²) · 2/R²`, so that
`∇φ_R(x) = −w_R(x) x`. -/
private noncomputable def pbWeight (R : ℝ) (x : R3) : ℝ :=
  -deriv cutoffProfile (‖x‖ ^ 2 / R ^ 2) * (2 / R ^ 2)

private lemma pbWeight_nonneg (R : ℝ) (x : R3) : 0 ≤ pbWeight R x := by
  unfold pbWeight
  have := pb_deriv_cutoffProfile_nonpos (‖x‖ ^ 2 / R ^ 2)
  have : 0 ≤ 2 / R ^ 2 := by positivity
  nlinarith

private lemma pbWeight_continuous (R : ℝ) : Continuous (pbWeight R) := by
  unfold pbWeight
  have hd := pb_contDiff_cutoffProfile.continuous_deriv le_rfl
  fun_prop

private lemma pbWeight_eq_zero_of_not_mem {R : ℝ} (hR : 0 < R) {x : R3}
    (hx : x ∉ radialShell R) : pbWeight R x = 0 := by
  unfold pbWeight
  rw [pb_deriv_cutoffProfile_eq_zero]
  · simp
  · simp only [radialShell, Set.mem_ofPred_eq, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · left; rw [div_lt_one (by positivity)]
      exact pow_lt_pow_left₀ hx (norm_nonneg _) (by norm_num)
    · right; rw [lt_div_iff₀ (by positivity)]; nlinarith

private lemma pbWeight_norm_le {R K : ℝ} (hR : 0 < R) (hK : ∀ t, |deriv cutoffProfile t| ≤ K)
    {x : R3} (hx : x ∈ radialShell R) : pbWeight R x * ‖x‖ ≤ 4 * K / R := by
  unfold pbWeight
  have h1 := hK (‖x‖ ^ 2 / R ^ 2)
  have h2 : -deriv cutoffProfile (‖x‖ ^ 2 / R ^ 2) ≤ K := by
    have := neg_abs_le (deriv cutoffProfile (‖x‖ ^ 2 / R ^ 2)); linarith
  have h3 : ‖x‖ ≤ 2 * R := hx.2
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0)
  calc -deriv cutoffProfile (‖x‖ ^ 2 / R ^ 2) * (2 / R ^ 2) * ‖x‖
      ≤ K * (2 / R ^ 2) * (2 * R) := by
        have := pb_deriv_cutoffProfile_nonpos (‖x‖ ^ 2 / R ^ 2)
        gcongr
    _ = 4 * K / R := by field_simp; ring

private lemma pbWeight_lower {c R R' : ℝ} (hc : 0 < c) (hR : 0 < R) (hR' : 0 < R')
    (hR'le : R' ≤ 6 / 5 * R)
    (hcb : ∀ s ∈ Set.Icc (6 / 5 : ℝ) (19 / 5), deriv cutoffProfile s ≤ -c)
    {x : R3} (hxR : R ≤ ‖x‖) (hs : ‖x‖ ^ 2 / R' ^ 2 ∈ Set.Icc (6 / 5 : ℝ) (19 / 5)) :
    c / R ≤ pbWeight R' x * ‖x‖ := by
  unfold pbWeight
  have h1 := hcb _ hs
  have hR'2 : R' ^ 2 ≤ 36 / 25 * R ^ 2 := by nlinarith
  have h2 : 1 / R ^ 2 ≤ 2 / R' ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  calc c / R = c * (1 / R ^ 2) * R := by field_simp
    _ ≤ c * (2 / R' ^ 2) * ‖x‖ := by gcongr
    _ ≤ -deriv cutoffProfile (‖x‖ ^ 2 / R' ^ 2) * (2 / R' ^ 2) * ‖x‖ := by gcongr; linarith

private lemma pbWeight_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (fun x => pbWeight R x * ‖x‖) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) (2 * R)) (fun x hx => ?_)
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  rw [pbWeight_eq_zero_of_not_mem hR (fun h => by linarith [h.2]), zero_mul]

/-! ## Pointwise algebra -/

private lemma pb_sum_coord_mul_eq (x : R3) (v : Fin 3 → ℂ) :
    ∑ i, ((x i : ℝ) : ℂ) * v i = (‖x‖ : ℂ) * (radialUnitC x ⬝ᵥ v) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
    simp only [dotProduct, radialUnitC, Finset.mul_sum, Complex.ofReal_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp

/-- Expansion of the squared residual: `|a e − b (h × n)|² = a²|e|² + b²|h × n|² −
2ab Re n · (e × h̄)` for real `a`, `b` and a real vector `n`. -/
private lemma pb_residual_expand (a b : ℝ) (n : Fin 3 → ℝ) (e h : Fin 3 → ℂ) :
    ∑ j, Complex.normSq (((a : ℂ) • e - (b : ℂ) • (h ⨯₃ fun i => (n i : ℂ))) j) =
      a ^ 2 * ∑ j, Complex.normSq (e j) +
        b ^ 2 * ∑ j, Complex.normSq ((h ⨯₃ fun i => (n i : ℂ)) j) -
        2 * a * b * ((fun i => (n i : ℂ)) ⬝ᵥ (e ⨯₃ star h)).re := by
  simp only [Fin.sum_univ_three, cross_apply, dotProduct, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.star_apply, Fin.isValue, cons_val_zero, cons_val_one, cons_val_two,
    Nat.succ_eq_add_one, Nat.reduceAdd, head_cons, tail_cons, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma pb_norm_sq_le_sum (v : Fin 3 → ℂ) : ‖v‖ ^ 2 ≤ ∑ j, Complex.normSq (v j) := by
  have hs : 0 ≤ ∑ j, Complex.normSq (v j) :=
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hle : ‖v‖ ≤ Real.sqrt (∑ j, Complex.normSq (v j)) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    rw [← Real.sqrt_sq (norm_nonneg (v j)), ← Complex.normSq_eq_norm_sq]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (v i)) (Finset.mem_univ j))
  calc ‖v‖ ^ 2 ≤ Real.sqrt (∑ j, Complex.normSq (v j)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = _ := Real.sq_sqrt hs

private lemma pb_sum_le_norm_sq (v : Fin 3 → ℂ) : ∑ j, Complex.normSq (v j) ≤ 3 * ‖v‖ ^ 2 := by
  have h : ∀ j, Complex.normSq (v j) ≤ ‖v‖ ^ 2 := fun j => by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
  rw [Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

/-! ## The complex Poynting vector in the lossless exterior -/

private lemma pb_contDiff_star {H : R3 → Fin 3 → ℂ} (hH : ContDiff ℝ 1 H) :
    ContDiff ℝ 1 (fun y => star (H y)) := by
  refine contDiff_pi.2 fun j => ?_
  have : (fun y => star (H y) j) = fun y => Complex.conjCLE (H y j) := by
    funext y; simp
  rw [this]
  exact Complex.conjCLE.contDiff.comp (contDiff_pi.1 hH j)

private lemma pb_contDiff_cross {A B : R3 → Fin 3 → ℂ} (hA : ContDiff ℝ 1 A)
    (hB : ContDiff ℝ 1 B) : ContDiff ℝ 1 (fun y => A y ⨯₃ B y) := by
  have hA' : ∀ i, ContDiff ℝ 1 (fun y => A y i) := fun i => contDiff_pi.1 hA i
  have hB' : ∀ i, ContDiff ℝ 1 (fun y => B y i) := fun i => contDiff_pi.1 hB i
  have hA0 := hA' 0; have hA1 := hA' 1; have hA2 := hA' 2
  have hB0 := hB' 0; have hB1 := hB' 1; have hB2 := hB' 2
  refine contDiff_pi.2 fun j => ?_
  fin_cases j <;> simp only [cross_apply] <;> simp <;> fun_prop

private lemma pb_phasorPartial_star {H : R3 → Fin 3 → ℂ} (hH : ContDiff ℝ 1 H) (i j : Fin 3)
    (x : R3) : phasorPartial (fun y => star (H y)) i j x = star (phasorPartial H i j x) := by
  have hd : DifferentiableAt ℝ (fun y => H y j) x :=
    ((contDiff_pi.1 hH j).differentiable (by norm_num)) x
  have hc : HasFDerivAt (fun y => Complex.conjCLE (H y j))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (fun y => H y j) x)) x :=
    Complex.conjCLE.hasFDerivAt.comp x hd.hasFDerivAt
  have : (fun y => star (H y) j) = fun y => Complex.conjCLE (H y j) := by
    funext y; simp
  simp only [phasorPartial]
  rw [this, hc.fderiv]
  simp

private lemma pb_phasorCurl_star {H : R3 → Fin 3 → ℂ} (hH : ContDiff ℝ 1 H) (x : R3) :
    phasorCurl (fun y => star (H y)) x = star (phasorCurl H x) := by
  funext k
  fin_cases k <;>
    simp [phasorCurl, pb_phasorPartial_star hH]

private lemma pb_cutoffDiv_eq_phasorDiv (F : R3 → Fin 3 → ℂ) (x : R3) :
    cutoffDiv F x = phasorDiv F x := by
  simp only [cutoffDiv, Fin.sum_univ_three, cutoffPartial, phasorDiv, phasorPartial]

/-- In the lossless source-free exterior the divergence of `E × H̄` is purely imaginary. -/
private lemma pb_re_div_poynting_eq_zero (ω ε₀ μ₀ : ℝ) {E H : R3 → Fin 3 → ℂ}
    (hE : ContDiff ℝ 1 E) (hH : ContDiff ℝ 1 H) {x : R3}
    (hFaraday : phasorCurl E x = (Complex.I * ω) • ((μ₀ : ℂ) • H x))
    (hAmpere : phasorCurl H x = -(Complex.I * ω) • ((ε₀ : ℂ) • E x)) :
    (cutoffDiv (fun y => E y ⨯₃ star (H y)) x).re = 0 := by
  rw [pb_cutoffDiv_eq_phasorDiv, phasorDiv_cross E (fun y => star (H y))
      ((hE.differentiable (by norm_num)) x) (((pb_contDiff_star hH).differentiable (by norm_num)) x),
    pb_phasorCurl_star hH, hFaraday, hAmpere]
  simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, Pi.star_apply,
    smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  ring

/-! ## Power balance with the cutoff weight -/

private lemma pb_integrable_flux {R : ℝ} (hR : 0 < R) {S : R3 → Fin 3 → ℂ}
    (hS : ContDiff ℝ 1 S) :
    Integrable (fun x => ((pbWeight R x : ℝ) : ℂ) * ∑ i, ((x i : ℝ) : ℂ) * S x i) := by
  have hφ := contDiff_radialCutoff R
  have hφs := hasCompactSupport_radialCutoff hR
  have hφ'c : ∀ v : R3, Continuous (fun x => fderiv ℝ (radialCutoff R) x v) := fun v =>
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hSi : ∀ i, Continuous (fun y => S y i) := fun i => (contDiff_pi.1 hS i).continuous
  have heq : (fun x => ((pbWeight R x : ℝ) : ℂ) * ∑ i, ((x i : ℝ) : ℂ) * S x i) =
      fun x => -∑ i, fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) • S x i := by
    funext x
    simp only [pb_fderiv_radialCutoff_single, Complex.real_smul, pbWeight, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [heq]
  refine (integrable_finsetSum _ fun i _ => ?_).neg
  exact ((hφ'c _).smul (hSi i)).integrable_of_hasCompactSupport
    ((hφs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).smul_right)

/-- The cutoff-weighted outgoing power is independent of the radius once the cutoff covers
the region where the medium is not vacuum. -/
private lemma pb_power_balance (ω ε₀ μ₀ R₀ : ℝ) {E H : R3 → Fin 3 → ℂ}
    (hE : ContDiff ℝ 1 E) (hH : ContDiff ℝ 1 H)
    (hFaraday : ∀ x, R₀ ≤ ‖x‖ → phasorCurl E x = (Complex.I * ω) • ((μ₀ : ℂ) • H x))
    (hAmpere : ∀ x, R₀ ≤ ‖x‖ → phasorCurl H x = -(Complex.I * ω) • ((ε₀ : ℂ) • E x))
    {R : ℝ} (hR : 0 < R) (hRR₀ : R₀ ≤ R) :
    ∫ x, pbWeight R x * (∑ i, ((x i : ℝ) : ℂ) * (E x ⨯₃ star (H x)) i).re =
      ∫ x, (cutoffDiv (fun y => E y ⨯₃ star (H y)) x).re := by
  set S : R3 → Fin 3 → ℂ := fun y => E y ⨯₃ star (H y) with hSdef
  have hS : ContDiff ℝ 1 S := pb_contDiff_cross hE (pb_contDiff_star hH)
  have hφ := contDiff_radialCutoff R
  have hφs := hasCompactSupport_radialCutoff hR
  have hdivc : Continuous (cutoffDiv S) := by
    have : ∀ i, Continuous (fun x => cutoffPartial S i i x) := fun i =>
      ((contDiff_pi.1 hS i).continuous_fderiv (by norm_num)).clm_apply continuous_const
    unfold cutoffDiv
    exact continuous_finsetSum _ fun i _ => this i
  have hInt1 : Integrable (fun x => radialCutoff R x • cutoffDiv S x) :=
    (hφ.continuous.smul hdivc).integrable_of_hasCompactSupport hφs.smul_right
  have hIBP : ∫ x, radialCutoff R x • cutoffDiv S x =
      ∫ x, ((pbWeight R x : ℝ) : ℂ) * ∑ i, ((x i : ℝ) : ℂ) * S x i := by
    rw [integral_radialCutoff_mul_div hR S hS, ← integral_neg]
    congr 1
    funext x
    simp only [pb_fderiv_radialCutoff_single, Complex.real_smul, pbWeight, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  have hre1 := integral_re hInt1
  have hre2 := integral_re (pb_integrable_flux hR hS)
  simp only [RCLike.re_to_complex] at hre1 hre2
  have hpt : (fun x => (radialCutoff R x • cutoffDiv S x).re) = fun x => (cutoffDiv S x).re := by
    funext x
    rw [Complex.real_smul, Complex.re_ofReal_mul]
    by_cases hx : ‖x‖ ≤ R
    · rw [radialCutoff_eq_one hR hx, one_mul]
    · rw [pb_re_div_poynting_eq_zero ω ε₀ μ₀ hE hH (hFaraday x (by linarith))
        (hAmpere x (by linarith)), mul_zero]
  have hpt2 : (fun x => (((pbWeight R x : ℝ) : ℂ) * ∑ i, ((x i : ℝ) : ℂ) * S x i).re) =
      fun x => pbWeight R x * (∑ i, ((x i : ℝ) : ℂ) * S x i).re := by
    funext x; rw [Complex.re_ofReal_mul]
  rw [hpt] at hre1
  rw [hpt2] at hre2
  rw [hre2, hre1, hIBP]

/-! ## The shell energy bound -/

/-- For one radius `R`: the weighted electric energy is bounded by the residual on the shell
and the radius-independent outgoing power. -/
private lemma pb_weighted_energy_le (ω a b ε₀ μ₀ R₀ K V : ℝ) (ha : 0 < a) (hb : 0 < b)
    {E H : R3 → Fin 3 → ℂ} (hE : ContDiff ℝ 1 E) (hH : ContDiff ℝ 1 H)
    (hFaraday : ∀ x, R₀ ≤ ‖x‖ → phasorCurl E x = (Complex.I * ω) • ((μ₀ : ℂ) • H x))
    (hAmpere : ∀ x, R₀ ≤ ‖x‖ → phasorCurl H x = -(Complex.I * ω) • ((ε₀ : ℂ) • E x))
    (hK0 : 0 ≤ K) (hK : ∀ t, |deriv cutoffProfile t| ≤ K)
    (hV : V = (volume : Measure R3).real (Metric.ball 0 1))
    {R d : ℝ} (hR : 0 < R) (hRR₀ : R₀ ≤ R) (hd : d ^ 2 ≤ 1)
    (hSM : ∀ x ∈ radialShell R, ‖silverMuellerResidual (a : ℂ) (b : ℂ) E H x‖ ≤ d / R) :
    a ^ 2 * ∫ x, pbWeight R x * ‖x‖ * ∑ j, Complex.normSq (E x j) ≤
      96 * K * V + 2 * a * b * |∫ x, (cutoffDiv (fun y => E y ⨯₃ star (H y)) x).re| := by
  set P := ∫ x, (cutoffDiv (fun y => E y ⨯₃ star (H y)) x).re
  set Sx : R3 → ℂ := fun x => ∑ i, ((x i : ℝ) : ℂ) * (E x ⨯₃ star (H x)) i
  set c₀ : ℝ := 3 * (4 * K / R) * (d / R) ^ 2
  have hfc : Continuous (fun x => ∑ j, Complex.normSq (E x j)) := by
    have : ∀ j, Continuous (fun x => E x j) := fun j => (contDiff_pi.1 hE j).continuous
    exact continuous_finsetSum _ fun j _ => Complex.continuous_normSq.comp (this j)
  -- pointwise inequality
  have hpt : ∀ x, a ^ 2 * (pbWeight R x * ‖x‖ * ∑ j, Complex.normSq (E x j)) ≤
      (radialShell R).indicator (fun _ => c₀) x + 2 * a * b * (pbWeight R x * (Sx x).re) := by
    intro x
    by_cases hx : x ∈ radialShell R
    · rw [Set.indicator_of_mem hx]
      have hx0 : x ≠ 0 := by
        intro h; have h1 := hx.1; rw [h, norm_zero] at h1; linarith
      have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      set n : Fin 3 → ℝ := fun i => x i / ‖x‖
      have hnC : (fun i => (n i : ℂ)) = radialUnitC x := rfl
      have hexp := pb_residual_expand a b n (E x) (H x)
      rw [hnC] at hexp
      have hres : (a : ℂ) • E x - (b : ℂ) • (H x ⨯₃ radialUnitC x) =
          silverMuellerResidual (a : ℂ) (b : ℂ) E H x := rfl
      rw [hres] at hexp
      have hcross : 0 ≤ b ^ 2 * ∑ j, Complex.normSq ((H x ⨯₃ radialUnitC x) j) :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
      have hSxeq : (Sx x).re = ‖x‖ * (radialUnitC x ⬝ᵥ (E x ⨯₃ star (H x))).re := by
        simp only [Sx]
        rw [pb_sum_coord_mul_eq, Complex.re_ofReal_mul]
      have hr3 := pb_sum_le_norm_sq (silverMuellerResidual (a : ℂ) (b : ℂ) E H x)
      have hrsq : ‖silverMuellerResidual (a : ℂ) (b : ℂ) E H x‖ ^ 2 ≤ (d / R) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hSM x hx) 2
      have hW0 := pbWeight_nonneg R x
      have hWle := pbWeight_norm_le hR hK hx
      have hWn : 0 ≤ pbWeight R x * ‖x‖ := mul_nonneg hW0 hxn.le
      -- a² f ≤ Σ|r|² + 2ab Re(x̂·S)
      have hbase : a ^ 2 * ∑ j, Complex.normSq (E x j) ≤
          ∑ j, Complex.normSq (silverMuellerResidual (a : ℂ) (b : ℂ) E H x j) +
            2 * a * b * (radialUnitC x ⬝ᵥ (E x ⨯₃ star (H x))).re := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hbase hWn
      have hr' : pbWeight R x * ‖x‖ *
          ∑ j, Complex.normSq (silverMuellerResidual (a : ℂ) (b : ℂ) E H x j) ≤ c₀ := by
        have hsum_nn : 0 ≤ ∑ j, Complex.normSq (silverMuellerResidual (a : ℂ) (b : ℂ) E H x j) :=
          Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
        calc pbWeight R x * ‖x‖ *
              ∑ j, Complex.normSq (silverMuellerResidual (a : ℂ) (b : ℂ) E H x j)
            ≤ (4 * K / R) * (3 * (d / R) ^ 2) := by
              apply mul_le_mul hWle (by linarith) hsum_nn (by positivity)
          _ = c₀ := by simp only [c₀]; ring
      rw [hSxeq]
      calc a ^ 2 * (pbWeight R x * ‖x‖ * ∑ j, Complex.normSq (E x j))
          = pbWeight R x * ‖x‖ * (a ^ 2 * ∑ j, Complex.normSq (E x j)) := by ring
        _ ≤ pbWeight R x * ‖x‖ *
            (∑ j, Complex.normSq (silverMuellerResidual (a : ℂ) (b : ℂ) E H x j) +
              2 * a * b * (radialUnitC x ⬝ᵥ (E x ⨯₃ star (H x))).re) := hmul
        _ = pbWeight R x * ‖x‖ *
              ∑ j, Complex.normSq (silverMuellerResidual (a : ℂ) (b : ℂ) E H x j) +
            2 * a * b * (pbWeight R x * (‖x‖ * (radialUnitC x ⬝ᵥ (E x ⨯₃ star (H x))).re)) := by
          ring
        _ ≤ c₀ + 2 * a * b *
            (pbWeight R x * (‖x‖ * (radialUnitC x ⬝ᵥ (E x ⨯₃ star (H x))).re)) := by
          linarith [hr']
    · rw [Set.indicator_of_notMem hx, pbWeight_eq_zero_of_not_mem hR hx]
      simp
  -- integrate
  have hW_int : Integrable (fun x => pbWeight R x * ‖x‖ * ∑ j, Complex.normSq (E x j)) :=
    (((pbWeight_continuous R).mul continuous_norm).mul hfc).integrable_of_hasCompactSupport
      (pbWeight_hasCompactSupport hR).mul_right
  have hsub : radialShell R ⊆ Metric.closedBall (0 : R3) (2 * R) :=
    fun x hx => mem_closedBall_zero_iff.2 hx.2
  have hfin : (volume : Measure R3) (radialShell R) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
  have hind_int : Integrable ((radialShell R).indicator (fun _ : R3 => c₀)) :=
    (integrableOn_const (C := c₀) hfin.ne).integrable_indicator (measurableSet_radialShell R)
  have hflux_int : Integrable (fun x => pbWeight R x * (Sx x).re) := by
    have := (pb_integrable_flux (S := fun y => E y ⨯₃ star (H y)) hR ?_).re
    · refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [Sx, RCLike.re_to_complex, Complex.re_ofReal_mul]
    · exact pb_contDiff_cross hE (pb_contDiff_star hH)
  have hRHS : Integrable (fun x => (radialShell R).indicator (fun _ => c₀) x +
      2 * a * b * (pbWeight R x * (Sx x).re)) := hind_int.add (hflux_int.const_mul (2 * a * b))
  have hmono := integral_mono (hW_int.const_mul (a ^ 2)) hRHS hpt
  rw [integral_const_mul, integral_add hind_int (hflux_int.const_mul _), integral_const_mul,
    integral_indicator_const _ (measurableSet_radialShell R)] at hmono
  have hPB : ∫ x, pbWeight R x * (Sx x).re = P :=
    pb_power_balance ω ε₀ μ₀ R₀ hE hH hFaraday hAmpere hR hRR₀
  rw [hPB] at hmono
  have hvol : (volume : Measure R3).real (radialShell R) ≤ (2 * R) ^ 3 * V := by
    calc (volume : Measure R3).real (radialShell R)
        ≤ (volume : Measure R3).real (Metric.closedBall (0 : R3) (2 * R)) :=
          measureReal_mono hsub measure_closedBall_lt_top.ne
      _ = (2 * R) ^ 3 * V := by
          rw [hV, Measure.addHaar_real_closedBall _ _ (by positivity), finrank_euclideanSpace_fin]
  have hV0 : 0 ≤ V := by rw [hV]; exact measureReal_nonneg
  have hc₀ : (volume : Measure R3).real (radialShell R) • c₀ ≤ 96 * K * V := by
    rw [smul_eq_mul]
    have hc0n : 0 ≤ c₀ := by positivity
    calc (volume : Measure R3).real (radialShell R) * c₀ ≤ (2 * R) ^ 3 * V * c₀ :=
          mul_le_mul_of_nonneg_right hvol hc0n
      _ = 96 * K * V * d ^ 2 := by simp only [c₀]; field_simp; ring
      _ ≤ 96 * K * V := by
          have : 0 ≤ 96 * K * V := by positivity
          nlinarith
  have hP : 2 * a * b * P ≤ 2 * a * b * |P| :=
    mul_le_mul_of_nonneg_left (le_abs_self P) (by positivity)
  linarith

theorem silverMueller_shell_energy_of_vacuum_exterior
    (ω a b ε₀ μ₀ R₀ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (E H : R3 → Fin 3 → ℂ) (hE : ContDiff ℝ 1 E) (hH : ContDiff ℝ 1 H)
    (hFaraday : ∀ x, R₀ ≤ ‖x‖ → phasorCurl E x = (Complex.I * ω) • ((μ₀ : ℂ) • H x))
    (hAmpere : ∀ x, R₀ ≤ ‖x‖ → phasorCurl H x = -(Complex.I * ω) • ((ε₀ : ℂ) • E x))
    (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hRadiation : ∀ᶠ R in atTop, ∀ x ∈ radialShell R,
      ‖silverMuellerResidual (a : ℂ) (b : ℂ) E H x‖ ≤ δ R / R) :
    ∃ C : ℝ, ∀ᶠ R in atTop, R⁻¹ * ∫ x in radialShell R, ‖E x‖ ^ 2 ≤ C := by
  obtain ⟨K, hK0, hK⟩ := pb_exists_bound_deriv_cutoffProfile
  obtain ⟨c, hc, hcb⟩ := pb_exists_neg_bound_deriv_cutoffProfile
  set V : ℝ := (volume : Measure R3).real (Metric.ball 0 1) with hV
  set P := ∫ x, (cutoffDiv (fun y => E y ⨯₃ star (H y)) x).re
  set M : ℝ := 96 * K * V + 2 * a * b * |P|
  set f : R3 → ℝ := fun x => ∑ j, Complex.normSq (E x j)
  have hδsq : ∀ᶠ R in atTop, δ R ^ 2 ≤ 1 := by
    have h := (hδ.pow 2)
    rw [zero_pow two_ne_zero] at h
    exact h.eventually (ge_mem_nhds (by norm_num))
  -- the bound at one radius
  have hOne : ∀ᶠ R' in atTop, a ^ 2 * ∫ x, pbWeight R' x * ‖x‖ * f x ≤ M := by
    filter_upwards [hRadiation, hδsq, eventually_ge_atTop (max R₀ 1)] with R' hSM hd hR'
    exact pb_weighted_energy_le ω a b ε₀ μ₀ R₀ K V ha hb hE hH hFaraday hAmpere hK0 hK hV
      (lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hR'))
      (le_trans (le_max_left _ _) hR') hd hSM
  have hA : ∀ᶠ R in atTop, a ^ 2 * ∫ x, pbWeight (9 / 10 * R) x * ‖x‖ * f x ≤ M :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 9 / 10)).eventually hOne
  have hB : ∀ᶠ R in atTop, a ^ 2 * ∫ x, pbWeight (6 / 5 * R) x * ‖x‖ * f x ≤ M :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 6 / 5)).eventually hOne
  refine ⟨2 * M / (c * a ^ 2), ?_⟩
  filter_upwards [hA, hB, eventually_gt_atTop (0 : ℝ)] with R hAR hBR hR
  have hfc : Continuous f := by
    have : ∀ j, Continuous (fun x => E x j) := fun j => (contDiff_pi.1 hE j).continuous
    exact continuous_finsetSum _ fun j _ => Complex.continuous_normSq.comp (this j)
  have hf0 : ∀ x, 0 ≤ f x := fun x => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hWint : ∀ R' : ℝ, 0 < R' → Integrable (fun x => pbWeight R' x * ‖x‖ * f x) := fun R' hR' =>
    (((pbWeight_continuous R').mul continuous_norm).mul hfc).integrable_of_hasCompactSupport
      (pbWeight_hasCompactSupport hR').mul_right
  have hRA : 0 < 9 / 10 * R := by positivity
  have hRB : 0 < 6 / 5 * R := by positivity
  -- pointwise covering of the shell by the two weights
  have hcover : ∀ x, (radialShell R).indicator f x ≤
      (R / c) * (pbWeight (9 / 10 * R) x * ‖x‖ * f x + pbWeight (6 / 5 * R) x * ‖x‖ * f x) := by
    intro x
    have hWA := mul_nonneg (pbWeight_nonneg (9 / 10 * R) x) (norm_nonneg x)
    have hWB := mul_nonneg (pbWeight_nonneg (6 / 5 * R) x) (norm_nonneg x)
    by_cases hx : x ∈ radialShell R
    · rw [Set.indicator_of_mem hx]
      have hx1 : R ≤ ‖x‖ := hx.1
      have hx2 : ‖x‖ ≤ 2 * R := hx.2
      have hlow : c / R ≤ pbWeight (9 / 10 * R) x * ‖x‖ + pbWeight (6 / 5 * R) x * ‖x‖ := by
        by_cases hcase : ‖x‖ ≤ 17 / 10 * R
        · have hs : ‖x‖ ^ 2 / (9 / 10 * R) ^ 2 ∈ Set.Icc (6 / 5 : ℝ) (19 / 5) := by
            constructor
            · rw [le_div_iff₀ (by positivity)]; nlinarith
            · rw [div_le_iff₀ (by positivity)]; nlinarith
          have := pbWeight_lower hc hR hRA (by linarith) hcb hx1 hs
          linarith
        · push Not at hcase
          have hs : ‖x‖ ^ 2 / (6 / 5 * R) ^ 2 ∈ Set.Icc (6 / 5 : ℝ) (19 / 5) := by
            constructor
            · rw [le_div_iff₀ (by positivity)]; nlinarith
            · rw [div_le_iff₀ (by positivity)]; nlinarith
          have := pbWeight_lower hc hR hRB le_rfl hcb hx1 hs
          linarith
      have hfx := hf0 x
      have hone : R / c * (c / R) = 1 := by field_simp
      calc f x = R / c * (c / R) * f x := by rw [hone, one_mul]
        _ ≤ R / c * (pbWeight (9 / 10 * R) x * ‖x‖ + pbWeight (6 / 5 * R) x * ‖x‖) * f x := by
            gcongr
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hx]
      have := hf0 x
      positivity
  have hshell_int : IntegrableOn f (radialShell R) :=
    hfc.continuousOn.integrableOn_compact (isCompact_radialShell R)
  have hE2_int : IntegrableOn (fun x => ‖E x‖ ^ 2) (radialShell R) :=
    ((contDiff_pi.2 fun j => contDiff_pi.1 hE j).continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_radialShell R)
  have h1 : ∫ x in radialShell R, ‖E x‖ ^ 2 ≤ ∫ x in radialShell R, f x :=
    setIntegral_mono_on hE2_int hshell_int (measurableSet_radialShell R)
      fun x _ => pb_norm_sq_le_sum (E x)
  have h2 : ∫ x in radialShell R, f x ≤
      (R / c) * ((∫ x, pbWeight (9 / 10 * R) x * ‖x‖ * f x) +
        ∫ x, pbWeight (6 / 5 * R) x * ‖x‖ * f x) := by
    rw [← integral_indicator (measurableSet_radialShell R),
      ← integral_add (hWint _ hRA) (hWint _ hRB), ← integral_const_mul]
    exact integral_mono (hshell_int.integrable_indicator (measurableSet_radialShell R))
      (((hWint _ hRA).add (hWint _ hRB)).const_mul _) hcover
  have ha2 : 0 < a ^ 2 := by positivity
  have hAR' : ∫ x, pbWeight (9 / 10 * R) x * ‖x‖ * f x ≤ M / a ^ 2 := by
    rw [le_div_iff₀ ha2]; linarith
  have hBR' : ∫ x, pbWeight (6 / 5 * R) x * ‖x‖ * f x ≤ M / a ^ 2 := by
    rw [le_div_iff₀ ha2]; linarith
  have hRc : 0 ≤ R / c := by positivity
  calc R⁻¹ * ∫ x in radialShell R, ‖E x‖ ^ 2
      ≤ R⁻¹ * ((R / c) * (M / a ^ 2 + M / a ^ 2)) := by
        gcongr
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (add_le_add hAR' hBR') hRc))
    _ = 2 * M / (c * a ^ 2) := by field_simp; ring

/-! ## Reciprocity -/

private lemma pb_exists_support_radius {J : R3 → Fin 3 → ℂ} (hJ : HasCompactSupport J) :
    ∃ r : ℝ, ∀ x : R3, r < ‖x‖ → J x = 0 := by
  obtain ⟨r, hr⟩ := hJ.isCompact.isBounded.subset_closedBall 0
  refine ⟨r, fun x hx => image_eq_zero_of_notMem_tsupport fun hmem => ?_⟩
  have := hr hmem
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

theorem lorentz_reciprocity_silver_mueller_vacuum_exterior
    (ω a b ε₀ μ₀ R₀ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ε μ : R3 → Matrix (Fin 3) (Fin 3) ℂ)
    (E₁ H₁ J₁ E₂ H₂ J₂ : R3 → Fin 3 → ℂ)
    (hε : ∀ x, (ε x)ᵀ = ε x) (hμ : ∀ x, (μ x)ᵀ = μ x)
    (hVacuum : ∀ x, R₀ ≤ ‖x‖ → ε x = (ε₀ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
      μ x = (μ₀ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
    (hE₁ : ContDiff ℝ 1 E₁) (hH₁ : ContDiff ℝ 1 H₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hH₂ : ContDiff ℝ 1 H₂)
    (hJ₁ : HasCompactSupport J₁) (hJ₂ : HasCompactSupport J₂)
    (hFaraday₁ : ∀ x, phasorCurl E₁ x = (Complex.I * ω) • (μ x *ᵥ H₁ x))
    (hAmpere₁ : ∀ x, phasorCurl H₁ x = -(Complex.I * ω) • (ε x *ᵥ E₁ x) + J₁ x)
    (hFaraday₂ : ∀ x, phasorCurl E₂ x = (Complex.I * ω) • (μ x *ᵥ H₂ x))
    (hAmpere₂ : ∀ x, phasorCurl H₂ x = -(Complex.I * ω) • (ε x *ᵥ E₂ x) + J₂ x)
    (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hRadiation : ∀ᶠ R in atTop, ∀ x ∈ radialShell R,
      ‖silverMuellerResidual (a : ℂ) (b : ℂ) E₁ H₁ x‖ ≤ δ R / R ∧
      ‖silverMuellerResidual (a : ℂ) (b : ℂ) E₂ H₂ x‖ ≤ δ R / R) :
    ∫ x, (E₁ x ⬝ᵥ J₂ x - E₂ x ⬝ᵥ J₁ x) = 0 := by
  have hLocal (x : R3) :
      cutoffDiv (reciprocityFluxSM E₁ H₁ E₂ H₂) x = E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x := by
    simpa only [cutoffDiv, Fin.sum_univ_three, cutoffPartial, phasorDiv, phasorPartial,
      reciprocityFluxSM, reciprocityFlux] using
      (lorentz_reciprocity_local ω ε μ E₁ H₁ J₁ E₂ H₂ J₂ x (hε x) (hμ x)
        (hE₁.differentiable (by norm_num) x) (hH₁.differentiable (by norm_num) x)
        (hE₂.differentiable (by norm_num) x) (hH₂.differentiable (by norm_num) x)
        (hFaraday₁ x) (hAmpere₁ x) (hFaraday₂ x) (hAmpere₂ x))
  obtain ⟨r₁, hr₁⟩ := pb_exists_support_radius hJ₁
  obtain ⟨r₂, hr₂⟩ := pb_exists_support_radius hJ₂
  set R₁ : ℝ := max R₀ (max r₁ r₂ + 1)
  have hext : ∀ x : R3, R₁ ≤ ‖x‖ →
      R₀ ≤ ‖x‖ ∧ J₁ x = 0 ∧ J₂ x = 0 := by
    intro x hx
    have h0 : R₀ ≤ ‖x‖ := le_trans (le_max_left _ _) hx
    have h1 : max r₁ r₂ + 1 ≤ ‖x‖ := le_trans (le_max_right _ _) hx
    exact ⟨h0, hr₁ x (by linarith [le_max_left r₁ r₂]),
      hr₂ x (by linarith [le_max_right r₁ r₂])⟩
  have hFar (E H : R3 → Fin 3 → ℂ)
      (hF : ∀ x, phasorCurl E x = (Complex.I * ω) • (μ x *ᵥ H x)) :
      ∀ x, R₁ ≤ ‖x‖ → phasorCurl E x = (Complex.I * ω) • ((μ₀ : ℂ) • H x) := by
    intro x hx
    rw [hF x, (hVacuum x (hext x hx).1).2, smul_mulVec, one_mulVec]
  have hAmp (E H J : R3 → Fin 3 → ℂ)
      (hA : ∀ x, phasorCurl H x = -(Complex.I * ω) • (ε x *ᵥ E x) + J x)
      (hJ0 : ∀ x, R₁ ≤ ‖x‖ → J x = 0) :
      ∀ x, R₁ ≤ ‖x‖ → phasorCurl H x = -(Complex.I * ω) • ((ε₀ : ℂ) • E x) := by
    intro x hx
    rw [hA x, (hVacuum x (hext x hx).1).1, smul_mulVec, one_mulVec, hJ0 x hx, add_zero]
  obtain ⟨C₁, hC₁⟩ := silverMueller_shell_energy_of_vacuum_exterior ω a b ε₀ μ₀ R₁ ha hb
    E₁ H₁ hE₁ hH₁ (hFar E₁ H₁ hFaraday₁)
    (hAmp E₁ H₁ J₁ hAmpere₁ fun x hx => (hext x hx).2.1) δ hδ
    (hRadiation.mono fun R hR x hx => (hR x hx).1)
  obtain ⟨C₂, hC₂⟩ := silverMueller_shell_energy_of_vacuum_exterior ω a b ε₀ μ₀ R₁ ha hb
    E₂ H₂ hE₂ hH₂ (hFar E₂ H₂ hFaraday₂)
    (hAmp E₂ H₂ J₂ hAmpere₂ fun x hx => (hext x hx).2.2) δ hδ
    (hRadiation.mono fun R hR x hx => (hR x hx).2)
  exact lorentz_reciprocity_silver_mueller_pointwise (a : ℂ) (b : ℂ)
    (by exact_mod_cast hb.ne') E₁ H₁ J₁ E₂ H₂ J₂ hE₁ hH₁ hE₂ hH₂ hJ₁ hJ₂ hLocal δ hδ
    (hRadiation.mono fun R hR x hx => (hR x hx).1)
    (hRadiation.mono fun R hR x hx => (hR x hx).2) (max C₁ C₂)
    (hC₁.mono fun R h => h.trans (le_max_left _ _))
    (hC₂.mono fun R h => h.trans (le_max_right _ _))

end Coelestis.Electromagnetism
