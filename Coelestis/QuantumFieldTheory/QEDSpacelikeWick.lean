import Coelestis.QuantumFieldTheory.QEDPauliVillarsCharge
import Coelestis.QuantumFieldTheory.ScalarBubbleParameterReduction

/-!
# QF-13 draft · Wick rotation at fixed spatial loop momentum

In a frame with zero external energy, the original two propagators have the
same complex energy variable. For spatial off-diagonal indices their spin
numerator is independent of that variable. Both denominators have the Feynman
prescription with the same strictly positive imaginary part. A first-quadrant
square avoids their zeros, and the two far sides vanish as its size increases.
All integrals in the rotation have fixed spatial momentum. The prescription
limit is taken on the Euclidean axis with both energies squared positive.

For the Euclidean Feynman-combined kernel, completing the square and
translating the combined integrable integrand give the centered routing.
The Pauli–Villars weights imply an inverse-eighth-power propagator bound in
the norm of the centered loop momentum, enough for a quadratic numerator.
The even off-diagonal component is identified with the Ward draft's
radial cutoff limit. The spatial integral and Feynman parameter integral
have not been interchanged with the Lorentzian energy boundary value.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped Topology Interval Real Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

/-- A Feynman denominator with a the energy squared at fixed spatial momentum. -/
noncomputable def qedFeynmanEnergyDenominator (a ε : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 - (a : ℂ) + (ε : ℂ) * I

/-- Energy dependence of a spatial off-diagonal component of the unshifted
fermion loop, with its energy-independent trace numerator N. -/
noncomputable def qedTwoPropagatorEnergy (N : ℂ) (a b ε : ℝ) (z : ℂ) : ℂ :=
  N / (qedFeynmanEnergyDenominator a ε z * qedFeynmanEnergyDenominator b ε z)

private theorem feynmanDen_ne_zero {a ε : ℝ} {z : ℂ}
    (hε : 0 < ε) (hr : 0 ≤ z.re) (hi : 0 ≤ z.im) :
    qedFeynmanEnergyDenominator a ε z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp [qedFeynmanEnergyDenominator, pow_two, Complex.mul_im] at him
  nlinarith [mul_nonneg hr hi]

private theorem feynmanDen_tail {a ε R : ℝ} {z : ℂ}
    (hR : 1 ≤ R) (hz : R ≤ ‖z‖)
    (hc : 2 * ‖(a : ℂ) - (ε : ℂ) * I‖ ≤ R ^ 2) :
    R ^ 2 / 2 ≤ ‖qedFeynmanEnergyDenominator a ε z‖ := by
  have h := norm_sub_norm_le (z ^ 2) ((a : ℂ) - (ε : ℂ) * I)
  rw [norm_pow] at h
  have heq : qedFeynmanEnergyDenominator a ε z = z ^ 2 - ((a : ℂ) - (ε : ℂ) * I) := by
    unfold qedFeynmanEnergyDenominator
    ring
  rw [heq]
  nlinarith [sq_nonneg (‖z‖ - R), mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ R by linarith)]

private theorem twoPropagator_tail {N : ℂ} {a b ε R : ℝ} {z : ℂ}
    (hR : 1 ≤ R) (hz : R ≤ ‖z‖)
    (ha : 2 * ‖(a : ℂ) - (ε : ℂ) * I‖ ≤ R ^ 2)
    (hb : 2 * ‖(b : ℂ) - (ε : ℂ) * I‖ ≤ R ^ 2) :
    ‖qedTwoPropagatorEnergy N a b ε z‖ ≤ 4 * ‖N‖ / R ^ 4 := by
  have hpositive : 0 < R ^ 2 / 2 := by positivity
  have hmul := mul_le_mul (feynmanDen_tail hR hz ha) (feynmanDen_tail hR hz hb)
    hpositive.le (hpositive.le.trans (feynmanDen_tail hR hz ha))
  rw [qedTwoPropagatorEnergy, norm_div, norm_mul]
  calc
    _ ≤ ‖N‖ / ((R ^ 2 / 2) * (R ^ 2 / 2)) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hpositive hpositive) hmul
    _ = _ := by ring

private theorem twoPropagator_square (N : ℂ) (a b ε R : ℝ) (hε : 0 < ε) (hR : 0 ≤ R) :
    let f := qedTwoPropagatorEnergy N a b ε
    (∫ t : ℝ in 0..R, f t) - I * (∫ t : ℝ in 0..R, f (t * I)) =
      (∫ t : ℝ in 0..R, f (t + (R : ℂ) * I)) -
        I * (∫ t : ℝ in 0..R, f ((R : ℂ) + t * I)) := by
  dsimp
  let f := qedTwoPropagatorEnergy N a b ε
  have hr : ((R : ℂ) + (R : ℂ) * I).re = R := by simp
  have hi : ((R : ℂ) + (R : ℂ) * I).im = R := by simp
  have hd : DifferentiableOn ℂ f ([[0, R]] ×ℂ [[0, R]]) := by
    intro z hz
    have zr : 0 ≤ z.re := by
      have hz' : z.re ∈ [[0, R]] := hz.1
      rw [uIcc_of_le hR] at hz'
      exact hz'.1
    have zi : 0 ≤ z.im := by
      have hz' : z.im ∈ [[0, R]] := hz.2
      rw [uIcc_of_le hR] at hz'
      exact hz'.1
    have hden (c : ℝ) : DifferentiableAt ℂ (qedFeynmanEnergyDenominator c ε) z := by
      unfold qedFeynmanEnergyDenominator
      fun_prop
    exact (((differentiableAt_const N).div ((hden a).mul (hden b))
      (mul_ne_zero (feynmanDen_ne_zero hε zr zi) (feynmanDen_ne_zero hε zr zi))) :
      DifferentiableAt ℂ f z).differentiableWithinAt
  have hb := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f 0
    ((R : ℂ) + (R : ℂ) * I) (by simpa only [zero_re, zero_im, hr, hi] using hd)
  simp only [zero_re, zero_im, hr, hi, ofReal_zero, zero_mul, add_zero, zero_add,
    smul_eq_mul] at hb
  change (∫ t : ℝ in 0..R, f t) - I * (∫ t : ℝ in 0..R, f (t * I)) = _
  linear_combination hb

/-- The difference between real- and imaginary-axis energy cutoffs tends to
zero for the two-propagator integrand. The Wick Jacobian is I. -/
theorem qed_two_propagator_wick_defect (N : ℂ) (a b ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun R : ℝ =>
      (∫ t : ℝ in 0..R, qedTwoPropagatorEnergy N a b ε t) -
        I * (∫ t : ℝ in 0..R, qedTwoPropagatorEnergy N a b ε (t * I)))
      atTop (𝓝 0) := by
  let C := max 1 (max (2 * ‖(a : ℂ) - (ε : ℂ) * I‖) (2 * ‖(b : ℂ) - (ε : ℂ) * I‖))
  have hsmall : Tendsto (fun R : ℝ => 8 * ‖N‖ / R ^ 3) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (show 3 ≠ 0 by decide))).const_mul (8 * ‖N‖)
  refine squeeze_zero_norm' ?_ hsmall
  filter_upwards [eventually_ge_atTop C] with R hR
  have h1 : 1 ≤ R := (le_max_left _ _).trans hR
  have h0 : 0 ≤ R := by linarith
  have hs : R ≤ R ^ 2 := by nlinarith [sq_nonneg (R - 1)]
  have ha : 2 * ‖(a : ℂ) - (ε : ℂ) * I‖ ≤ R ^ 2 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hR.trans hs))
  have hb : 2 * ‖(b : ℂ) - (ε : ℂ) * I‖ ≤ R ^ 2 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hR.trans hs))
  rw [twoPropagator_square N a b ε R hε h0]
  have htop :
      ‖∫ t : ℝ in 0..R, qedTwoPropagatorEnergy N a b ε (t + (R : ℂ) * I)‖ ≤
        (4 * ‖N‖ / R ^ 4) * R := by
    simpa only [sub_zero, abs_of_nonneg h0] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t : ℝ => qedTwoPropagatorEnergy N a b ε (t + (R : ℂ) * I))
        (a := 0) (b := R) (fun t _ => twoPropagator_tail h1
          (by simpa [abs_of_nonneg h0] using (Complex.abs_im_le_norm ((t : ℂ) + (R : ℂ) * I)))
          ha hb))
  have hright :
      ‖∫ t : ℝ in 0..R, qedTwoPropagatorEnergy N a b ε ((R : ℂ) + t * I)‖ ≤
        (4 * ‖N‖ / R ^ 4) * R := by
    simpa only [sub_zero, abs_of_nonneg h0] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t : ℝ => qedTwoPropagatorEnergy N a b ε ((R : ℂ) + t * I))
        (a := 0) (b := R) (fun t _ => twoPropagator_tail h1
          (by simpa [abs_of_nonneg h0] using (Complex.abs_re_le_norm ((R : ℂ) + (t : ℂ) * I)))
          ha hb))
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ (4 * ‖N‖ / R ^ 4) * R + (4 * ‖N‖ / R ^ 4) * R := by
      rw [norm_mul, norm_I, one_mul]
      exact add_le_add htop hright
    _ = _ := by
      have hne : R ≠ 0 := by linarith
      field_simp
      ring

private theorem twoPropagator_integrable_axis (N : ℂ) (a b ε : ℝ)
    (v : ℂ) (hv : ‖v‖ = 1)
    (hden : ∀ c ∈ ({a, b} : Set ℝ), ∀ t : ℝ,
      qedFeynmanEnergyDenominator c ε ((t : ℂ) * v) ≠ 0) :
    Integrable (fun t : ℝ => qedTwoPropagatorEnergy N a b ε ((t : ℂ) * v)) := by
  let f := fun t : ℝ => qedTwoPropagatorEnergy N a b ε ((t : ℂ) * v)
  let C := max 1 (max (2 * ‖(a : ℂ) - (ε : ℂ) * I‖) (2 * ‖(b : ℂ) - (ε : ℂ) * I‖))
  have hC : 1 ≤ C := le_max_left _ _
  have heven (t : ℝ) : f (-t) = f t := by
    simp [f, qedTwoPropagatorEnergy, qedFeynmanEnergyDenominator, neg_mul]
  have hcont : Continuous f := by
    have hc (c : ℝ) : Continuous (fun t : ℝ => qedFeynmanEnergyDenominator c ε ((t : ℂ) * v)) := by
      unfold qedFeynmanEnergyDenominator
      fun_prop
    exact (continuous_const : Continuous (fun _ : ℝ => N)).div
      ((hc a).mul (hc b)) (fun t => mul_ne_zero (hden a (by simp) t) (hden b (by simp) t))
  have htail : IntegrableOn f (Ioi C) := by
    have hpow : IntegrableOn (fun t : ℝ => (4 * ‖N‖) * t ^ (-4 : ℝ)) (Ioi C) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) (by linarith : 0 < C)).const_mul _
    refine hpow.mono' hcont.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr ?_)
    filter_upwards with t (ht : t ∈ Ioi C)
    have h1 : 1 ≤ t := hC.trans ht.le
    have h0 : 0 ≤ t := by linarith
    have hCt : C ≤ t ^ 2 := ht.le.trans (by nlinarith [sq_nonneg (t - 1)])
    have ha : 2 * ‖(a : ℂ) - (ε : ℂ) * I‖ ≤ t ^ 2 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hCt)
    have hb : 2 * ‖(b : ℂ) - (ε : ℂ) * I‖ ≤ t ^ 2 :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hCt)
    have h := twoPropagator_tail (N := N) h1
      (by simp [hv, abs_of_nonneg h0] : t ≤ ‖(t : ℂ) * v‖) ha hb
    simpa [f, Real.rpow_neg h0, Real.rpow_ofNat, div_eq_mul_inv] using h
  have hp : IntegrableOn f (Ici 0) := by
    rw [← Icc_union_Ioi_eq_Ici (show (0 : ℝ) ≤ C by linarith)]
    exact hcont.continuousOn.integrableOn_Icc.union htail
  have hneg : IntegrableOn f (Iic 0) := by
    have he : MeasurableEmbedding (fun t : ℝ => -t) :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    have hi := he.integrableOn_map_iff (μ := (volume : Measure ℝ)) (f := f) (s := Iic 0)
    rw [Measure.map_neg_eq_self, neg_preimage, neg_Iic, neg_zero] at hi
    exact hi.mpr (by simpa [Function.comp_def, heven] using hp)
  have h := hneg.union (hp.mono_set Ioi_subset_Ici_self)
  rwa [Iic_union_Ioi, integrableOn_univ] at h

/-- Both full-axis energy integrals converge absolutely at fixed spatial
momentum, and the real-axis value equals I times the rotated-axis value. -/
theorem qed_two_propagator_wick (N : ℂ) (a b ε : ℝ) (hε : 0 < ε) :
    Integrable (fun t : ℝ => qedTwoPropagatorEnergy N a b ε t) ∧
    Integrable (fun t : ℝ => qedTwoPropagatorEnergy N a b ε (t * I)) ∧
    (∫ t : ℝ, qedTwoPropagatorEnergy N a b ε t) =
      I * (∫ t : ℝ, qedTwoPropagatorEnergy N a b ε (t * I)) := by
  have hden (v : ℂ) (hre : 0 ≤ v.re) (him : 0 ≤ v.im) (c t : ℝ) :
      qedFeynmanEnergyDenominator c ε ((t : ℂ) * v) ≠ 0 := by
    have hp (u : ℝ) (hu : 0 ≤ u) :
        qedFeynmanEnergyDenominator c ε ((u : ℂ) * v) ≠ 0 :=
      feynmanDen_ne_zero hε (by simpa using mul_nonneg hu hre)
        (by simpa using mul_nonneg hu him)
    by_cases ht : 0 ≤ t
    · exact hp t ht
    · simpa [qedFeynmanEnergyDenominator, neg_mul] using hp (-t) (by linarith)
  have hreal : Integrable (fun t : ℝ => qedTwoPropagatorEnergy N a b ε t) := by
    simpa using twoPropagator_integrable_axis N a b ε 1 (by simp)
      (fun c _ t => hden 1 (by simp) (by simp) c t)
  have himag := twoPropagator_integrable_axis N a b ε I (by simp)
    (fun c _ t => hden I (by simp) (by simp) c t)
  refine ⟨hreal, himag, ?_⟩
  have heven (v : ℂ) (h : Integrable (fun t : ℝ => qedTwoPropagatorEnergy N a b ε (t * v))) :
      (∫ t : ℝ, qedTwoPropagatorEnergy N a b ε (t * v)) =
        2 * (∫ t in Ioi (0 : ℝ), qedTwoPropagatorEnergy N a b ε (t * v)) := by
    let f := fun t : ℝ => qedTwoPropagatorEnergy N a b ε (t * v)
    change (∫ t : ℝ, f t) = 2 * (∫ t in Ioi (0 : ℝ), f t)
    have hf (t : ℝ) : f (-t) = f t := by
      simp [f, qedTwoPropagatorEnergy, qedFeynmanEnergyDenominator, neg_mul]
    have hneg := integral_comp_neg_Ioi (0 : ℝ) f
    simp only [hf, neg_zero] at hneg
    rw [← setIntegral_univ (f := f), ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h.integrableOn h.integrableOn,
      ← hneg, two_mul]
  have hlim := (intervalIntegral_tendsto_integral_Ioi 0 hreal.integrableOn tendsto_id).sub
    ((intervalIntegral_tendsto_integral_Ioi 0 himag.integrableOn tendsto_id).const_mul I)
  have heq := sub_eq_zero.mp (tendsto_nhds_unique hlim (qed_two_propagator_wick_defect N a b ε hε))
  have hx := heven 1 (by simpa using hreal)
  simp only [mul_one] at hx
  rw [hx, heven I himag, heq]
  ring

/-- The denominator from x times the (k+q) propagator plus (1−x) times
the k propagator is centered by the routing ℓ = k + xq. -/
theorem qed_euclidean_feynman_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (k q : E) (s x : ℝ) :
    x * (‖k + q‖ ^ 2 + s) + (1 - x) * (‖k‖ ^ 2 + s) =
      ‖k + x • q‖ ^ 2 + (s + x * (1 - x) * ‖q‖ ^ 2) := by
  rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs]
  rw [mul_pow, sq_abs]
  ring

/-- The Euclidean propagator pair admits the centered Feynman-parameter
formula pointwise whenever both original denominators are positive. -/
theorem qed_euclidean_feynman_combine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (k q : E) (s : ℝ)
    (hk : 0 < ‖k‖ ^ 2 + s) (hkq : 0 < ‖k + q‖ ^ 2 + s) :
    (∫ x : ℝ in 0..1,
      1 / (‖k + x • q‖ ^ 2 + (s + x * (1 - x) * ‖q‖ ^ 2)) ^ 2) =
      1 / ((‖k + q‖ ^ 2 + s) * (‖k‖ ^ 2 + s)) := by
  simp_rw [← qed_euclidean_feynman_shift k q s]
  exact scalar_bubble_combine_propagators _ _ hkq hk

/-- The translated and reflected average of the unshifted off-diagonal trace
is the even polynomial used in the centered Euclidean radial reduction. -/
theorem qed_euclidean_off_diagonal_shifted_even (li lj qi qj x : ℝ) :
    let trace := fun ki kj : ℝ => 4 * (ki * (kj + qj) + (ki + qi) * kj)
    (trace (li - x * qi) (lj - x * qj) + trace (-li - x * qi) (-lj - x * qj)) / 2 =
      8 * (li * lj - x * (1 - x) * qi * qj) := by
  dsimp
  ring

/-- The exact two-moment Pauli–Villars cancellation for the combined
squared propagators. The single-species terms are combined pointwise. -/
theorem qed_pv_squared_propagator_cancellation {D M : ℝ}
    (hD : 0 < D) (hM : 0 ≤ M) :
    1 / D ^ 2 - 2 / (D + M) ^ 2 + 1 / (D + 2 * M) ^ 2 =
      2 * M ^ 2 * (3 * D ^ 2 + 6 * D * M + 2 * M ^ 2) /
        (D ^ 2 * (D + M) ^ 2 * (D + 2 * M) ^ 2) := by
  have hDM : D + M ≠ 0 := by linarith
  have hDMM : D + 2 * M ≠ 0 := by linarith
  field_simp [hD.ne', hDM, hDMM]
  ring

/-- The Pauli–Villars combination at fixed common Euclidean denominator. -/
noncomputable def qedPVInverseSquare (D M : ℝ) : ℝ :=
  1 / D ^ 2 - 2 / (D + M) ^ 2 + 1 / (D + 2 * M) ^ 2

private theorem pvInverseSquare_le {D M : ℝ} (hD : 0 < D) (hM : 0 ≤ M) :
    ‖qedPVInverseSquare D M‖ ≤ 6 * M ^ 2 / D ^ 4 := by
  rw [qedPVInverseSquare, qed_pv_squared_propagator_cancellation hD hM]
  have hDM : 0 < D + M := by linarith
  have hDMM : 0 < D + 2 * M := by linarith
  have hpoly : 0 ≤ 3 * D ^ 2 + 6 * D * M + 2 * M ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (6 * M ^ 2 * (D + M) ^ 2) / (D ^ 2 * (D + M) ^ 2 * (D + 2 * M) ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ (2 * M ^ 2) * (3 * (D + M) ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg M]) (by positivity)
        _ = _ := by ring
    _ = 6 * M ^ 2 / (D ^ 2 * (D + 2 * M) ^ 2) := by
      field_simp [hD.ne', hDM.ne', hDMM.ne']
    _ ≤ _ := by
      rw [show D ^ 4 = D ^ 2 * D ^ 2 by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hD.le (by linarith) 2) (by positivity))

/-- A positive centered Feynman gap and the two Pauli–Villars cancellations
make a continuous numerator of at most quadratic growth integrable in four
Euclidean dimensions. -/
theorem qed_euclidean_centered_pv_integrable
    (N : EuclideanSpace ℝ (Fin 1 ⊕ Fin 3) → ℝ) (hN : Continuous N)
    {C D M : ℝ} (hC : 0 ≤ C)
    (hGrowth : ∀ l, 1 < ‖l‖ → ‖N l‖ ≤ C * ‖l‖ ^ 2)
    (hD : 0 < D) (hM : 0 ≤ M) :
    Integrable (fun l => N l * qedPVInverseSquare (‖l‖ ^ 2 + D) M) := by
  let E := EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)
  let f := fun l : E => N l * qedPVInverseSquare (‖l‖ ^ 2 + D) M
  let c := 6 * C * M ^ 2
  let g := (Ioi (1 : ℝ)).indicator (fun r => c * r ^ (-6 : ℝ))
  have hf : Continuous f := by
    have h0 : Continuous (fun l : E => ‖l‖ ^ 2 + D) := by fun_prop
    unfold f qedPVInverseSquare
    have hn (l : E) : 0 < ‖l‖ ^ 2 + D := by positivity
    exact hN.mul (((continuous_const.div (h0.pow 2)
      (fun l => pow_ne_zero _ (hn l).ne')).sub
      (continuous_const.div ((h0.add_const M).pow 2)
        (fun l => pow_ne_zero _ (add_pos_of_pos_of_nonneg (hn l) hM).ne'))).add
      (continuous_const.div ((h0.add_const (2 * M)).pow 2)
        (fun l => by
          change (‖l‖ ^ 2 + D + 2 * M) ^ 2 ≠ 0
          exact pow_ne_zero 2 (add_pos_of_pos_of_nonneg (hn l)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM)).ne')))
  have hB : IntegrableOn f (Metric.closedBall (0 : E) 1) :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hg : Integrable (fun l : E => g ‖l‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure E)]
    have hd : Module.finrank ℝ E - 1 = 3 := by simp [E]
    rw [hd]
    have hpoint (r : ℝ) : r ^ 3 • g r =
        (Ioi (1 : ℝ)).indicator (fun r => c * r ^ (-3 : ℝ)) r := by
      by_cases hr : r ∈ Ioi (1 : ℝ)
      · have hp : 0 < r := zero_lt_one.trans hr
        simp only [g, indicator_of_mem hr, smul_eq_mul]
        rw [mul_left_comm, ← Real.rpow_ofNat r 3, ← Real.rpow_add hp]
        norm_num
      · simp [g, indicator_of_notMem hr]
    simp_rw [hpoint]
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num))]
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul c
  have hT : IntegrableOn f (Metric.closedBall (0 : E) 1)ᶜ := by
    refine (hg.integrableOn).mono' hf.aestronglyMeasurable
      ((ae_restrict_iff' (measurableSet_closedBall.compl)).mpr ?_)
    filter_upwards with l hl
    have hR : 1 < ‖l‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hl
    have hp : 0 < ‖l‖ := zero_lt_one.trans hR
    have hreg := pvInverseSquare_le (by positivity : 0 < ‖l‖ ^ 2 + D) hM
    have hden : ‖l‖ ^ 8 ≤ (‖l‖ ^ 2 + D) ^ 4 := by
      rw [show ‖l‖ ^ 8 = (‖l‖ ^ 2) ^ 4 by ring]
      exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hD.le) 4
    rw [show g ‖l‖ = c * ‖l‖ ^ (-6 : ℝ) from indicator_of_mem hR _]
    calc
      ‖f l‖ ≤ (C * ‖l‖ ^ 2) * (6 * M ^ 2 / (‖l‖ ^ 2 + D) ^ 4) := by
        dsimp only [f]
        rw [norm_mul]
        exact mul_le_mul (hGrowth l hR) hreg (norm_nonneg _) (by positivity)
      _ ≤ (C * ‖l‖ ^ 2) * (6 * M ^ 2 / ‖l‖ ^ 8) := by
        gcongr
      _ = _ := by
        rw [Real.rpow_neg hp.le, Real.rpow_ofNat]
        dsimp [c]
        field_simp [hp.ne']
  have h := hB.union hT
  rwa [union_compl_self, integrableOn_univ] at h

/-- Translation applies to the combined integrand if it is integrable. The
unshifted and centered forms have the same integral with the numerator
translated at the same time as the denominator. -/
theorem qed_euclidean_pv_integral_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddRightInvariant]
    (N : E → ℝ) (q : E) (x s M : ℝ)
    (hInt : Integrable (fun l : E =>
      N (l - x • q) * qedPVInverseSquare (‖l‖ ^ 2 + (s + x * (1 - x) * ‖q‖ ^ 2)) M) μ) :
    let unshifted := fun k : E => N k * qedPVInverseSquare
      (x * (‖k + q‖ ^ 2 + s) + (1 - x) * (‖k‖ ^ 2 + s)) M
    let centered := fun l : E =>
      N (l - x • q) * qedPVInverseSquare (‖l‖ ^ 2 + (s + x * (1 - x) * ‖q‖ ^ 2)) M
    Integrable unshifted μ ∧ (∫ k, unshifted k ∂μ) = ∫ l, centered l ∂μ := by
  let centered := fun l : E =>
    N (l - x • q) * qedPVInverseSquare (‖l‖ ^ 2 + (s + x * (1 - x) * ‖q‖ ^ 2)) M
  have hp : MeasurePreserving (fun k : E => k + x • q) μ μ :=
    measurePreserving_add_right μ (x • q)
  have hh (k : E) :
      N k * qedPVInverseSquare (x * (‖k + q‖ ^ 2 + s) + (1 - x) * (‖k‖ ^ 2 + s)) M =
        centered (k + x • q) := by
    rw [qed_euclidean_feynman_shift]
    simp [centered]
  dsimp only
  simp_rw [hh]
  exact ⟨hp.integrable_comp_of_integrable hInt,
    integral_add_right_eq_self (μ := μ) centered (x • q)⟩

/-- The reflected centered numerator agrees pointwise with the existing
trace, in the coordinates used by the Euclidean radial integral. -/
theorem qed_euclidean_shifted_trace_matches {i j : Fin 3} (hij : i ≠ j)
    (l q : Lorentz.Vector) (x : ℝ) :
    let trace := fun ki kj : ℝ =>
      4 * (ki * (kj + q (Sum.inr j)) + (ki + q (Sum.inr i)) * kj)
    (trace (l (Sum.inr i) - x * q (Sum.inr i)) (l (Sum.inr j) - x * q (Sum.inr j)) +
      trace (-l (Sum.inr i) - x * q (Sum.inr i)) (-l (Sum.inr j) - x * q (Sum.inr j))) / 2 =
      qedOffDiagonalTrace i j l q x := by
  rw [qed_offDiagonal_trace hij]
  exact qed_euclidean_off_diagonal_shifted_even (l (Sum.inr i)) (l (Sum.inr j))
    (q (Sum.inr i)) (q (Sum.inr j)) x

/-- After rotating the energy, both negative signs cancel in the two
propagators. The prescription becomes a negative imaginary part in each
Euclidean denominator. -/
theorem qed_two_propagator_imag_axis (N : ℂ) (a b ε t : ℝ) :
    qedTwoPropagatorEnergy N a b ε (t * I) =
      N / (((t : ℂ) ^ 2 + a - ε * I) * ((t : ℂ) ^ 2 + b - ε * I)) := by
  have h (c : ℝ) : qedFeynmanEnergyDenominator c ε (t * I) =
      -((t : ℂ) ^ 2 + c - ε * I) := by
    unfold qedFeynmanEnergyDenominator
    rw [mul_pow, Complex.I_sq]
    ring
  rw [qedTwoPropagatorEnergy, h a, h b, neg_mul_neg]

/-- At fixed spatial momentum with positive energies squared, the Euclidean
energy integral has a dominated limit as the Feynman parameter ε tends to
zero. This limit is taken on the rotated contour. -/
theorem qed_wick_prescription_limit (N : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ, qedTwoPropagatorEnergy N a b ε (t * I))
      (𝓝 0) (𝓝 (∫ t : ℝ, qedTwoPropagatorEnergy N a b 0 (t * I))) := by
  let f (ε t : ℝ) := qedTwoPropagatorEnergy N a b ε (t * I)
  let d (c ε t : ℝ) : ℂ := (t : ℂ) ^ 2 + c - ε * I
  have hpos (c : ℝ) (hc : 0 < c) (t : ℝ) : 0 < t ^ 2 + c := by positivity
  have hle (c ε t : ℝ) : |t ^ 2 + c| ≤ ‖d c ε t‖ := by
    simpa [d, pow_two, Complex.mul_re] using Complex.abs_re_le_norm (d c ε t)
  have hnz (c : ℝ) (hc : 0 < c) (ε t : ℝ) : d c ε t ≠ 0 := by
    have h := (hpos c hc t).trans_le ((le_abs_self _).trans (hle c ε t))
    exact norm_pos_iff.mp h
  have haxis (c t : ℝ) :
      qedFeynmanEnergyDenominator c 0 (t * I) = -d c 0 t := by
    simp only [d, qedFeynmanEnergyDenominator, mul_pow, Complex.I_sq]
    ring
  have hzero : Integrable (f 0) := by
    apply twoPropagator_integrable_axis N a b 0 I (by simp)
    intro c hc t
    simp only [mem_insert_iff, mem_singleton_iff] at hc
    rw [haxis]
    exact neg_ne_zero.mpr (hnz c (hc.elim (fun h => h ▸ ha) (fun h => h ▸ hb)) 0 t)
  have hformula (ε t : ℝ) : f ε t = N / (d a ε t * d b ε t) :=
    qed_two_propagator_imag_axis N a b ε t
  change Tendsto (fun ε => ∫ t, f ε t) (𝓝 0) (𝓝 (∫ t, f 0 t))
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖f 0 t‖)
    (Eventually.of_forall (fun ε => ?_)) (Eventually.of_forall (fun ε => ae_of_all _ ?_))
    hzero.norm (ae_of_all _ ?_)
  · have hc (c : ℝ) : Continuous (d c ε) := by unfold d; fun_prop
    change AEStronglyMeasurable (fun t => f ε t) _
    simp_rw [hformula]
    exact ((continuous_const : Continuous (fun _ : ℝ => N)).div ((hc a).mul (hc b))
      (fun t => mul_ne_zero (hnz a ha ε t) (hnz b hb ε t))).aestronglyMeasurable
  · intro t
    simp only [hformula, norm_div, norm_mul]
    have hnorm (c : ℝ) : ‖d c 0 t‖ = |t ^ 2 + c| := by
      rw [show d c 0 t = ((t ^ 2 + c : ℝ) : ℂ) by simp [d] ]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm a, hnorm b]
    exact div_le_div_of_nonneg_left (norm_nonneg N) (mul_pos (abs_pos.mpr (hpos a ha t).ne')
      (abs_pos.mpr (hpos b hb t).ne')) (mul_le_mul (hle a ε t) (hle b ε t)
        (abs_nonneg _) (norm_nonneg _))
  · intro t
    have hc (c : ℝ) : Continuous (fun ε => d c ε t) := by unfold d; fun_prop
    simp_rw [hformula]
    exact ((continuous_const : Continuous (fun _ : ℝ => N)).div ((hc a).mul (hc b))
      (fun ε => mul_ne_zero (hnz a ha ε t) (hnz b hb ε t))).continuousAt

/-- At fixed spatial momentum and positive energies squared, the
Lorentzian boundary value of the original propagator pair equals the
prescription-free Euclidean energy integral with the Wick Jacobian. -/
theorem qed_two_propagator_feynman_boundary (N : ℂ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ, qedTwoPropagatorEnergy N a b ε t)
      (𝓝[>] 0) (𝓝 (I * ∫ t : ℝ, qedTwoPropagatorEnergy N a b 0 (t * I))) := by
  refine (((qed_wick_prescription_limit N ha hb).const_mul I).mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (qed_two_propagator_wick N a b ε hε).2.2.symm

/-- The centered even component with the three species combined before
integration. The loop measure normalization is applied outside this kernel. -/
noncomputable def qedPVCenteredOffDiagonal (i j : Fin 3) (q : Lorentz.Vector)
    (x M : ℝ) (l : EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)) : ℝ :=
  qedOffDiagonalTrace i j ((Lorentz.Vector.equivEuclid 3).symm l) q x *
    qedPVInverseSquare (‖l‖ ^ 2 + x * (1 - x) * qedPVQSq q) M

set_option maxHeartbeats 500000 in
private theorem centeredOffDiagonal_integrable {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (x : ℝ) {M : ℝ} (hD : 0 < x * (1 - x) * qedPVQSq q)
    (hM : 0 ≤ M) : Integrable (qedPVCenteredOffDiagonal i j q x M) := by
  let E := EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)
  let A := x * (1 - x) * q (Sum.inr i) * q (Sum.inr j)
  let N : E → ℝ := fun l => 8 * (l (Sum.inr i) * l (Sum.inr j) - A)
  have hc (k : Fin 1 ⊕ Fin 3) : Continuous (fun l : E => l k) :=
    PiLp.continuous_apply 2 _ k
  have hcont : Continuous N :=
    continuous_const.mul (((hc _).mul (hc _)).sub continuous_const)
  have hGrowth (l : E) (hl : 1 < ‖l‖) : ‖N l‖ ≤ 8 * (1 + ‖A‖) * ‖l‖ ^ 2 := by
    have hh : 1 ≤ ‖l‖ ^ 2 := by
      simpa only [one_pow] using (pow_le_pow_left₀ zero_le_one hl.le 2)
    have hi : ‖l (Sum.inr i)‖ ≤ ‖l‖ := PiLp.norm_apply_le l _
    have hj : ‖l (Sum.inr j)‖ ≤ ‖l‖ := PiLp.norm_apply_le l _
    calc
      ‖N l‖ ≤ 8 * (‖l‖ ^ 2 + ‖A‖) := by
        dsimp only [N]
        rw [norm_mul, show ‖(8 : ℝ)‖ = 8 by norm_num]
        have h := norm_sub_le (l (Sum.inr i) * l (Sum.inr j)) A
        rw [norm_mul] at h
        have hp : ‖l (Sum.inr i)‖ * ‖l (Sum.inr j)‖ ≤ ‖l‖ ^ 2 := by
          rw [pow_two]
          exact mul_le_mul hi hj (norm_nonneg _) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (h.trans (add_le_add hp le_rfl)) (by norm_num)
      _ ≤ 8 * (‖l‖ ^ 2 + ‖A‖ * ‖l‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add le_rfl (le_mul_of_one_le_right (norm_nonneg A) hh)
      _ = _ := by ring
  have hC : 0 ≤ 8 * (1 + ‖A‖) := by positivity
  have heq : qedPVCenteredOffDiagonal i j q x M =
      fun l : E => N l * qedPVInverseSquare (‖l‖ ^ 2 + x * (1 - x) * qedPVQSq q) M := by
    funext l
    rw [qedPVCenteredOffDiagonal, qed_offDiagonal_trace hij]
    rfl
  rw [heq]
  exact qed_euclidean_centered_pv_integrable N hcont hC hGrowth hD hM

/-- The convergent whole-space even component agrees with the radial tensor
limit used by the reference subtraction and the running-charge theorem. -/
theorem qed_euclidean_centered_pv_radial_match {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (hq : q (Sum.inr i) * q (Sum.inr j) ≠ 0) (x : ℝ)
    {M : ℝ} (hD : 0 < x * (1 - x) * qedPVQSq q) (hM : 0 < M)
    : Tendsto (fun Λ => qedPVPolarizationCutoff q (Sum.inr i) (Sum.inr j)
      (x * (1 - x)) M Λ) atTop
      (𝓝 ((∫ l, qedPVCenteredOffDiagonal i j q x M l) / (2 * Real.pi) ^ 4)) := by
  let E := EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)
  let D := x * (1 - x) * qedPVQSq q
  let G (s : ℝ) (l : E) :=
    qedOffDiagonalTrace i j ((Lorentz.Vector.equivEuclid 3).symm l) q x / (‖l‖ ^ 2 + s) ^ 2
  have hgc (s : ℝ) (hs : 0 < s) : Continuous (G s) := by
    have hc (k : Fin 1 ⊕ Fin 3) : Continuous (fun l : E => l k) :=
      PiLp.continuous_apply 2 _ k
    have hnum : Continuous (fun l : E =>
      8 * (l (Sum.inr i) * l (Sum.inr j) - x * (1 - x) * q (Sum.inr i) * q (Sum.inr j))) :=
      continuous_const.mul (((hc _).mul (hc _)).sub continuous_const)
    have hden : Continuous (fun l : E => (‖l‖ ^ 2 + s) ^ 2) := by fun_prop
    have hh := hnum.div hden (fun l => pow_ne_zero _ (by positivity))
    simpa only [Pi.div_def, G, qed_offDiagonal_trace hij, show ∀ (l : E) (k : Fin 1 ⊕ Fin 3),
        ((Lorentz.Vector.equivEuclid 3).symm l) k = l k from fun _ _ => rfl] using hh
  have hpoint (l : E) : qedPVCenteredOffDiagonal i j q x M l =
      G D l - 2 * G (M + D) l + G (2 * M + D) l := by
    simp only [qedPVCenteredOffDiagonal, qedPVInverseSquare, G, D]
    rw [show ‖l‖ ^ 2 + x * (1 - x) * qedPVQSq q + M =
      ‖l‖ ^ 2 + (M + x * (1 - x) * qedPVQSq q) by ring,
      show ‖l‖ ^ 2 + x * (1 - x) * qedPVQSq q + 2 * M =
      ‖l‖ ^ 2 + (2 * M + x * (1 - x) * qedPVQSq q) by ring]
    ring
  have hlim := ((aecover_ball (x := (0 : E)) Real.tendsto_sqrt_atTop).integral_tendsto_of_countably_generated
    (centeredOffDiagonal_integrable hij q x hD hM.le)).div_const ((2 * Real.pi) ^ 4)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Λ hΛ
  let B := Metric.ball (0 : E) (Real.sqrt Λ)
  have hgi (s : ℝ) (hs : 0 < s) : IntegrableOn (G s) B :=
    ((hgc s hs).continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) (Real.sqrt Λ))).mono_set
      Metric.ball_subset_closedBall
  have h0 := hgi D hD
  have h1 := hgi (M + D) (by dsimp [D]; linarith)
  have h2 := hgi (2 * M + D) (by dsimp [D]; linarith)
  have hBg : (∫ l in B, qedPVCenteredOffDiagonal i j q x M l) =
      (∫ l in B, G D l) - 2 * (∫ l in B, G (M + D) l) + ∫ l in B, G (2 * M + D) l := by
    simp_rw [hpoint]
    let G1 := fun l : E => 2 * G (M + D) l
    have hG1 : IntegrableOn G1 B := h1.const_mul 2
    let H := fun l : E => G D l - G1 l
    have hH : IntegrableOn H B := h0.sub hG1
    calc
      _ = (∫ l in B, H l) + ∫ l in B, G (2 * M + D) l := integral_add hH h2
      _ = _ := by
        congr 1
        calc
          (∫ l in B, H l) = (∫ l in B, G D l) - ∫ l in B, G1 l := integral_sub h0 hG1
          _ = _ := by simp only [G1, integral_const_mul]
  change (∫ l in B, qedPVCenteredOffDiagonal i j q x M l) / (2 * Real.pi) ^ 4 = _
  rw [hBg, qed_pv_offDiagonal_cutoff hij q hq x hD hM hΛ]
  have hn : -(q (Sum.inr i) * q (Sum.inr j)) ≠ 0 := neg_ne_zero.mpr hq
  unfold qedEuclideanOffDiagonalScalar qedEuclideanOffDiagonalComponent
  change _ = -(q (Sum.inr i) * q (Sum.inr j)) *
    (((∫ l in B, G D l) / (2 * Real.pi) ^ 4) / -(q (Sum.inr i) * q (Sum.inr j)) -
      2 * (((∫ l in B, G (M + D) l) / (2 * Real.pi) ^ 4) / -(q (Sum.inr i) * q (Sum.inr j))) +
      ((∫ l in B, G (2 * M + D) l) / (2 * Real.pi) ^ 4) / -(q (Sum.inr i) * q (Sum.inr j)))
  obtain ⟨hqi, hqj⟩ := mul_ne_zero_iff.mp hq
  field_simp [hn, hqi, hqj] <;> ring

/-- The reference-minus-target difference of the normalized off-diagonal
whole-space integrals is the density in the one-loop charge matching. -/
theorem qed_euclidean_centered_pv_reference {i j : Fin 3} (hij : i ≠ j)
    (q₀ q : Lorentz.Vector) (t : ℝ) {x M : ℝ} (hx : x ∈ Ioo 0 1) (hM : 0 < M)
    (hq₀ : qedPVQSq q₀ = 1) (hq : qedPVQSq q = Real.exp (2 * t))
    (hoff₀ : q₀ (Sum.inr i) * q₀ (Sum.inr j) ≠ 0)
    (hoff : q (Sum.inr i) * q (Sum.inr j) ≠ 0) :
    ((∫ l, qedPVCenteredOffDiagonal i j q₀ x M l) / (2 * Real.pi) ^ 4) /
        -(q₀ (Sum.inr i) * q₀ (Sum.inr j)) -
      ((∫ l, qedPVCenteredOffDiagonal i j q x M l) / (2 * Real.pi) ^ 4) /
        -(q (Sum.inr i) * q (Sum.inr j)) = qedPVSubtractedDensity t M x := by
  have hw : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hD₀ : 0 < x * (1 - x) * qedPVQSq q₀ := by rw [hq₀]; exact mul_pos hw zero_lt_one
  have hD : 0 < x * (1 - x) * qedPVQSq q := by rw [hq]; exact mul_pos hw (Real.exp_pos _)
  have h₀ := qed_euclidean_centered_pv_radial_match hij q₀ hoff₀ x hD₀ hM
  have h := qed_euclidean_centered_pv_radial_match hij q hoff x hD hM
  exact tendsto_nhds_unique ((h₀.div_const _).sub (h.div_const _))
    (qed_pv_reference_density_radial_limit (fun hEq => hij (Sum.inr.inj hEq))
      q₀ q t hx hM hq₀ hq hoff₀ hoff)

end Coelestis.QuantumFieldTheory
