import Coelestis.QuantumFieldTheory.QEDSpacelikeWick

/-!
# QF-13 draft · Energy-first spacelike Pauli–Villars loop

The original Feynman representation has zero external energy. The +iε limit
is taken at fixed spatial momentum away from two Lebesgue-null exceptions.
On the Euclidean product measure, the three species are combined before
unbounded integration. Radial bounds control the unsymmetrized kernel at
the massless endpoints. Fubini, translation and reflection give the even
off-diagonal coefficient and its unit-scale subtraction. The existing
one-loop charge matching prescription gives the beta function.

The integration on the Lorentzian side uses fixed-spatial energy boundary
values. The prescription limit precedes the spatial integral.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

/-- Absolute joint integrability of centered Pauli–Villars kernels with a
numerator bounded by the sum of the common denominator and the radius. -/
theorem qed_centered_pv_joint_integrable
    (N : ℝ × EuclideanSpace ℝ (Fin 1 ⊕ Fin 3) → ℝ) (hN : Measurable N)
    {C S M : ℝ} (hC : 0 ≤ C) (hS : 0 < S) (hM : 0 ≤ M)
    (hbound : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ l,
      ‖N (x, l)‖ ≤ C * (‖l‖ ^ 2 + x * (1 - x) * S + ‖l‖)) :
    Integrable (fun z => N z * qedPVInverseSquare
      (‖z.2‖ ^ 2 + z.1 * (1 - z.1) * S) M)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  let E := EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  let g : ℝ → ℝ := fun r =>
    (Ioc 0 1).indicator (fun r => (8 * C) * r ^ (-3 : ℝ)) r +
    (Ioi 1).indicator (fun r => (12 * C * M ^ 2) * r ^ (-6 : ℝ)) r
  have hν : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  have hg : Integrable (fun l : E => g ‖l‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure E)]
    have hd : Module.finrank ℝ E - 1 = 3 := by simp [E]
    rw [hd]
    have heq (r : ℝ) : r ^ 3 • g r =
        (Ioc 0 1).indicator (fun _ => 8 * C) r +
        (Ioi 1).indicator (fun r => (12 * C * M ^ 2) * r ^ (-3 : ℝ)) r := by
      by_cases h₁ : r ∈ Ioc (0 : ℝ) 1
      · have h₂ : r ∉ Ioi (1 : ℝ) := not_lt.mpr h₁.2
        simp only [g, indicator_of_mem h₁, indicator_of_notMem h₂, add_zero, smul_eq_mul]
        rw [mul_left_comm, ← Real.rpow_ofNat r 3, ← Real.rpow_add h₁.1]
        norm_num
      by_cases h₂ : r ∈ Ioi (1 : ℝ)
      · simp only [g, indicator_of_notMem h₁, indicator_of_mem h₂, zero_add, smul_eq_mul]
        rw [mul_left_comm, ← Real.rpow_ofNat r 3, ← Real.rpow_add (zero_lt_one.trans h₂)]
        norm_num
      simp [g, indicator_of_notMem h₁, indicator_of_notMem h₂]
    simp_rw [heq]
    apply IntegrableOn.add
    · exact (integrable_indicator_iff measurableSet_Ioc).2
        (integrableOn_const (by simp [Real.volume_Ioc])) |>.integrableOn
    · have ht := (integrableOn_Ioi_rpow_of_lt
          (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul (12 * C * M ^ 2)
      exact ((integrable_indicator_iff measurableSet_Ioi).2 ht).integrableOn
  apply (hg.comp_snd (μ := ν)).mono'
  · apply Measurable.aestronglyMeasurable
    have hD : Measurable (fun z : ℝ × E => ‖z.2‖ ^ 2 + z.1 * (1 - z.1) * S) := by
      fun_prop
    unfold qedPVInverseSquare
    fun_prop
  have hx : ∀ᵐ z : ℝ × E ∂ν.prod volume, z.1 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hl : ∀ᵐ z : ℝ × E ∂ν.prod volume, z.2 ≠ (0 : E) :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0)
  filter_upwards [hx, hl] with z hx hz
  let r := ‖z.2‖
  let D := r ^ 2 + z.1 * (1 - z.1) * S
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hrD : r ^ 2 ≤ D := le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)) hS.le)
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hrD
  have hpv : 0 ≤ qedPVInverseSquare D M := by
    rw [qedPVInverseSquare, qed_pv_squared_propagator_cancellation hD hM]
    positivity
  have hN' : ‖N z‖ ≤ C * (D + r) := hbound z.1 hx z.2
  change ‖N z * qedPVInverseSquare D M‖ ≤ g r
  rw [norm_mul, Real.norm_of_nonneg hpv]
  by_cases hR : r ≤ 1
  · have h₁ : r ∈ Ioc (0 : ℝ) 1 := ⟨hr, hR⟩
    have h₂ : r ∉ Ioi (1 : ℝ) := not_lt.mpr hR
    simp only [g, indicator_of_mem h₁, indicator_of_notMem h₂, add_zero]
    have hD1 : 0 < D + M := by positivity
    have hD2 : 0 < D + 2 * M := by positivity
    have hsmall : qedPVInverseSquare D M ≤ 4 / D ^ 2 := by
      have htail : 1 / (D + 2 * M) ^ 2 ≤ 1 / D ^ 2 := by gcongr; linarith
      have hmid : 0 ≤ 2 / (D + M) ^ 2 := by positivity
      unfold qedPVInverseSquare
      rw [show 4 / D ^ 2 = 4 * (1 / D ^ 2) by ring]
      linarith [show 0 ≤ 1 / D ^ 2 by positivity]
    have hb : r * (D + r) ≤ 2 * D := by
      have hp := mul_le_mul_of_nonneg_right hR hD.le
      nlinarith
    rw [Real.rpow_neg hr.le, Real.rpow_ofNat]
    calc
      _ ≤ (C * (D + r)) * (4 / D ^ 2) :=
        mul_le_mul hN' hsmall hpv (by positivity)
      _ ≤ 8 * C * (r ^ 3)⁻¹ := by
        field_simp [hD.ne', hr.ne']
        have h₁ := mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg r) hC)
        have h₂ := mul_le_mul_of_nonneg_right hrD (mul_nonneg hC hD.le)
        nlinarith
  · have hR' : 1 < r := lt_of_not_ge hR
    have h₁ : r ∉ Ioc (0 : ℝ) 1 := fun h => hR h.2
    have h₂ : r ∈ Ioi (1 : ℝ) := hR'
    simp only [g, indicator_of_notMem h₁, indicator_of_mem h₂, zero_add]
    have hDD : r ≤ D := le_trans (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hR'.le)]) hrD
    have hlarge : qedPVInverseSquare D M ≤ 6 * M ^ 2 / D ^ 4 := by
      rw [qedPVInverseSquare, qed_pv_squared_propagator_cancellation hD hM]
      have hD1 : 0 < D + M := by positivity
      have hD2 : 0 < D + 2 * M := by positivity
      calc
        _ ≤ (2 * M ^ 2 * (3 * (D + M) ^ 2)) / (D ^ 2 * (D + M) ^ 2 * (D + 2 * M) ^ 2) := by
          gcongr
          nlinarith [sq_nonneg M]
        _ = 6 * M ^ 2 / (D ^ 2 * (D + 2 * M) ^ 2) := by
          field_simp [hD.ne', hD1.ne', hD2.ne']; ring
        _ ≤ _ := by
          rw [show D ^ 4 = D ^ 2 * D ^ 2 by ring]
          gcongr
          linarith
    rw [Real.rpow_neg hr.le, Real.rpow_ofNat]
    calc
      _ ≤ (C * (2 * D)) * (6 * M ^ 2 / D ^ 4) :=
        mul_le_mul (hN'.trans (mul_le_mul_of_nonneg_left (by linarith) hC))
          hlarge hpv (by positivity)
      _ = (12 * C * M ^ 2) / D ^ 3 := by field_simp [hD.ne']; ring
      _ ≤ (12 * C * M ^ 2) / (r ^ 2) ^ 3 := by gcongr
      _ = _ := by ring

/-- The Feynman routing is measure preserving on the parameter–momentum
product: the translation may depend on the Feynman parameter. -/
theorem qed_euclidean_joint_routing
    (q : EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)) :
    MeasurePreserving
      (fun z : ℝ × EuclideanSpace ℝ (Fin 1 ⊕ Fin 3) => (z.1, z.2 + z.1 • q))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  let E := EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℝ × E → ℝ × E := fun z => (z.1, z.2 + z.1 • q)
  have hF : Measurable F := by dsimp [F]; fun_prop
  refine ⟨hF, ?_⟩
  change (ν.prod volume).map F = ν.prod volume
  ext s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), Measure.prod_apply hs]
  apply lintegral_congr
  intro x
  change volume ((fun k : E => k + x • q) ⁻¹' (Prod.mk x ⁻¹' s)) =
    volume (Prod.mk x ⁻¹' s)
  rw [← Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rw [(measurePreserving_add_right (volume : Measure E) (x • q)).map_eq]

abbrev QEDLoopMomentum := EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)

/-- The off-diagonal numerator in the original loop routing. -/
noncomputable def qedLoopNumerator (i j : Fin 3) (q k : QEDLoopMomentum) : ℝ :=
  4 * (k (Sum.inr i) * (k (Sum.inr j) + q (Sum.inr j)) +
    (k (Sum.inr i) + q (Sum.inr i)) * k (Sum.inr j))

/-- The pointwise combined Euclidean kernel with the original routing. -/
noncomputable def qedPVUnshiftedOffDiagonal
    (i j : Fin 3) (q : QEDLoopMomentum) (M : ℝ) (z : ℝ × QEDLoopMomentum) : ℝ :=
  qedLoopNumerator i j q z.2 * qedPVInverseSquare
    (z.1 * ‖z.2 + q‖ ^ 2 + (1 - z.1) * ‖z.2‖ ^ 2) M

set_option maxHeartbeats 650000 in
/-- Absolute integrability of the unshifted, unsymmetrized off-diagonal
Pauli–Villars combination in the parameter and all four Euclidean momenta. -/
theorem qed_euclidean_unshifted_pv_joint_integrable (i j : Fin 3)
    (q : QEDLoopMomentum) (hq : q ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    Integrable (qedPVUnshiftedOffDiagonal i j q M)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  let N : ℝ × QEDLoopMomentum → ℝ := fun z => qedLoopNumerator i j q (z.2 - z.1 • q)
  have hN : Measurable N := by
    dsimp [N, qedLoopNumerator]
    have hc (k : Fin 1 ⊕ Fin 3) : Continuous (fun l : QEDLoopMomentum => l k) :=
      PiLp.continuous_apply 2 _ k
    exact (((hc _).comp (continuous_snd.sub (continuous_fst.smul continuous_const))).mul
      (((hc _).comp (continuous_snd.sub (continuous_fst.smul continuous_const))).add_const _)
      |>.add ((((hc _).comp (continuous_snd.sub (continuous_fst.smul continuous_const))).add_const _).mul
        ((hc _).comp (continuous_snd.sub (continuous_fst.smul continuous_const)))) |>.const_mul 4).measurable
  have hbound (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (l : QEDLoopMomentum) :
      ‖N (x, l)‖ ≤ (8 + 8 * ‖q‖) * (‖l‖ ^ 2 + x * (1 - x) * ‖q‖ ^ 2 + ‖l‖) := by
    let a := l (Sum.inr i)
    let b := l (Sum.inr j)
    let c := q (Sum.inr i)
    let d := q (Sum.inr j)
    let w := x * (1 - x)
    have hw : 0 ≤ w := mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)
    have hab : ‖a * b‖ ≤ ‖l‖ ^ 2 := by
      rw [norm_mul, pow_two]
      exact mul_le_mul (PiLp.norm_apply_le l _) (PiLp.norm_apply_le l _) (norm_nonneg _) (norm_nonneg _)
    have hcd : ‖c * d‖ ≤ ‖q‖ ^ 2 := by
      rw [norm_mul, pow_two]
      exact mul_le_mul (PiLp.norm_apply_le q _) (PiLp.norm_apply_le q _) (norm_nonneg _) (norm_nonneg _)
    have hadbc : ‖a * d + b * c‖ ≤ 2 * ‖l‖ * ‖q‖ := by
      calc
        _ ≤ ‖a * d‖ + ‖b * c‖ := norm_add_le _ _
        _ ≤ ‖l‖ * ‖q‖ + ‖l‖ * ‖q‖ := by
          simp only [norm_mul]
          exact add_le_add
            (mul_le_mul (PiLp.norm_apply_le l _) (PiLp.norm_apply_le q _) (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul (PiLp.norm_apply_le l _) (PiLp.norm_apply_le q _) (norm_nonneg _) (norm_nonneg _))
        _ = _ := by ring
    have hxl : ‖1 - 2 * x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have heq : N (x, l) = 8 * (a * b) + (4 * (1 - 2 * x)) * (a * d + b * c) - (8 * w) * (c * d) := by
      dsimp [N, qedLoopNumerator, a, b, c, d, w]
      ring
    rw [heq]
    calc
      _ ≤ (‖8 * (a * b)‖ + ‖(4 * (1 - 2 * x)) * (a * d + b * c)‖) +
          ‖(8 * w) * (c * d)‖  := by
        apply (norm_sub_le (8 * (a * b) + (4 * (1 - 2 * x)) * (a * d + b * c))
          ((8 * w) * (c * d))).trans
        exact add_le_add (norm_add_le (8 * (a * b)) ((4 * (1 - 2 * x)) * (a * d + b * c))) le_rfl
      _ ≤ (8 * ‖l‖ ^ 2 + (4 * 1) * (2 * ‖l‖ * ‖q‖)) + (8 * w) * ‖q‖ ^ 2 := by
        simp only [norm_mul, show ‖(8 : ℝ)‖ = 8 by norm_num,
          show ‖(4 : ℝ)‖ = 4 by norm_num, Real.norm_of_nonneg hw]
        rw [← norm_mul a b, ← norm_mul c d]
        gcongr
      _ ≤ _ := by
        change _ ≤ (8 + 8 * ‖q‖) * (‖l‖ ^ 2 + w * ‖q‖ ^ 2 + ‖l‖)
        nlinarith [mul_nonneg (norm_nonneg q) (sq_nonneg ‖l‖),
          mul_nonneg (norm_nonneg q) (mul_nonneg hw (sq_nonneg ‖q‖)), norm_nonneg l]
  have hJ := qed_centered_pv_joint_integrable N hN
    (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hq)) hM hbound
  have hC := (qed_euclidean_joint_routing q).integrable_comp_of_integrable hJ
  convert hC using 1
  funext z
  dsimp [qedPVUnshiftedOffDiagonal, N, Function.comp_def]
  rw [add_sub_cancel_right]
  have hf := qed_euclidean_feynman_shift z.2 q 0 z.1
  simp only [add_zero, zero_add] at hf
  rw [hf]

set_option maxHeartbeats 1400000 in
/-- Both Euclidean integration orders agree with the integral of the
translated and reflected component used in the radial Ward reduction. -/
theorem qed_euclidean_pv_fubini_radial {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (hq : 0 < qedPVQSq q) {M : ℝ} (hM : 0 ≤ M) :
    IntegrableOn (fun x => ∫ l, qedPVCenteredOffDiagonal i j q x M l) (Ioo (0 : ℝ) 1) ∧
    (∫ k : QEDLoopMomentum, ∫ x in Ioo (0 : ℝ) 1,
      qedPVUnshiftedOffDiagonal i j (Lorentz.Vector.equivEuclid 3 q) M (x, k)) =
    ∫ x in Ioo (0 : ℝ) 1, ∫ l, qedPVCenteredOffDiagonal i j q x M l := by
  let Q := Lorentz.Vector.equivEuclid 3 q
  have hQ : ‖Q‖ ^ 2 = qedPVQSq q := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hQne : Q ≠ 0 := by
    intro hh
    rw [hh, norm_zero] at hQ
    norm_num at hQ
    linarith
  let K := qedPVUnshiftedOffDiagonal i j Q M
  have hK := qed_euclidean_unshifted_pv_joint_integrable i j Q hQne hM
  have heq : (fun x => ∫ k, K (x, k)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x => ∫ l, qedPVCenteredOffDiagonal i j q x M l := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hK.prod_right_ae] with x hx hxK
    let F : QEDLoopMomentum → ℝ := fun l =>
      qedLoopNumerator i j Q (l - x • Q) *
        qedPVInverseSquare (‖l‖ ^ 2 + x * (1 - x) * qedPVQSq q) M
    have hF (l : QEDLoopMomentum) : F l = K (x, l - x • Q) := by
      dsimp only [F, K, qedPVUnshiftedOffDiagonal]
      have hf := qed_euclidean_feynman_shift (l - x • Q) Q 0 x
      simp only [add_zero, zero_add, sub_add_cancel] at hf
      rw [hf, hQ]
    have hFa : F = fun l => K (x, l + -(x • Q)) := by
      funext l
      rw [hF, sub_eq_add_neg]
    have hFi : Integrable F := by
      rw [hFa]
      have hShift : MeasurePreserving (fun l : QEDLoopMomentum => l + -(x • Q))
          volume volume := measurePreserving_add_right volume (-(x • Q))
      exact hShift.integrable_comp_of_integrable (g := fun l : QEDLoopMomentum => K (x, l)) hxK
    have hNeg : MeasurePreserving (fun l : QEDLoopMomentum => -l) volume volume :=
      Measure.measurePreserving_neg (volume : Measure QEDLoopMomentum)
    have hFr : Integrable (fun l : QEDLoopMomentum => F (-l)) :=
      hNeg.integrable_comp_of_integrable (g := F) hFi
    have hFint : (∫ l, F l) = ∫ l, K (x, l) := by
      rw [hFa]
      exact integral_add_right_eq_self (fun l => K (x, l)) (-(x • Q))
    have havg (l : QEDLoopMomentum) : qedPVCenteredOffDiagonal i j q x M l =
        (2 : ℝ)⁻¹ * (F l + F (-l)) := by
      have htrace := qed_euclidean_shifted_trace_matches hij
        ((Lorentz.Vector.equivEuclid 3).symm l) q x
      dsimp only at htrace
      rw [qedPVCenteredOffDiagonal, ← htrace]
      have hc (a : Fin 1 ⊕ Fin 3) : (Lorentz.Vector.equivEuclid 3).symm l a = l a := rfl
      simp_rw [hc]
      dsimp [F, qedLoopNumerator, Q]
      rw [norm_neg]
      ring
    simp_rw [havg]
    rw [integral_const_mul, integral_add hFi hFr, integral_neg_eq_self, hFint]
    ring
  refine ⟨hK.integral_prod_left.congr heq, ?_⟩
  exact (integral_prod_symm K hK).symm.trans ((integral_prod K hK).trans (integral_congr_ae heq))

/-- The original Euclidean propagator pair, summed over the three species
with coefficients 1, −2, 1 before any unbounded integration. -/
noncomputable def qedPVOriginalEuclidean (i j : Fin 3) (q : QEDLoopMomentum)
    (M : ℝ) (k : QEDLoopMomentum) : ℝ :=
  let G := fun s => 1 / ((‖k + q‖ ^ 2 + s) * (‖k‖ ^ 2 + s))
  qedLoopNumerator i j q k * (G 0 - 2 * G M + G (2 * M))

set_option maxHeartbeats 650000 in
/-- The Feynman parameter gives the original Pauli–Villars propagator
combination at each momentum away from the two massless poles. -/
theorem qed_euclidean_pv_combine (i j : Fin 3) (k q : QEDLoopMomentum)
    (hk : k ≠ 0) (hkq : k + q ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    (∫ x in Ioo (0 : ℝ) 1, qedPVUnshiftedOffDiagonal i j q M (x, k)) =
      qedPVOriginalEuclidean i j q M k := by
  let A : ℝ := ‖k + q‖ ^ 2
  let B : ℝ := ‖k‖ ^ 2
  let F (s x : ℝ) := 1 / (x * (A + s) + (1 - x) * (B + s)) ^ 2
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have ha : 0 < A := sq_pos_of_pos (norm_pos_iff.mpr hkq)
  have hb : 0 < B := sq_pos_of_pos (norm_pos_iff.mpr hk)
  have hi (s : ℝ) (hs : 0 ≤ s) : Integrable (F s) μ := by
    let D := fun x : ℝ => x * (A + s) + (1 - x) * (B + s)
    have hD : Continuous D := by dsimp [D]; fun_prop
    have hpos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < D x := by
      dsimp [D]
      rcases hx.1.eq_or_lt with heq | hlt
      · simp [← heq, add_pos_of_pos_of_nonneg hb hs]
      · exact add_pos_of_pos_of_nonneg
          (mul_pos hlt (add_pos_of_pos_of_nonneg ha hs))
          (mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hb.le hs))
    have hcont : ContinuousOn (F s) (Icc (0 : ℝ) 1) := by
      change ContinuousOn (fun x => 1 / D x ^ 2) _
      apply continuousOn_const.div (hD.pow 2).continuousOn
      intro x hx
      change D x ^ 2 ≠ 0
      exact pow_ne_zero 2 (hpos x hx).ne'
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hval (s : ℝ) (hs : 0 ≤ s) :
      (∫ x, F s x ∂μ) = 1 / ((A + s) * (B + s)) := by
    rw [show (∫ x, F s x ∂μ) = ∫ x in (0 : ℝ)..1, F s x from
      (intervalIntegral.integral_of_le zero_le_one).trans integral_Ioc_eq_integral_Ioo |>.symm]
    exact scalar_bubble_combine_propagators (A + s) (B + s) (by positivity) (by positivity)
  have h₂ : (0 : ℝ) ≤ 2 * M := by positivity
  have hK (x : ℝ) : qedPVUnshiftedOffDiagonal i j q M (x, k) =
      qedLoopNumerator i j q k * ((F 0 x - 2 * F M x) + F (2 * M) x) := by
    change qedLoopNumerator i j q k *
      qedPVInverseSquare (x * A + (1 - x) * B) M = _
    unfold qedPVInverseSquare F
    rw [show x * (A + M) + (1 - x) * (B + M) = x * A + (1 - x) * B + M by ring,
      show x * (A + 2 * M) + (1 - x) * (B + 2 * M) = x * A + (1 - x) * B + 2 * M by ring]
    simp only [add_zero]
    ring
  simp_rw [hK]
  have hsub : Integrable (fun x => F 0 x - 2 * F M x) μ :=
    (hi 0 le_rfl).sub ((hi M hM).const_mul 2)
  rw [integral_const_mul, integral_add hsub (hi _ h₂),
    integral_sub (f := F 0) (g := fun x => 2 * F M x) (hi 0 le_rfl) ((hi M hM).const_mul 2),
    integral_const_mul,
    hval 0 le_rfl, hval M hM, hval _ h₂]
  rfl

/-- The full, unsubtracted Euclidean loop is absolutely integrable after
combining the three Pauli–Villars species. Its value is the integral of the
centered off-diagonal radial component. -/
theorem qed_euclidean_pv_original_radial {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (hq : 0 < qedPVQSq q) {M : ℝ} (hM : 0 ≤ M) :
    Integrable (qedPVOriginalEuclidean i j (Lorentz.Vector.equivEuclid 3 q) M) ∧
    (∫ k, qedPVOriginalEuclidean i j (Lorentz.Vector.equivEuclid 3 q) M k) =
      ∫ x in Ioo (0 : ℝ) 1, ∫ l, qedPVCenteredOffDiagonal i j q x M l := by
  let Q := Lorentz.Vector.equivEuclid 3 q
  have hQ : ‖Q‖ ^ 2 = qedPVQSq q := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have hQne : Q ≠ 0 := fun h => by rw [h, norm_zero, zero_pow (by decide)] at hQ; linarith
  let K := qedPVUnshiftedOffDiagonal i j Q M
  have hK := qed_euclidean_unshifted_pv_joint_integrable i j Q hQne hM
  have hAE : (fun k => ∫ x in Ioo (0 : ℝ) 1, K (x, k)) =ᵐ[volume]
      qedPVOriginalEuclidean i j Q M := by
    filter_upwards [Measure.ae_ne volume (0 : QEDLoopMomentum), Measure.ae_ne volume (-Q)]
      with k hk hkq
    exact qed_euclidean_pv_combine i j k Q hk (mt eq_neg_of_add_eq_zero_left hkq) hM
  exact ⟨hK.integral_prod_right.congr hAE,
    (integral_congr_ae hAE).symm.trans (qed_euclidean_pv_fubini_radial hij q hq hM).2⟩

/-- Euclidean energy and spatial coordinates carry the product Lebesgue measure. -/
noncomputable def qedEnergySpaceCoordinates :
    ℝ × (Fin 3 → ℝ) ≃ᵐ QEDLoopMomentum :=
  ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm.prodCongr
      (MeasurableEquiv.refl (Fin 3 → ℝ))).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1 ⊕ Fin 3 => ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 ((Fin 1 ⊕ Fin 3) → ℝ)))

theorem qed_energy_space_coordinates_preserving :
    MeasurePreserving qedEnergySpaceCoordinates := by
  exact (PiLp.volume_preserving_toLp (Fin 1 ⊕ Fin 3)).comp
    ((volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 1 ⊕ Fin 3 => ℝ)).comp
      ((volume_preserving_funUnique (Fin 1) ℝ).symm.prod (MeasurePreserving.id volume)))

/-- The two spatial momenta where one massless energy vanishes lie in a
pair of singletons, hence are negligible for Lebesgue integration. -/
theorem qed_massless_spatial_exceptional_null (q : Fin 3 → ℝ) :
    ∀ᵐ k : Fin 3 → ℝ ∂volume, k ≠ 0 ∧ k + q ≠ 0 := by
  filter_upwards [Measure.ae_ne volume (0 : Fin 3 → ℝ), Measure.ae_ne volume (-q)] with k hk hkq
  exact ⟨hk, mt eq_neg_of_add_eq_zero_left hkq⟩

/-- The energy boundary value is taken at fixed spatial momentum. The
spatial integral is formed only after this limit. -/
noncomputable def qedPVSpacelikeEnergyFirst
    (i j : Fin 3) (q : Lorentz.Vector) (M : ℝ) (k : Fin 3 → ℝ) : ℂ :=
  let Q := Lorentz.Vector.equivEuclid 3 q
  Complex.I * (↑(∫ t : ℝ, qedPVOriginalEuclidean i j Q M (qedEnergySpaceCoordinates (t, k))) : ℂ)

/-- The prescription-free Euclidean energy representation integrated over
spatial momentum gives the same scalar component as the radial reduction. -/
theorem qed_euclidean_energy_first_radial {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (hq : 0 < qedPVQSq q) {M : ℝ} (hM : 0 ≤ M) :
    Integrable (qedPVSpacelikeEnergyFirst i j q M) ∧
    (∫ k, qedPVSpacelikeEnergyFirst i j q M k) =
      Complex.I * (↑(∫ x in Ioo (0 : ℝ) 1, ∫ l,
        qedPVCenteredOffDiagonal i j q x M l) : ℂ) := by
  let Q := Lorentz.Vector.equivEuclid 3 q
  let F := qedPVOriginalEuclidean i j Q M
  obtain ⟨hF, hRad⟩ := qed_euclidean_pv_original_radial hij q hq hM
  have hF' := qed_energy_space_coordinates_preserving.integrable_comp_of_integrable hF
  have hInt := hF'.integral_prod_right
  have heq := (integral_prod_symm _ hF').symm.trans
    (qed_energy_space_coordinates_preserving.integral_comp' F)
  refine ⟨hInt.ofReal.const_mul Complex.I, ?_⟩
  unfold qedPVSpacelikeEnergyFirst
  rw [integral_const_mul, integral_complex_ofReal]
  exact congrArg (fun r : ℝ => Complex.I * (r : ℂ)) (heq.trans hRad)

private theorem qed_real_energy_species_integrable (N : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun t : ℝ => N / ((t ^ 2 + a) * (t ^ 2 + b))) := by
  let c := min 1 a
  have hc : 0 < c := lt_min zero_lt_one ha
  have hca : c ≤ a := min_le_right _ _
  have hc1 : c ≤ 1 := min_le_left _ _
  let g : ℝ → ℝ := fun t => (‖N‖ / (c * b)) * (1 + t ^ 2)⁻¹
  have hg : Integrable g := integrable_inv_one_add_sq.const_mul _
  have hd : Continuous (fun t : ℝ => (t ^ 2 + a) * (t ^ 2 + b)) := by fun_prop
  have hn : Continuous (fun t : ℝ => N / ((t ^ 2 + a) * (t ^ 2 + b))) :=
    continuous_const.div hd (fun t => by
      change (t ^ 2 + a) * (t ^ 2 + b) ≠ 0
      exact (mul_pos (add_pos_of_nonneg_of_pos (sq_nonneg t) ha)
        (add_pos_of_nonneg_of_pos (sq_nonneg t) hb)).ne')
  refine hg.mono' hn.aestronglyMeasurable (ae_of_all _ ?_)
  intro t
  rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (t ^ 2 + a) * (t ^ 2 + b))]
  have hprod : c * (1 + t ^ 2) ≤ t ^ 2 + a := by
    nlinarith [mul_le_mul_of_nonneg_right hc1 (sq_nonneg t)]
  have hden : (c * b) * (1 + t ^ 2) ≤ (t ^ 2 + a) * (t ^ 2 + b) := by
    rw [show c * b * (1 + t ^ 2) = (c * (1 + t ^ 2)) * b by ring]
    gcongr
    exact le_add_of_nonneg_left (sq_nonneg t)
  change _ ≤ ‖N‖ / (c * b) * (1 + t ^ 2)⁻¹
  rw [← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left (norm_nonneg N) (by positivity) hden

/-- The original fermion pair in the frame with zero external energy.
The mass argument is squared mass. Both propagators carry the same +iε. -/
noncomputable def qedSpacelikeSpeciesEnergy
    (i j : Fin 3) (q : Lorentz.Vector) (s : ℝ) (k : Fin 3 → ℝ) (ε t : ℝ) : ℂ :=
  let Q := Lorentz.Vector.equivEuclid 3 q
  let a := (∑ n : Fin 3, k n ^ 2) + s
  let b := (∑ n : Fin 3, (k n + q (Sum.inr n)) ^ 2) + s
  let N := qedLoopNumerator i j Q (qedEnergySpaceCoordinates (0, k))
  qedTwoPropagatorEnergy N a b ε t

set_option maxHeartbeats 650000 in
/-- For almost every spatial momentum, the real-axis energy integral of the
Pauli–Villars sum tends to its Wick-rotated representation. -/
theorem qed_spacelike_pv_energy_boundary_ae (i j : Fin 3)
    (q : Lorentz.Vector) (hqTime : q (Sum.inl 0) = 0) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᵐ k : Fin 3 → ℝ ∂volume,
      Tendsto (fun ε : ℝ => ∫ t : ℝ, qedSpacelikeSpeciesEnergy i j q 0 k ε t -
        2 * qedSpacelikeSpeciesEnergy i j q M k ε t +
        qedSpacelikeSpeciesEnergy i j q (2 * M) k ε t)
        (𝓝[>] 0) (𝓝 (qedPVSpacelikeEnergyFirst i j q M k)) := by
  let qs : Fin 3 → ℝ := fun n => q (Sum.inr n)
  filter_upwards [qed_massless_spatial_exceptional_null qs] with k hk
  let Q := Lorentz.Vector.equivEuclid 3 q
  let a := ∑ n : Fin 3, k n ^ 2
  let b := ∑ n : Fin 3, (k n + qs n) ^ 2
  let N := qedLoopNumerator i j Q (qedEnergySpaceCoordinates (0, k))
  have hsquare (v : Fin 3 → ℝ) (hv : v ≠ 0) : 0 < ∑ n, v n ^ 2 := by
    have hex : ∃ n, v n ≠ 0 := by
      by_contra! hh
      apply hv
      funext n
      exact hh n
    obtain ⟨n, hn⟩ := hex
    exact (sq_pos_of_ne_zero hn).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ n))
  have ha : 0 < a := hsquare k hk.1
  have hb : 0 < b := hsquare (k + qs) hk.2
  let G (s t : ℝ) : ℝ := N / ((t ^ 2 + (a + s)) * (t ^ 2 + (b + s)))
  have hi (s : ℝ) (hs : 0 ≤ s) : Integrable (G s) :=
    qed_real_energy_species_integrable N (add_pos_of_pos_of_nonneg ha hs) (add_pos_of_pos_of_nonneg hb hs)
  have htwo : 0 ≤ 2 * M := by positivity
  have hlim (s : ℝ) (hs : 0 ≤ s) :
      Tendsto (fun ε : ℝ => ∫ t : ℝ, qedSpacelikeSpeciesEnergy i j q s k ε t)
        (𝓝[>] 0) (𝓝 (Complex.I * (↑(∫ t : ℝ, G s t) : ℂ))) := by
    have hw := qed_two_propagator_feynman_boundary (N : ℂ)
      (add_pos_of_pos_of_nonneg ha hs) (add_pos_of_pos_of_nonneg hb hs)
    have he (t : ℝ) : qedTwoPropagatorEnergy (N : ℂ) (a + s) (b + s) 0 (t * Complex.I) =
        (G s t : ℂ) := by
      rw [qed_two_propagator_imag_axis]
      simp [G]
    simp_rw [he, integral_complex_ofReal] at hw
    exact hw
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hreg (ε : ℝ) (he : 0 < ε) (s : ℝ) :
      Integrable (qedSpacelikeSpeciesEnergy i j q s k ε) :=
    (qed_two_propagator_wick (N : ℂ) (a + s) (b + s) ε he).1
  have hsum := ((hlim 0 le_rfl).sub ((hlim M hM).const_mul (2 : ℂ))).add (hlim _ htwo)
  have hsum' : Tendsto (fun ε : ℝ => ∫ t : ℝ,
      qedSpacelikeSpeciesEnergy i j q 0 k ε t - 2 * qedSpacelikeSpeciesEnergy i j q M k ε t +
        qedSpacelikeSpeciesEnergy i j q (2 * M) k ε t)
      (𝓝[>] 0) _ := hsum.congr' (by
    filter_upwards [hε] with ε hε
    have hsub : Integrable (fun t => qedSpacelikeSpeciesEnergy i j q 0 k ε t -
        2 * qedSpacelikeSpeciesEnergy i j q M k ε t) :=
      (hreg ε hε 0).sub ((hreg ε hε M).const_mul 2)
    rw [integral_add hsub (hreg ε hε (2 * M)),
      integral_sub (f := qedSpacelikeSpeciesEnergy i j q 0 k ε)
        (g := fun t => 2 * qedSpacelikeSpeciesEnergy i j q M k ε t)
        (hreg ε hε 0) ((hreg ε hε M).const_mul 2), integral_const_mul])
  have hpoint (t : ℝ) :
      qedPVOriginalEuclidean i j Q M (qedEnergySpaceCoordinates (t, k)) =
        G 0 t - 2 * G M t + G (2 * M) t := by
    have hA : ‖qedEnergySpaceCoordinates (t, k)‖ ^ 2 = t ^ 2 + a := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_one]
      rfl
    have hB : ‖qedEnergySpaceCoordinates (t, k) + Q‖ ^ 2 = t ^ 2 + b := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_one]
      have htime : (qedEnergySpaceCoordinates (t, k) + Q) (Sum.inl 0) = t := by
        change t + q (Sum.inl 0) = t
        rw [hqTime, add_zero]
      rw [htime]
      rfl
    have hNum : qedLoopNumerator i j Q (qedEnergySpaceCoordinates (t, k)) = N := rfl
    unfold qedPVOriginalEuclidean
    rw [hA, hB, hNum]
    dsimp [G]
    ring
  have hval : qedPVSpacelikeEnergyFirst i j q M k =
      Complex.I * (↑(∫ t : ℝ, G 0 t) : ℂ) -
        2 * (Complex.I * (↑(∫ t : ℝ, G M t) : ℂ)) +
        Complex.I * (↑(∫ t : ℝ, G (2 * M) t) : ℂ) := by
    unfold qedPVSpacelikeEnergyFirst
    change Complex.I * (↑(∫ t : ℝ,
      qedPVOriginalEuclidean i j Q M (qedEnergySpaceCoordinates (t, k))) : ℂ) = _
    simp_rw [hpoint]
    have hsub : Integrable (fun t => G 0 t - 2 * G M t) :=
      (hi 0 le_rfl).sub ((hi M hM).const_mul 2)
    rw [integral_add hsub (hi _ htwo), integral_sub (f := G 0)
      (g := fun t => 2 * G M t) (hi 0 le_rfl) ((hi M hM).const_mul 2), integral_const_mul]
    push_cast
    ring
  rw [hval]
  exact hsum'

/-- Remove the overall Wick Jacobian, divide by the loop measure convention
and extract the coefficient from a nonzero spatial off-diagonal component. -/
noncomputable def qedPVSpacelikeScalar (i j : Fin 3) (q : Lorentz.Vector) (M : ℝ) : ℝ :=
  (∫ k, qedPVSpacelikeEnergyFirst i j q M k).im /
    (2 * Real.pi) ^ 4 / -(q (Sum.inr i) * q (Sum.inr j))

/-- The reference-minus-target difference of the original energy-first
loop coefficients agrees with the charge-matching polarization. -/
theorem qed_spacelike_pv_subtraction {i j : Fin 3} (hij : i ≠ j)
    (q₀ q : Lorentz.Vector) (t : ℝ) {M : ℝ} (hM : 0 < M)
    (hq₀ : qedPVQSq q₀ = 1) (hq : qedPVQSq q = Real.exp (2 * t))
    (hoff₀ : q₀ (Sum.inr i) * q₀ (Sum.inr j) ≠ 0)
    (hoff : q (Sum.inr i) * q (Sum.inr j) ≠ 0) :
    qedPVSpacelikeScalar i j q₀ M - qedPVSpacelikeScalar i j q M =
      qedPVSubtractedPolarization t M := by
  have hp₀ : 0 < qedPVQSq q₀ := hq₀ ▸ zero_lt_one
  have hp : 0 < qedPVQSq q := hq ▸ Real.exp_pos _
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let F (p : Lorentz.Vector) (x : ℝ) := ∫ l, qedPVCenteredOffDiagonal i j p x M l
  let num (p : Lorentz.Vector) (x : ℝ) := F p x / (2 * Real.pi) ^ 4 /
    -(p (Sum.inr i) * p (Sum.inr j))
  have hInt (p : Lorentz.Vector) (hp : 0 < qedPVQSq p) : Integrable (num p) μ :=
    (((qed_euclidean_pv_fubini_radial hij p hp hM.le).1).div_const _).div_const _
  have hind (p : Lorentz.Vector) (hp : 0 < qedPVQSq p) :
      qedPVSpacelikeScalar i j p M = ∫ x, num p x ∂μ := by
    unfold qedPVSpacelikeScalar
    rw [(qed_euclidean_energy_first_radial hij p hp hM.le).2]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    unfold num
    rw [integral_div, integral_div]
  rw [hind q₀ hp₀, hind q hp, ← integral_sub (hInt q₀ hp₀) (hInt q hp)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := volume)] with x hx
  exact qed_euclidean_centered_pv_reference hij q₀ q t hx hM hq₀ hq hoff₀ hoff

/-- Reference matching of the energy-first loop gives the cubic beta
function for the massless one-loop running charge on its positive branch. -/
theorem qed_spacelike_pv_charge_beta {i j : Fin 3} (hij : i ≠ j)
    (q₀ q : Lorentz.Vector) (e₀ t : ℝ)
    (hq₀ : qedPVQSq q₀ = 1) (hq : qedPVQSq q = Real.exp (2 * t))
    (hoff₀ : q₀ (Sum.inr i) * q₀ (Sum.inr j) ≠ 0)
    (hoff : q (Sum.inr i) * q (Sum.inr j) ≠ 0)
    (hBranch : 0 < e₀⁻¹ ^ 2 - qedPolarizationLog t) :
    Tendsto (fun M => (Real.sqrt (e₀⁻¹ ^ 2 -
      (qedPVSpacelikeScalar i j q₀ M - qedPVSpacelikeScalar i j q M)))⁻¹)
      atTop (𝓝 (qedOneLoopCharge e₀ t)) ∧
    HasDerivAt (qedOneLoopCharge e₀)
      ((qedOneLoopCharge e₀ t) ^ 3 / (12 * Real.pi ^ 2)) t := by
  obtain ⟨_, hlim, hβ⟩ := qed_pv_charge_limit_beta e₀ t hBranch
  refine ⟨hlim.congr' ?_, hβ⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  unfold qedPVRunningCharge
  rw [qed_spacelike_pv_subtraction hij q₀ q t hM hq₀ hq hoff₀ hoff]

end Coelestis.QuantumFieldTheory
