import Coelestis.QuantumFieldTheory.QEDSpacelikeLoopAssembly

/-!
# QF-13 draft · Exchanging the spacelike one-loop prescription and spatial integration

For a massless off-diagonal spinor loop with zero external energy, the
three Pauli–Villars species have squared masses 0, M and 2M and weights
1, −2 and 1. At finite M, first integrate real Lorentzian energy against
the common +iε prescription. The resulting function of spatial momentum
is integrable for ε > 0. Its integral converges to the integral of the
energy boundary value. Wick rotation, an exact majorant from the
zero-prescription Euclidean Pauli–Villars kernel, and dominated
convergence justify this order of integration. Reference subtraction
recovers the polarization used in the one-loop charge and beta function.
The Lorentzian integral here is iterated, with energy first.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

/-- The finite-prescription Pauli–Villars integral over real energy at fixed
spatial momentum. -/
noncomputable def qedPVSpacelikeRegulatedEnergyFirst
    (i j : Fin 3) (q : Lorentz.Vector) (M ε : ℝ) (k : Fin 3 → ℝ) : ℂ :=
  ∫ t : ℝ, qedSpacelikeSpeciesEnergy i j q 0 k ε t -
    2 * qedSpacelikeSpeciesEnergy i j q M k ε t +
    qedSpacelikeSpeciesEnergy i j q (2 * M) k ε t

private def qedPrescriptionDen (a ε : ℝ) : ℂ :=
  (a : ℂ) - (ε : ℂ) * Complex.I

private noncomputable def qedPrescriptionPair (A B M : ℂ) : ℂ :=
  1 / (A * B) - 2 / ((A + M) * (B + M)) + 1 / ((A + 2 * M) * (B + 2 * M))

/-- The second mass difference is a sum of three terms with nonnegative
real counterparts. This lets the zero-prescription kernel provide the majorant. -/
private theorem qed_prescription_pair_expand (A B M : ℂ)
    (ha : A ≠ 0) (hb : B ≠ 0) (ha₁ : A + M ≠ 0) (hb₁ : B + M ≠ 0)
    (ha₂ : A + 2 * M ≠ 0) (hb₂ : B + 2 * M ≠ 0) :
    qedPrescriptionPair A B M =
      2 * M ^ 2 / (A * (A + M) * (A + 2 * M) * B) +
      2 * M ^ 2 / ((A + M) * (A + 2 * M) * B * (B + M)) +
      2 * M ^ 2 / ((A + 2 * M) * B * (B + M) * (B + 2 * M)) := by
  unfold qedPrescriptionPair
  field_simp
  ring

private theorem qed_prescription_den_lower (a ε : ℝ) : a ≤ ‖qedPrescriptionDen a ε‖ := by
  have h := Complex.abs_re_le_norm (qedPrescriptionDen a ε)
  have hre : (qedPrescriptionDen a ε).re = a := by
    simp [qedPrescriptionDen, Complex.mul_re]
  rw [hre] at h
  exact (le_abs_self a).trans h

set_option maxHeartbeats 800000 in
private theorem qed_prescription_pair_bound {A B M : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hM : 0 ≤ M) (ε : ℝ) :
    ‖qedPrescriptionPair (qedPrescriptionDen A ε) (qedPrescriptionDen B ε) M‖ ≤
      ‖qedPrescriptionPair (A : ℂ) (B : ℂ) (M : ℂ)‖ := by
  let a := qedPrescriptionDen A ε
  let b := qedPrescriptionDen B ε
  let m : ℂ := M
  have hshift (c s : ℝ) : qedPrescriptionDen c ε + (s : ℂ) = qedPrescriptionDen (c+s) ε := by
    simp only [qedPrescriptionDen, Complex.ofReal_add]
    ring
  have ha : A ≤ ‖a‖ := qed_prescription_den_lower _ _
  have hb : B ≤ ‖b‖ := qed_prescription_den_lower _ _
  have ha₁ : A + M ≤ ‖a + m‖ := by
    change A + M ≤ ‖qedPrescriptionDen A ε + (M : ℂ)‖
    rw [hshift]
    exact qed_prescription_den_lower _ _
  have hb₁ : B + M ≤ ‖b + m‖ := by
    change B + M ≤ ‖qedPrescriptionDen B ε + (M : ℂ)‖
    rw [hshift]
    exact qed_prescription_den_lower _ _
  have ha₂ : A + 2 * M ≤ ‖a + 2 * m‖ := by
    change A + 2 * M ≤ ‖qedPrescriptionDen A ε + 2 * (M : ℂ)‖
    rw [← show ((2 * M : ℝ) : ℂ) = 2 * (M : ℂ) by push_cast; rfl, hshift]
    exact qed_prescription_den_lower _ _
  have hb₂ : B + 2 * M ≤ ‖b + 2 * m‖ := by
    change B + 2 * M ≤ ‖qedPrescriptionDen B ε + 2 * (M : ℂ)‖
    rw [← show ((2 * M : ℝ) : ℂ) = 2 * (M : ℂ) by push_cast; rfl, hshift]
    exact qed_prescription_den_lower _ _
  change ‖qedPrescriptionPair a b m‖ ≤ _
  rw [qed_prescription_pair_expand a b m (norm_pos_iff.mp (hA.trans_le ha))
    (norm_pos_iff.mp (hB.trans_le hb))
    (norm_pos_iff.mp ((show 0 < A + M by positivity).trans_le ha₁))
    (norm_pos_iff.mp ((show 0 < B + M by positivity).trans_le hb₁))
    (norm_pos_iff.mp ((show 0 < A + 2 * M by positivity).trans_le ha₂))
    (norm_pos_iff.mp ((show 0 < B + 2 * M by positivity).trans_le hb₂))]
  rw [qed_prescription_pair_expand (A : ℂ) (B : ℂ) (M : ℂ)
    (by exact_mod_cast hA.ne') (by exact_mod_cast hB.ne')
    (by exact_mod_cast (show 0 < A + M by positivity).ne')
    (by exact_mod_cast (show 0 < B + M by positivity).ne')
    (by exact_mod_cast (show 0 < A + 2 * M by positivity).ne')
    (by exact_mod_cast (show 0 < B + 2 * M by positivity).ne')]
  let R : ℝ :=
    2 * M ^ 2 / (A * (A + M) * (A + 2 * M) * B) +
    2 * M ^ 2 / ((A + M) * (A + 2 * M) * B * (B + M)) +
    2 * M ^ 2 / ((A + 2 * M) * B * (B + M) * (B + 2 * M))
  let A' : ℂ := A
  let B' : ℂ := B
  have hR : 2 * m ^ 2 / (A' * (A' + m) * (A' + 2 * m) * B') +
      2 * m ^ 2 / ((A' + m) * (A' + 2 * m) * B' * (B' + m)) +
      2 * m ^ 2 / ((A' + 2 * m) * B' * (B' + m) * (B' + 2 * m)) = (R : ℂ) := by
    dsimp [A', B', m, R]
    push_cast
    rfl
  rw [hR, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ R by unfold R; positivity)]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_div, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by exact Complex.norm_natCast 2,
    show ‖m‖ = M by exact Complex.norm_of_nonneg hM]
  dsimp only [R]
  gcongr

private noncomputable def qedPVPrescribedEuclidean
    (i j : Fin 3) (q : QEDLoopMomentum) (M ε : ℝ) (k : QEDLoopMomentum) : ℂ :=
  (qedLoopNumerator i j q k : ℂ) *
    qedPrescriptionPair (qedPrescriptionDen (‖k‖ ^ 2) ε)
      (qedPrescriptionDen (‖k + q‖ ^ 2) ε) M

private theorem qed_prescribed_euclidean_zero
    (i j : Fin 3) (q : QEDLoopMomentum) (M : ℝ) (k : QEDLoopMomentum) :
    qedPVPrescribedEuclidean i j q M 0 k = (qedPVOriginalEuclidean i j q M k : ℂ) := by
  simp only [qedPVPrescribedEuclidean, qedPVOriginalEuclidean, qedPrescriptionPair,
    qedPrescriptionDen, Complex.ofReal_zero, zero_mul, sub_zero, add_zero]
  push_cast
  ring

private theorem qed_prescribed_euclidean_measurable
    (i j : Fin 3) (q : QEDLoopMomentum) (M ε : ℝ) :
    Measurable (qedPVPrescribedEuclidean i j q M ε) := by
  have hc (n : Fin 1 ⊕ Fin 3) : Continuous (fun l : QEDLoopMomentum => l n) :=
    PiLp.continuous_apply 2 _ n
  have hN : Measurable (qedLoopNumerator i j q) := by
    unfold qedLoopNumerator
    exact (((hc _).mul ((hc _).add_const _)).add (((hc _).add_const _).mul (hc _))
      |>.const_mul 4).measurable
  unfold qedPVPrescribedEuclidean qedPrescriptionPair qedPrescriptionDen
  fun_prop

private theorem qed_prescription_den_limit (a : ℝ) :
    Tendsto (qedPrescriptionDen a) (𝓝 0) (𝓝 (a : ℂ)) := by
  have hc : Continuous (qedPrescriptionDen a) :=
    continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
  have h : Tendsto (qedPrescriptionDen a) (𝓝 0) (𝓝 (qedPrescriptionDen a 0)) := hc.continuousAt
  have h0 : qedPrescriptionDen a 0 = (a : ℂ) := by simp [qedPrescriptionDen]
  rwa [h0] at h

private theorem qed_prescription_term_limit (A B : ℝ) (s n : ℂ)
    (ha : (A : ℂ) + s ≠ 0) (hb : (B : ℂ) + s ≠ 0) :
    Tendsto (fun ε : ℝ => n / ((qedPrescriptionDen A ε + s) * (qedPrescriptionDen B ε + s)))
      (𝓝 0) (𝓝 (n / (((A : ℂ) + s) * ((B : ℂ) + s)))) := by
  simp only [div_eq_mul_inv]
  have hDen := ((qed_prescription_den_limit A).add_const s).mul
    ((qed_prescription_den_limit B).add_const s)
  exact (hDen.inv₀ (mul_ne_zero ha hb)).const_mul n

private theorem qed_prescription_pair_limit {A B M : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hM : 0 ≤ M) :
    Tendsto (fun ε : ℝ => qedPrescriptionPair (qedPrescriptionDen A ε)
      (qedPrescriptionDen B ε) M) (𝓝 0)
      (𝓝 (qedPrescriptionPair (A : ℂ) (B : ℂ) M)) := by
  have h₀ : Tendsto (fun ε : ℝ => (1 : ℂ) / (qedPrescriptionDen A ε * qedPrescriptionDen B ε))
      (𝓝 0) (𝓝 (1 / ((A : ℂ) * (B : ℂ)))) := by
    have ha : (A : ℂ) + 0 ≠ 0 := by simpa only [add_zero] using Complex.ofReal_ne_zero.mpr hA.ne'
    have hb : (B : ℂ) + 0 ≠ 0 := by simpa only [add_zero] using Complex.ofReal_ne_zero.mpr hB.ne'
    simpa only [add_zero] using qed_prescription_term_limit A B 0 1 ha hb
  have hn (c s : ℝ) (h : 0 < c + s) : (c : ℂ) + (s : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr h.ne'
  have h₁ := qed_prescription_term_limit A B (M : ℂ) 2
    (hn A M (add_pos_of_pos_of_nonneg hA hM)) (hn B M (add_pos_of_pos_of_nonneg hB hM))
  have hs (c : ℝ) (hc : 0 < c) : (c : ℂ) + 2 * (M : ℂ) ≠ 0 := by
    rw [← show ((2 * M : ℝ) : ℂ) = 2 * (M : ℂ) by push_cast; rfl]
    exact hn c (2 * M) (add_pos_of_pos_of_nonneg hc (by positivity))
  have h₂ := qed_prescription_term_limit A B (2 * (M : ℂ)) 1 (hs A hA) (hs B hB)
  unfold qedPrescriptionPair
  exact (h₀.sub h₁).add h₂

private theorem qed_prescribed_euclidean_continuousAt
    (i j : Fin 3) (q : QEDLoopMomentum) {M : ℝ} (hM : 0 ≤ M)
    (k : QEDLoopMomentum) (hk : k ≠ 0) (hkq : k + q ≠ 0) :
    ContinuousAt (fun ε : ℝ => qedPVPrescribedEuclidean i j q M ε k) 0 := by
  change Tendsto (fun ε : ℝ => qedPVPrescribedEuclidean i j q M ε k)
    (𝓝 0) (𝓝 (qedPVPrescribedEuclidean i j q M 0 k))
  have hd (a : ℝ) : qedPrescriptionDen a 0 = (a : ℂ) := by simp [qedPrescriptionDen]
  have h := (qed_prescription_pair_limit (M := M)
    (sq_pos_of_pos (norm_pos_iff.mpr hk)) (sq_pos_of_pos (norm_pos_iff.mpr hkq)) hM).const_mul
      (qedLoopNumerator i j q k : ℂ)
  simpa only [qedPVPrescribedEuclidean, hd] using h

private theorem qed_prescription_wick_energy (i j : Fin 3)
    (q : Lorentz.Vector) (hqTime : q (Sum.inl 0) = 0)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) (k : Fin 3 → ℝ) :
    qedPVSpacelikeRegulatedEnergyFirst i j q M ε k =
      Complex.I * (∫ t : ℝ, qedPVPrescribedEuclidean i j
        (Lorentz.Vector.equivEuclid 3 q) M ε (qedEnergySpaceCoordinates (t, k))) := by
  let Q := Lorentz.Vector.equivEuclid 3 q
  let a := ∑ n : Fin 3, k n ^ 2
  let b := ∑ n : Fin 3, (k n + q (Sum.inr n)) ^ 2
  let N := qedLoopNumerator i j Q (qedEnergySpaceCoordinates (0, k))
  let F (s : ℝ) (t : ℝ) : ℂ := qedTwoPropagatorEnergy (N : ℂ) (a + s) (b + s) ε t
  let G (s : ℝ) (t : ℝ) : ℂ :=
    qedTwoPropagatorEnergy (N : ℂ) (a + s) (b + s) ε (t * Complex.I)
  have hW (s : ℝ) := qed_two_propagator_wick (N : ℂ) (a + s) (b + s) ε hε
  have hpoint (t : ℝ) :
      qedPVPrescribedEuclidean i j Q M ε (qedEnergySpaceCoordinates (t, k)) =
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
    unfold qedPVPrescribedEuclidean
    rw [hA, hB, hNum]
    unfold G
    simp only [qed_two_propagator_imag_axis, qedPrescriptionPair, qedPrescriptionDen,
      Complex.ofReal_add, Complex.ofReal_pow, add_zero,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hlinear (H : ℝ → ℝ → ℂ) (hH : ∀ s, Integrable (H s)) :
      (∫ t : ℝ, H 0 t - 2 * H M t + H (2 * M) t) =
        (∫ t : ℝ, H 0 t) - 2 * (∫ t : ℝ, H M t) + (∫ t : ℝ, H (2 * M) t) := by
    have hSub : Integrable (fun t => H 0 t - 2 * H M t) :=
      (hH 0).sub ((hH M).const_mul 2)
    rw [integral_add hSub (hH (2 * M)), integral_sub (f := H 0)
      (g := fun t => 2 * H M t) (hH 0) ((hH M).const_mul 2), integral_const_mul]
  change (∫ t : ℝ, F 0 t - 2 * F M t + F (2 * M) t) =
    Complex.I * (∫ t : ℝ, qedPVPrescribedEuclidean i j Q M ε (qedEnergySpaceCoordinates (t, k)))
  simp_rw [hpoint]
  rw [hlinear F (fun s => (hW s).1), hlinear G (fun s => (hW s).2.1)]
  have hIntegral (s : ℝ) : (∫ t : ℝ, F s t) = Complex.I * (∫ t : ℝ, G s t) := (hW s).2.2
  simp_rw [hIntegral]
  ring

/-- The spatial integral can be formed at positive ε before taking the
prescription limit, with the same value as the integrated energy boundary. -/
theorem qed_spacelike_pv_prescription_exchange {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (hqTime : q (Sum.inl 0) = 0)
    (hq : 0 < qedPVQSq q) {M : ℝ} (hM : 0 ≤ M) :
    (∀ ε : ℝ, 0 < ε → Integrable (qedPVSpacelikeRegulatedEnergyFirst i j q M ε)) ∧
    Tendsto (fun ε : ℝ => ∫ k, qedPVSpacelikeRegulatedEnergyFirst i j q M ε k)
      (𝓝[>] 0) (𝓝 (∫ k, qedPVSpacelikeEnergyFirst i j q M k)) := by
  let Q := Lorentz.Vector.equivEuclid 3 q
  let F := qedPVPrescribedEuclidean i j Q M
  let coord := qedEnergySpaceCoordinates
  have hMeas (ε : ℝ) : AEStronglyMeasurable (F ε) volume :=
    (qed_prescribed_euclidean_measurable i j Q M ε).aestronglyMeasurable
  have hZero : Integrable (F 0) := by
    have hReal : Integrable (fun k => (qedPVOriginalEuclidean i j Q M k : ℂ)) :=
      (qed_euclidean_pv_original_radial hij q hq hM).1.ofReal
    exact hReal.congr (ae_of_all _ fun k => (qed_prescribed_euclidean_zero i j Q M k).symm)
  have hBound (ε : ℝ) : ∀ᵐ k ∂volume, ‖F ε k‖ ≤ ‖F 0 k‖ := by
    filter_upwards [Measure.ae_ne volume (0 : QEDLoopMomentum), Measure.ae_ne volume (-Q)]
      with k hk hkq
    have hkq' : k + Q ≠ 0 := mt eq_neg_of_add_eq_zero_left hkq
    have ha : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
    have hb : 0 < ‖k + Q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hkq')
    simp only [F, qedPVPrescribedEuclidean, norm_mul, qedPrescriptionDen, Complex.ofReal_zero,
      zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (qed_prescription_pair_bound ha hb hM ε) (norm_nonneg _)
  have hInt (ε : ℝ) : Integrable (F ε) := hZero.mono (hMeas ε) (hBound ε)
  have hLim : Tendsto (fun ε : ℝ => ∫ k, F ε k) (𝓝[>] 0) (𝓝 (∫ k, F 0 k)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun k => ‖F 0 k‖)
      (Eventually.of_forall hMeas) (Eventually.of_forall hBound) hZero.norm ?_
    filter_upwards [Measure.ae_ne volume (0 : QEDLoopMomentum), Measure.ae_ne volume (-Q)]
      with k hk hkq
    exact (qed_prescribed_euclidean_continuousAt i j Q hM k hk
      (mt eq_neg_of_add_eq_zero_left hkq)).tendsto.mono_left nhdsWithin_le_nhds
  have hProd (ε : ℝ) :=
    qed_energy_space_coordinates_preserving.integrable_comp_of_integrable (hInt ε)
  have hFubini (ε : ℝ) :
      (∫ k : Fin 3 → ℝ, ∫ t : ℝ, F ε (coord (t, k))) = ∫ p, F ε p :=
    (integral_prod_symm _ (hProd ε)).symm.trans
      (qed_energy_space_coordinates_preserving.integral_comp' (F ε))
  have hEnergy (ε : ℝ) (hε : 0 < ε) :
      qedPVSpacelikeRegulatedEnergyFirst i j q M ε =
        fun k => Complex.I * (∫ t : ℝ, F ε (coord (t, k))) := by
    funext k
    exact qed_prescription_wick_energy i j q hqTime M hε k
  have hEnergyZero :
      qedPVSpacelikeEnergyFirst i j q M =
        fun k => Complex.I * (∫ t : ℝ, F 0 (coord (t, k))) := by
    funext k
    dsimp only [qedPVSpacelikeEnergyFirst, F, coord]
    simp_rw [qed_prescribed_euclidean_zero, integral_complex_ofReal]
    rfl
  refine ⟨fun ε hε => ?_, ?_⟩
  · rw [hEnergy ε hε]
    exact (hProd ε).integral_prod_right.const_mul Complex.I
  · rw [hEnergyZero, integral_const_mul, hFubini 0]
    refine (hLim.const_mul Complex.I).congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
    rw [hEnergy ε hε, integral_const_mul, hFubini]

/-- Remove the Wick Jacobian through the imaginary part, then use the
same loop measure and off-diagonal projection as at the prescription boundary. -/
noncomputable def qedPVSpacelikeRegulatedScalar
    (i j : Fin 3) (q : Lorentz.Vector) (M ε : ℝ) : ℝ :=
  (∫ k, qedPVSpacelikeRegulatedEnergyFirst i j q M ε k).im /
    (2 * Real.pi) ^ 4 / -(q (Sum.inr i) * q (Sum.inr j))

/-- At fixed Pauli–Villars scale the integrated Lorentzian loop gives the
reference-subtracted polarization after removing the energy prescription.
Taking the regulator-mass limit subsequently gives the running charge and
its one-loop beta function on the positive branch. -/
theorem qed_spacelike_pv_prescription_charge_beta {i j : Fin 3} (hij : i ≠ j)
    (q₀ q : Lorentz.Vector) (e₀ t : ℝ)
    (hqTime₀ : q₀ (Sum.inl 0) = 0) (hqTime : q (Sum.inl 0) = 0)
    (hq₀ : qedPVQSq q₀ = 1) (hq : qedPVQSq q = Real.exp (2 * t))
    (hoff₀ : q₀ (Sum.inr i) * q₀ (Sum.inr j) ≠ 0)
    (hoff : q (Sum.inr i) * q (Sum.inr j) ≠ 0)
    (hBranch : 0 < e₀⁻¹ ^ 2 - qedPolarizationLog t) :
    (∀ M : ℝ, 0 < M →
      Tendsto (fun ε => qedPVSpacelikeRegulatedScalar i j q₀ M ε -
        qedPVSpacelikeRegulatedScalar i j q M ε)
      (𝓝[>] 0) (𝓝 (qedPVSubtractedPolarization t M))) ∧
    Tendsto (qedPVRunningCharge e₀ t)
      atTop (𝓝 (qedOneLoopCharge e₀ t)) ∧
    HasDerivAt (qedOneLoopCharge e₀)
      ((qedOneLoopCharge e₀ t) ^ 3 / (12 * Real.pi ^ 2)) t := by
  obtain ⟨_, hCharge, hBeta⟩ := qed_pv_charge_limit_beta e₀ t hBranch
  refine ⟨?_, hCharge, hBeta⟩
  intro M hM
  rw [← qed_spacelike_pv_subtraction hij q₀ q t hM hq₀ hq hoff₀ hoff]
  have hScalar (p : Lorentz.Vector) (hpTime : p (Sum.inl 0) = 0) (hp : 0 < qedPVQSq p) :
      Tendsto (qedPVSpacelikeRegulatedScalar i j p M)
        (𝓝[>] 0) (𝓝 (qedPVSpacelikeScalar i j p M)) := by
    have h := (qed_spacelike_pv_prescription_exchange hij p hpTime hp hM.le).2
    unfold qedPVSpacelikeRegulatedScalar qedPVSpacelikeScalar
    exact ((Complex.continuous_im.continuousAt.tendsto.comp h).div_const _).div_const _
  exact (hScalar q₀ hqTime₀ (hq₀ ▸ zero_lt_one)).sub (hScalar q hqTime (hq ▸ Real.exp_pos _))

end Coelestis.QuantumFieldTheory
