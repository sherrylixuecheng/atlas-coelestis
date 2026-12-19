import Coelestis.QuantumFieldTheory.QEDPolarizationTransverseReduction

/-!
# QF-13 draft · Euclidean one-loop Ward identity with Pauli–Villars subtraction

Use the angularly reduced, shifted Euclidean fermion-loop numerator, with the
charge squared factored out and loop measure `d⁴ℓ/(2π)⁴`. For squared mass
`s` and Feynman weight `w = x(1-x)`, the denominator is
`(u+s+w Q²)²` in squared radius `u`. The even spin trace has the
`8 ℓᵢℓⱼ` and `-8w qᵢqⱼ` terms and metric term
`4 δᵢⱼ(-u+w Q²-s)`. Its centered Euclidean angular mean uses
`⟨ℓᵢℓⱼ⟩ = δᵢⱼ u/4`. This spin numerator and angular average are the
starting point; the theorem does not perform a Wick rotation or move the
loop momentum in a divergent integral.

The massless species and the two auxiliary species have squared masses
`0, M, 2M` and weights `1, -2, 1`. The longitudinal radial remainder
is a boundary term. Its linearly divergent and constant parts cancel
among the species, yielding the Ward identity at fixed Feynman parameter.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

/-- Euclidean squared magnitude of the four external components. -/
noncomputable def qedPVQSq (q : Lorentz.Vector) : ℝ :=
  ∑ k : Fin 1 ⊕ Fin 3, q k ^ 2

/-- Radial integrand of a single fermion species after angular averaging.
The angular measure in squared radius is `π² u du`. -/
noncomputable def qedPVSpeciesDensity (q : Lorentz.Vector)
    (i j : Fin 1 ⊕ Fin 3) (w s u : ℝ) : ℝ :=
  let δ : ℝ := if i = j then 1 else 0
  4 * (δ * (-u / 2 + w * qedPVQSq q - s) - 2 * w * q i * q j) *
    u / (u + (s + w * qedPVQSq q)) ^ 2

/-- Component of the centered, angularly reduced single-species loop at cutoff `Λ`. -/
noncomputable def qedPVSpeciesCutoff (q : Lorentz.Vector)
    (i j : Fin 1 ⊕ Fin 3) (w s Λ : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..Λ, qedPVSpeciesDensity q i j w s u) / (16 * Real.pi ^ 2)

/-- The common-cutoff Pauli–Villars combination, before the cutoff is removed. -/
noncomputable def qedPVPolarizationCutoff (q : Lorentz.Vector)
    (i j : Fin 1 ⊕ Fin 3) (w M Λ : ℝ) : ℝ :=
  qedPVSpeciesCutoff q i j w 0 Λ - 2 * qedPVSpeciesCutoff q i j w M Λ +
    qedPVSpeciesCutoff q i j w (2 * M) Λ

/-- The scalar radial combination at a given cutoff. -/
noncomputable def qedPVRadialCutoff (D M Λ : ℝ) : ℝ :=
  qedRadialPolarization D Λ - 2 * qedRadialPolarization (M + D) Λ +
    qedRadialPolarization (2 * M + D) Λ

/-- Its limit as the common radial cutoff is removed at fixed regulator masses. -/
noncomputable def qedPVRadial (D M : ℝ) : ℝ :=
  (Real.log (M + D) - Real.log D) -
    (Real.log (2 * M + D) - Real.log (M + D))

/-- The single-species integral contains a transverse term and an explicit
metric boundary term. -/
theorem qed_pv_species_cutoff_eval (q : Lorentz.Vector) (i j : Fin 1 ⊕ Fin 3)
    (w s : ℝ) {Λ : ℝ} (hD : 0 < s + w * qedPVQSq q) (hΛ : 0 ≤ Λ) :
    qedPVSpeciesCutoff q i j w s Λ =
      (1 / (2 * Real.pi ^ 2)) * w *
        ((if i = j then 1 else 0) * qedPVQSq q - q i * q j) *
        qedRadialPolarization (s + w * qedPVQSq q) Λ -
      (if i = j then 1 else 0) / (8 * Real.pi ^ 2) *
        (Λ ^ 2 / (Λ + (s + w * qedPVQSq q))) := by
  let D := s + w * qedPVQSq q
  let δ : ℝ := if i = j then 1 else 0
  let C := 8 * w * (δ * qedPVQSq q - q i * q j)
  let g (u : ℝ) := u / (u + D) ^ 2
  let b (u : ℝ) := u * (u + 2 * D) / (u + D) ^ 2
  let B (u : ℝ) := u ^ 2 / (u + D)
  have hden (u : ℝ) (hu : u ∈ Icc 0 Λ) : 0 < u + D :=
    add_pos_of_nonneg_of_pos hu.1 hD
  have hc : ContinuousOn (fun u : ℝ => u + D) (Icc 0 Λ) := by fun_prop
  have hg : ContinuousOn g (Icc 0 Λ) :=
    continuous_id.continuousOn.div (hc.pow 2) fun u hu => pow_ne_zero 2 (hden u hu).ne'
  have hb : ContinuousOn b (Icc 0 Λ) := by
    apply ContinuousOn.div _ (hc.pow 2) (fun u hu => pow_ne_zero 2 (hden u hu).ne')
    fun_prop
  have hB : ContinuousOn B (Icc 0 Λ) :=
    (continuous_id.pow 2).continuousOn.div hc fun u hu => (hden u hu).ne'
  have hderiv (u : ℝ) (hu : u ∈ Ioo 0 Λ) : HasDerivAt B (b u) u := by
    have hn := (hden u ⟨hu.1.le, hu.2.le⟩).ne'
    apply (((hasDerivAt_id u).pow 2).div ((hasDerivAt_id u).add_const D) hn).congr_deriv
    simp only [b, id_eq, Pi.pow_apply]
    ring
  have hgi : IntervalIntegrable g volume 0 Λ := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hΛ] using hg
  have hbi : IntervalIntegrable b volume 0 Λ := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hΛ] using hb
  have hIntB : (∫ u in (0 : ℝ)..Λ, b u) = Λ ^ 2 / (Λ + D) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hΛ hB hderiv hbi]
    simp [B]
  have hInt : (∫ u in (0 : ℝ)..Λ, qedPVSpeciesDensity q i j w s u) =
      C * qedRadialPolarization D Λ - 2 * δ * (Λ ^ 2 / (Λ + D)) := by
    rw [← hIntB, qedRadialPolarization, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hgi.const_mul C) (hbi.const_mul (2 * δ))]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [qedPVSpeciesDensity, g, b, C, δ, D, div_eq_mul_inv]
    ring
  rw [qedPVSpeciesCutoff, hInt]
  unfold C δ D
  ring

/-- Removing the radial cutoff at fixed positive Pauli–Villars gap gives
the stated transverse tensor with the finite Pauli–Villars scalar. -/
theorem qed_pv_tensor_limit (q : Lorentz.Vector) (i j : Fin 1 ⊕ Fin 3)
    {w M : ℝ} (hD : 0 < w * qedPVQSq q) (hM : 0 < M) :
    Tendsto (qedPVPolarizationCutoff q i j w M) atTop
      (𝓝 ((1 / (2 * Real.pi ^ 2)) * w *
        ((if i = j then 1 else 0) * qedPVQSq q - q i * q j) *
        qedPVRadial (w * qedPVQSq q) M)) := by
  let D := w * qedPVQSq q
  have hD₁ : 0 < M + D := add_pos hM hD
  have hD₂ : 0 < 2 * M + D := add_pos (by positivity) hD
  have hDifference (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      Tendsto (fun Λ => qedRadialPolarization a Λ - qedRadialPolarization b Λ)
        atTop (𝓝 (Real.log b - Real.log a)) := by
    let t := (Real.log b - Real.log a) / 2
    have ht : 2 * t = Real.log b - Real.log a := by dsimp [t]; ring
    have he : Real.exp (2 * t) * a = b := by
      rw [ht, ← Real.log_div hb.ne' ha.ne', Real.exp_log (div_pos hb ha)]
      exact div_mul_cancel₀ b ha.ne'
    have hSub := qed_radial_scale_subtraction ha t
    rw [he, ht] at hSub
    exact hSub
  have hRadial : Tendsto (qedPVRadialCutoff D M) atTop (𝓝 (qedPVRadial D M)) := by
    apply ((hDifference D (M + D) hD hD₁).sub
      (hDifference (M + D) (2 * M + D) hD₁ hD₂)).congr'
    filter_upwards with Λ
    unfold qedPVRadialCutoff
    ring
  let B (d Λ : ℝ) := Λ ^ 2 / (Λ + d)
  have hB (d : ℝ) : Tendsto (fun Λ => d ^ 2 / (Λ + d)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hBoundary : Tendsto (fun Λ => B D Λ - 2 * B (M + D) Λ + B (2 * M + D) Λ)
      atTop (𝓝 0) := by
    have hR := ((hB D).sub ((hB (M + D)).const_mul 2)).add (hB (2 * M + D))
    simp only [mul_zero, sub_zero, add_zero] at hR
    apply hR.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Λ hΛ
    have he (d : ℝ) (hd : 0 < d) : B d Λ = Λ - d + d ^ 2 / (Λ + d) := by
      dsimp [B]
      field_simp [(add_pos_of_nonneg_of_pos hΛ hd).ne']
      ring
    rw [he D hD, he (M + D) hD₁, he (2 * M + D) hD₂]
    ring
  let C := (1 / (2 * Real.pi ^ 2)) * w *
    ((if i = j then 1 else 0) * qedPVQSq q - q i * q j)
  let E : ℝ := (if i = j then 1 else 0) / (8 * Real.pi ^ 2)
  have hLimit := (hRadial.const_mul C).sub (hBoundary.const_mul E)
  simp only [mul_zero, sub_zero] at hLimit
  apply hLimit.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Λ hΛ
  have hD₀ : 0 < 0 + w * qedPVQSq q := by simpa only [zero_add] using hD
  unfold qedPVPolarizationCutoff
  rw [qed_pv_species_cutoff_eval q i j w 0 hD₀ hΛ,
    qed_pv_species_cutoff_eval q i j w M hD₁ hΛ,
    qed_pv_species_cutoff_eval q i j w (2 * M) hD₂ hΛ, zero_add]
  change C * qedPVRadialCutoff D M Λ - E * (B D Λ - 2 * B (M + D) Λ +
    B (2 * M + D) Λ) = _
  unfold qedPVRadialCutoff B
  change C * (qedRadialPolarization D Λ - 2 * qedRadialPolarization (M + D) Λ +
    qedRadialPolarization (2 * M + D) Λ) -
    E * (Λ ^ 2 / (Λ + D) - 2 * (Λ ^ 2 / (Λ + (M + D))) +
      Λ ^ 2 / (Λ + (2 * M + D))) =
    (C * qedRadialPolarization D Λ - E * (Λ ^ 2 / (Λ + D))) -
      2 * (C * qedRadialPolarization (M + D) Λ - E * (Λ ^ 2 / (Λ + (M + D)))) +
      (C * qedRadialPolarization (2 * M + D) Λ - E * (Λ ^ 2 / (Λ + (2 * M + D))))
  ring

/-- The external four-momentum contracts the regulated tensor to zero
as the common radial cutoff is removed. -/
theorem qed_pv_ward (q : Lorentz.Vector) (j : Fin 1 ⊕ Fin 3)
    {w M : ℝ} (hD : 0 < w * qedPVQSq q) (hM : 0 < M) :
    Tendsto (fun Λ => ∑ i : Fin 1 ⊕ Fin 3,
      q i * qedPVPolarizationCutoff q i j w M Λ) atTop (𝓝 0) := by
  let C := (1 / (2 * Real.pi ^ 2)) * w * qedPVRadial (w * qedPVQSq q) M
  have hSum := tendsto_finsetSum Finset.univ
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 1 ⊕ Fin 3))) =>
      (qed_pv_tensor_limit q i j hD hM).const_mul (q i))
  have hZero : (∑ i : Fin 1 ⊕ Fin 3,
      q i * ((1 / (2 * Real.pi ^ 2)) * w *
        ((if i = j then 1 else 0) * qedPVQSq q - q i * q j) *
        qedPVRadial (w * qedPVQSq q) M)) = 0 := by
    calc
      _ = C * ∑ i : Fin 1 ⊕ Fin 3,
          ((if i = j then q i * qedPVQSq q else 0) - q i ^ 2 * q j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = j <;> simp only [h, ite_true, ite_false, one_mul, zero_mul] <;>
          unfold C <;> ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ← Finset.sum_mul]
        simp only [Finset.mem_univ, ite_true, qedPVQSq]
        ring
  rw [hZero] at hSum
  exact hSum

/-- The existing off-diagonal extraction, applied to all three species at
the same cutoff, extracts precisely the Pauli–Villars scalar in this tensor. -/
theorem qed_pv_offDiagonal_cutoff {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (hq : q (Sum.inr i) * q (Sum.inr j) ≠ 0)
    (x : ℝ) {M Λ : ℝ} (hD : 0 < x * (1 - x) * qedPVQSq q)
    (hM : 0 < M) (hΛ : 0 ≤ Λ) :
    let w := x * (1 - x)
    let D := w * qedPVQSq q
    qedPVPolarizationCutoff q (Sum.inr i) (Sum.inr j) w M Λ =
      -(q (Sum.inr i) * q (Sum.inr j)) *
        (qedEuclideanOffDiagonalScalar i j q x D Λ -
          2 * qedEuclideanOffDiagonalScalar i j q x (M + D) Λ +
          qedEuclideanOffDiagonalScalar i j q x (2 * M + D) Λ) := by
  dsimp only
  let w := x * (1 - x)
  let D := w * qedPVQSq q
  have hD₁ : 0 < M + D := add_pos hM hD
  have hD₂ : 0 < 2 * M + D := add_pos (by positivity) hD
  have hD₀ : 0 < 0 + w * qedPVQSq q := by simpa only [zero_add] using hD
  unfold qedPVPolarizationCutoff
  rw [qed_pv_species_cutoff_eval q (Sum.inr i) (Sum.inr j) w 0 hD₀ hΛ,
    qed_pv_species_cutoff_eval q (Sum.inr i) (Sum.inr j) w M hD₁ hΛ,
    qed_pv_species_cutoff_eval q (Sum.inr i) (Sum.inr j) w (2 * M) hD₂ hΛ,
    qed_euclidean_offDiagonal_scalar hij q hq x hD hΛ,
    qed_euclidean_offDiagonal_scalar hij q hq x hD₁ hΛ,
    qed_euclidean_offDiagonal_scalar hij q hq x hD₂ hΛ]
  simp only [Sum.inr.injEq, hij, ite_false, zero_mul, zero_div, sub_zero, zero_add,
    ← show x * (1 - x) = w from rfl, ← show w * qedPVQSq q = D from rfl]
  ring

/-- The Feynman-parameter integral of the contracted massless tensor tends to
zero at fixed regulator masses. The bound on the longitudinal boundary
term is uniform over the open parameter interval. -/
theorem qed_pv_integrated_ward (q : Lorentz.Vector) (j : Fin 1 ⊕ Fin 3)
    {M : ℝ} (hQ : 0 < qedPVQSq q) (hM : 0 < M) :
    Tendsto (fun Λ => ∫ x in Ioo (0 : ℝ) 1, ∑ i : Fin 1 ⊕ Fin 3,
      q i * qedPVPolarizationCutoff q i j (x * (1 - x)) M Λ) atTop (𝓝 0) := by
  have hSpecies (w s Λ : ℝ) (hD : 0 < s + w * qedPVQSq q) (hΛ : 0 ≤ Λ) :
      (∑ i : Fin 1 ⊕ Fin 3, q i * qedPVSpeciesCutoff q i j w s Λ) =
        -(q j / (8 * Real.pi ^ 2)) * (Λ ^ 2 / (Λ + (s + w * qedPVQSq q))) := by
    let A := (1 / (2 * Real.pi ^ 2)) * w * qedRadialPolarization (s + w * qedPVQSq q) Λ
    let B := (Λ ^ 2 / (Λ + (s + w * qedPVQSq q))) / (8 * Real.pi ^ 2)
    calc
      _ = ∑ i : Fin 1 ⊕ Fin 3,
          (A * ((if i = j then q i * qedPVQSq q else 0) - q i ^ 2 * q j) -
            if i = j then q i * B else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [qed_pv_species_cutoff_eval q i j w s hD hΛ]
        by_cases hij : i = j <;> simp only [hij, ite_true, ite_false, one_mul, zero_mul,
          zero_div, sub_zero, A, B] <;> ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.sum_ite_eq', ← Finset.sum_mul]
        simp only [Finset.mem_univ, ite_true, qedPVQSq]
        simp only [B, qedPVQSq]
        ring
  let C := ‖q j / (8 * Real.pi ^ 2)‖ * (2 * M ^ 2)
  have hC : Tendsto (fun Λ : ℝ => C / Λ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero_norm' _ hC
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
  have hBound (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      ‖∑ i : Fin 1 ⊕ Fin 3, q i * qedPVPolarizationCutoff q i j (x * (1 - x)) M Λ‖
        ≤ C / Λ := by
    let w := x * (1 - x)
    let D := w * qedPVQSq q
    have hD : 0 < D := mul_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) hQ
    have hD₀ : 0 < 0 + w * qedPVQSq q := by simpa [D] using hD
    have hD₁ : 0 < M + D := add_pos hM hD
    have hD₂ : 0 < 2 * M + D := add_pos (by positivity) hD
    have h₀ : 0 < Λ + D := add_pos hΛ hD
    have h₁ : 0 < Λ + (M + D) := add_pos hΛ hD₁
    have h₂ : 0 < Λ + (2 * M + D) := add_pos hΛ hD₂
    change ‖∑ i : Fin 1 ⊕ Fin 3, q i * qedPVPolarizationCutoff q i j w M Λ‖ ≤ _
    have hContract :
        (∑ i : Fin 1 ⊕ Fin 3, q i * qedPVPolarizationCutoff q i j w M Λ) =
          (∑ i : Fin 1 ⊕ Fin 3, q i * qedPVSpeciesCutoff q i j w 0 Λ) -
          2 * (∑ i : Fin 1 ⊕ Fin 3, q i * qedPVSpeciesCutoff q i j w M Λ) +
          (∑ i : Fin 1 ⊕ Fin 3, q i * qedPVSpeciesCutoff q i j w (2 * M) Λ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold qedPVPolarizationCutoff
      ring
    rw [hContract, hSpecies w 0 Λ hD₀ hΛ.le, hSpecies w M Λ hD₁ hΛ.le,
      hSpecies w (2 * M) Λ hD₂ hΛ.le, zero_add]
    have hCancel : Λ ^ 2 / (Λ + D) - 2 * (Λ ^ 2 / (Λ + (M + D))) +
        Λ ^ 2 / (Λ + (2 * M + D)) =
      2 * M ^ 2 * Λ ^ 2 / ((Λ + D) * (Λ + (M + D)) * (Λ + (2 * M + D))) := by
      field_simp [h₀.ne', h₁.ne', h₂.ne']
      ring
    let B := 2 * M ^ 2 * Λ ^ 2 / ((Λ + D) * (Λ + (M + D)) * (Λ + (2 * M + D)))
    have hEq :
      -(q j / (8 * Real.pi ^ 2)) * (Λ ^ 2 / (Λ + D)) -
        2 * (-(q j / (8 * Real.pi ^ 2)) * (Λ ^ 2 / (Λ + (M + D)))) +
          -(q j / (8 * Real.pi ^ 2)) * (Λ ^ 2 / (Λ + (2 * M + D))) =
        -(q j / (8 * Real.pi ^ 2)) * B := by
      rw [show B = _ from hCancel.symm]
      ring
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    rw [hEq, norm_mul, norm_neg, Real.norm_of_nonneg hB]
    rw [show C / Λ = ‖q j / (8 * Real.pi ^ 2)‖ * (2 * M ^ 2 / Λ) by
      unfold C
      ring]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hden : 0 < (Λ + D) * (Λ + (M + D)) * (Λ + (2 * M + D)) :=
      mul_pos (mul_pos h₀ h₁) h₂
    have hLe : Λ * Λ * Λ ≤ (Λ + D) * (Λ + (M + D)) * (Λ + (2 * M + D)) := by
      gcongr <;> linarith
    apply (div_le_div_iff₀ hden hΛ).mpr
    calc
      2 * M ^ 2 * Λ ^ 2 * Λ = 2 * M ^ 2 * (Λ * Λ * Λ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLe (by positivity)
  simpa only [Real.volume_real_Ioo_of_le zero_le_one, sub_zero, mul_one] using
    (norm_setIntegral_le_of_norm_le_const (μ := volume)
      (measure_Ioo_lt_top (a := (0 : ℝ)) (b := 1)) hBound)

end Coelestis.QuantumFieldTheory
