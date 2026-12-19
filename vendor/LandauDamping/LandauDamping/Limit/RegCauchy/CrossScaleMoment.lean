import LandauDamping.Limit.RegCauchy.Rem
import LandauDamping.Limit.RegCauchy.CrossScaleSymbol

/-!
# P15D item 22 — streamed cross-scale moments

This module combines the zero-symbol streaming reserve from `Rem` with the nonzero derivative
tail from `CrossScaleSymbol`, and then restores the lower-moment part of `dtMoment`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

theorem aestronglyMeasurable_dtMoment_coeff (t : ℝ)
    (c : (Fin d → ℕ) → MixedCoeffField d d) (alpha : Fin d → ℕ) (j : Fin d)
    (hmeas : ∀ beta, AEStronglyMeasurable (mixedCoeffUncurry (c beta)) (coeffMeasure d d)) :
    AEStronglyMeasurable (mixedCoeffUncurry (dtMoment t c alpha j)) (coeffMeasure d d) := by
  have hA := aestronglyMeasurable_symbol_mul
    (μs := fun k eta => Nonlinear.dtSymbol t k eta j) (measurable_dtSymbol_uncurry t j)
    (c alpha) (hmeas alpha)
  have hB := aestronglyMeasurable_symbol_mul
    (μs := fun _k _eta => ((alpha j : ℕ) : ℂ)) measurable_const
    (c (alpha - Pi.single j 1)) (hmeas _)
  have heq : mixedCoeffUncurry (dtMoment t c alpha j)
      = mixedCoeffUncurry (fun k eta => Nonlinear.dtSymbol t k eta j * c alpha k eta)
        + mixedCoeffUncurry
          (fun k eta => ((alpha j : ℕ) : ℂ) * c (alpha - Pi.single j 1) k eta) := by
    funext p
    rfl
  rw [heq]
  exact hA.add hB

/-- The streamed nonzero-symbol tail, at one retained moment and one streaming component. -/
theorem sobolevNormQ_dtMul_sepsMomentTail_sub_le_gevrey
    (P : LDParameters d) (q t : ℝ) {eps eps' : ℝ}
    (heps : 0 < eps) (heps' : 0 < eps') (hmax : max eps eps' ≤ 1)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (alpha : Fin d → ℕ) (j : Fin d)
    (hmeas : ∀ beta, AEStronglyMeasurable (mixedCoeffUncurry (b beta)) (coeffMeasure d d))
    (hfin : ∀ gamma ∈ (Finset.Iic alpha).erase 0,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b (alpha - gamma))) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry
        (dtMul t (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha) j)) ≠ ⊤
      ∧ sobolevNormQ q (mixedCoeffUncurry
          (dtMul t (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha) j))
        ≤ ∑ gamma ∈ (Finset.Iic alpha).erase 0,
          ((((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
              * (1 + |t|) * (2 * Hermite.hermiteSupConst gamma) * max eps eps'
              * crossScaleStreamConst P q)
            * gevreyNormB P t (mixedCoeffUncurry (b (alpha - gamma)))) := by
  classical
  let term := fun gamma : Fin d → ℕ =>
    dtMul t (sepsMomentTerm eps alpha gamma (b (alpha - gamma))
      - sepsMomentTerm eps' alpha gamma (b (alpha - gamma))) j
  have heq : dtMul t (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha) j
      = fun k eta => ∑ gamma ∈ (Finset.Iic alpha).erase 0, term gamma k eta := by
    funext k eta
    simp only [dtMul_apply, Pi.sub_apply, sepsMomentTail, term]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun gamma _ => by ring
  have htermMeas : ∀ gamma,
      AEStronglyMeasurable (mixedCoeffUncurry (term gamma)) (coeffMeasure d d) := by
    intro gamma
    have hm := (aestronglyMeasurable_sepsMomentTerm eps alpha gamma (b (alpha - gamma))
        (hmeas _)).sub (aestronglyMeasurable_sepsMomentTerm eps' alpha gamma
          (b (alpha - gamma)) (hmeas _))
    have hm' : AEStronglyMeasurable (mixedCoeffUncurry
        (sepsMomentTerm eps alpha gamma (b (alpha - gamma))
          - sepsMomentTerm eps' alpha gamma (b (alpha - gamma)))) (coeffMeasure d d) := by
      exact hm.congr (Filter.Eventually.of_forall fun _ => rfl)
    exact aestronglyMeasurable_symbol_mul
      (μs := fun k eta => Nonlinear.dtSymbol t k eta j) (measurable_dtSymbol_uncurry t j) _ hm'
  have hterm : ∀ gamma ∈ (Finset.Iic alpha).erase 0,
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (term gamma)) ≠ ⊤
        ∧ sobolevNormQ q (mixedCoeffUncurry (term gamma))
          ≤ (((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
              * (1 + |t|) * (2 * Hermite.hermiteSupConst gamma) * max eps eps'
              * crossScaleStreamConst P q)
            * gevreyNormB P t (mixedCoeffUncurry (b (alpha - gamma))) := by
    intro gamma hgamma
    exact sobolevNormQ_dtMul_sepsMomentTerm_sub_le_gevrey P q t heps heps' hmax
      alpha gamma (Finset.ne_of_mem_erase hgamma) (b (alpha - gamma)) j (hfin gamma hgamma)
  rw [heq]
  refine ⟨weightedCoeffSq_coeffFinsetSum_ne_top q term ((Finset.Iic alpha).erase 0)
      (fun gamma _ => htermMeas gamma) (fun gamma hgamma => (hterm gamma hgamma).1), ?_⟩
  exact (sobolevNormQ_finsetSum_le q ((Finset.Iic alpha).erase 0) term
    (fun gamma _ => htermMeas gamma) (fun gamma hgamma => (hterm gamma hgamma).1)).trans
      (Finset.sum_le_sum fun gamma hgamma => (hterm gamma hgamma).2)

/-- The full streamed cross-scale moment at one retained index and component.  The three terms on
the right are respectively the zero-symbol streaming piece, the nonzero derivative tail, and the
lower-moment part of `dtMoment`. -/
theorem sobolevNormQ_dtMoment_sepsMoment_sub_le_of_class
    (P : LDParameters d) {eps eps' : ℝ} {W : LatticeVec d → ℂ}
    {q0 T M C_W gammaW : ℝ} {N : ℕ}
    {S' : RegProfileSolution P eps' W}
    (C' : RegClass P eps' W q0 T M C_W gammaW N S')
    (heps : 0 < eps) (hmax : max eps eps' ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    (j : Fin d) :
    AEStronglyMeasurable (mixedCoeffUncurry
        (dtMoment t (sepsMoment eps (S'.a t) - sepsMoment eps' (S'.a t)) alpha j))
      (coeffMeasure d d)
      ∧ (∀ k : LatticeVec d, AEStronglyMeasurable
        (dtMoment t (sepsMoment eps (S'.a t) - sepsMoment eps' (S'.a t)) alpha j k) volume)
      ∧ weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
        (dtMoment t (sepsMoment eps (S'.a t) - sepsMoment eps' (S'.a t)) alpha j)) ≠ ⊤
      ∧ sobolevNormQ q0 (mixedCoeffUncurry
          (dtMoment t (sepsMoment eps (S'.a t) - sepsMoment eps' (S'.a t)) alpha j))
        ≤ ((1 + |t|) * max eps eps' ^ 2 * sepsDtReserveConst P q0)
              * gevreyNormB P t (mixedCoeffUncurry (S'.a t alpha))
          + (∑ delta ∈ (Finset.Iic alpha).erase 0,
              ((((Nonlinear.multiChoose alpha delta : ℕ) : ℝ)
                * (1 + |t|) * (2 * Hermite.hermiteSupConst delta) * max eps eps'
                * crossScaleStreamConst P q0)
                * gevreyNormB P t (mixedCoeffUncurry (S'.a t (alpha - delta)))))
          + (alpha j : ℝ) * sobolevNormQ q0 (mixedCoeffUncurry
              (sepsMoment eps (S'.a t) (alpha - Pi.single j 1)
                - sepsMoment eps' (S'.a t) (alpha - Pi.single j 1))) := by
  classical
  have htI : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht.1
  let b := S'.a t
  let c : (Fin d → ℕ) → MixedCoeffField d d :=
    sepsMoment eps b - sepsMoment eps' b
  let base : MixedCoeffField d d := Seps eps (b alpha) - Seps eps' (b alpha)
  let tail : MixedCoeffField d d := sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha
  let A : MixedCoeffField d d := dtMul t base j
  let B : MixedCoeffField d d := dtMul t tail j
  let D : MixedCoeffField d d := fun k eta => ((alpha j : ℕ) : ℂ)
    * c (alpha - Pi.single j 1) k eta
  have hcMeas : ∀ beta, AEStronglyMeasurable (mixedCoeffUncurry (c beta))
      (coeffMeasure d d) := by
    intro beta
    exact (aestronglyMeasurable_sepsMoment eps b beta (fun z => S'.hmeas t z)).sub
      (aestronglyMeasurable_sepsMoment eps' b beta (fun z => S'.hmeas t z))
  have hdtMeas := aestronglyMeasurable_dtMoment_coeff t c alpha j hcMeas
  have hcFib : ∀ beta k, AEStronglyMeasurable (c beta k) volume := by
    intro beta k
    exact (aestronglyMeasurable_sepsMoment_fibre eps b beta k (fun z => C'.hmeasfib t htI z k)).sub
      (aestronglyMeasurable_sepsMoment_fibre eps' b beta k (fun z => C'.hmeasfib t htI z k))
  have hdtFib : ∀ k, AEStronglyMeasurable (dtMoment t c alpha j k) volume :=
    fun k => aestronglyMeasurable_dtMoment_fibre t c alpha j k
      (hcFib alpha k) (hcFib _ k)
  have hfinG : ∀ beta ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b beta)) ≠ ⊤ := fun beta hbeta => (C'.hfin t htI beta hbeta).2
  have hbase := sobolevNormQ_dtMul_Seps_sub_le_gevrey P q0 t heps C'.heps
    (b alpha) j (hfinG alpha halpha)
  have htail := sobolevNormQ_dtMul_sepsMomentTail_sub_le_gevrey P q0 t heps C'.heps hmax
    b alpha j (fun beta => S'.hmeas t beta)
    (fun delta _ => hfinG _ (Nonlinear.mem_multiIndexLeDeg_sub delta halpha))
  have hcross := sepsMoment_sub_meas_fin_norm P C'.hq0 heps C'.heps hmax b
    (fun beta => S'.hmeas t beta) hfinG (C'.hener t ht)
  have hsub : alpha - Pi.single j 1 ∈ multiIndexLeDeg d (Nat.floor P.m) :=
    Nonlinear.mem_multiIndexLeDeg_sub _ halpha
  have hDmeas : AEStronglyMeasurable (mixedCoeffUncurry D) (coeffMeasure d d) :=
    aestronglyMeasurable_symbol_mul
      (μs := fun _k _eta => ((alpha j : ℕ) : ℂ)) measurable_const _
      (hcross.1 (alpha - Pi.single j 1))
  have hDdom : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      ‖((alpha j : ℕ) : ℂ)‖
      ≤ (alpha j : ℝ) * mixedBracket k eta ^ (0 : ℝ) := by
    intro k eta
    rw [Real.rpow_zero, mul_one, Complex.norm_natCast]
  have hDraw := sobolevNormQ_symbol_mul_le (q := q0) (n := 0)
    (Nat.cast_nonneg (alpha j) : (0 : ℝ) ≤ (alpha j : ℝ))
    (fun _ _ => ((alpha j : ℕ) : ℂ)) hDdom (c (alpha - Pi.single j 1))
    (by simpa only [c, Pi.sub_apply, add_zero] using hcross.2.1 _ hsub)
  rw [add_zero] at hDraw
  have heq : dtMoment t c alpha j = A + B + D := by
    funext k eta
    dsimp [c, base, tail, A, B, D]
    rw [sepsMoment_eq_Seps_add_tail, sepsMoment_eq_Seps_add_tail]
    simp only [Pi.add_apply]
    ring
  have hAmeas : AEStronglyMeasurable (mixedCoeffUncurry A) (coeffMeasure d d) := by
    exact aestronglyMeasurable_symbol_mul
      (μs := fun k eta => Nonlinear.dtSymbol t k eta j) (measurable_dtSymbol_uncurry t j) _
      (by
        have hm1 := aestronglyMeasurable_sepsMomentTerm eps alpha 0 (b alpha) (S'.hmeas t alpha)
        have hm2 := aestronglyMeasurable_sepsMomentTerm eps' alpha 0 (b alpha) (S'.hmeas t alpha)
        rw [sepsMomentTerm_zero] at hm1 hm2
        exact (hm1.sub hm2).congr (Filter.Eventually.of_forall fun _ => rfl))
  have hBmeas : AEStronglyMeasurable (mixedCoeffUncurry B) (coeffMeasure d d) := by
    exact aestronglyMeasurable_symbol_mul
      (μs := fun k eta => Nonlinear.dtSymbol t k eta j) (measurable_dtSymbol_uncurry t j) _
      (by simpa only [tail] using
        (sepsMomentTail_sub_meas_fin_norm P heps C'.heps hmax b
          (fun beta => S'.hmeas t beta)
          (fun beta hbeta => ne_top_of_le_ne_top (hfinG beta hbeta)
            (weightedCoeffSq_mono_weight
              (fun k eta => sobolevWeight_le_sobolevGevreyWeight P t C'.hq0.2.le k eta)
              (mixedCoeffUncurry (b beta))))
          (by
            exact le_trans (Finset.sum_le_sum fun beta hbeta =>
              sobolevNormQ_le_gevreyNormB P t C'.hq0.2.le (hfinG beta hbeta))
              (C'.hener t ht))).1 alpha)
  have hABfin := weightedCoeffSq_add_ne_top (measurable_sobolevWeight q0)
    hAmeas hBmeas hbase.1 htail.1
  have hfinOut : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (A + B + D)) ≠ ⊤ :=
    weightedCoeffSq_add_ne_top (measurable_sobolevWeight q0)
      (hAmeas.add hBmeas) hDmeas hABfin hDraw.1
  refine ⟨by simpa only [c] using hdtMeas,
    by intro k; simpa only [c] using hdtFib k, ?_, ?_⟩
  · rwa [heq]
  · rw [heq]
    exact (sobolevNormQ_add_le q0 (hAmeas.add hBmeas) hDmeas hABfin hDraw.1).trans
      (add_le_add
        ((sobolevNormQ_add_le q0 hAmeas hBmeas hbase.1 htail.1).trans
          (add_le_add hbase.2 htail.2)) hDraw.2)

/-! ## Retained-index aggregation -/

/-- A scale- and time-independent container for the streamed cross-scale moment constants. -/
noncomputable def crossScaleDtConst (d : ℕ) (P : LDParameters d) (q : ℝ) : ℝ :=
  ∑ j : Fin d, ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
    (sepsDtReserveConst P q
      + ∑ delta ∈ (Finset.Iic alpha).erase 0,
          ((Nonlinear.multiChoose alpha delta : ℕ) : ℝ)
            * (2 * Hermite.hermiteSupConst delta) * crossScaleStreamConst P q
      + (alpha j : ℝ) * (1 + crossScaleMomentConst d (Nat.floor P.m)))

theorem crossScaleDtConst_nonneg (d : ℕ) (P : LDParameters d) (q : ℝ) :
    0 ≤ crossScaleDtConst d P q := by
  rw [crossScaleDtConst]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun alpha _ =>
    add_nonneg
      (add_nonneg (sepsDtReserveConst_nonneg P q)
        (Finset.sum_nonneg fun delta _ => mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (by positivity) (Hermite.hermiteSupConst_nonneg delta)))
          (crossScaleStreamConst_nonneg P q)))
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one
        (crossScaleMomentConst_nonneg d (Nat.floor P.m))))

/-- The full mixed-scale `dtMoment` interface, aggregated over every retained moment and streaming
component.  It packages the measurability and Sobolev licences needed by the outer shear product,
and charges all three rates to `regRemModulus`. -/
theorem dtMoment_sepsMoment_sub_meas_fin_norm_of_class
    (P : LDParameters d) {eps eps' : ℝ} {W : LatticeVec d → ℂ}
    {q0 T M C_W gammaW : ℝ} {N : ℕ}
    {S' : RegProfileSolution P eps' W}
    (C' : RegClass P eps' W q0 T M C_W gammaW N S')
    (heps : 0 < eps) (hmax : max eps eps' ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      AEStronglyMeasurable (mixedCoeffUncurry
        (dtMoment t (sepsMoment eps (S'.a t) - sepsMoment eps' (S'.a t)) alpha j))
          (coeffMeasure d d)
      ∧ (∀ k : LatticeVec d, AEStronglyMeasurable
        (dtMoment t (sepsMoment eps (S'.a t) - sepsMoment eps' (S'.a t)) alpha j k) volume)
      ∧ weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
        (dtMoment t (sepsMoment eps (S'.a t) - sepsMoment eps' (S'.a t)) alpha j)) ≠ ⊤)
      ∧ ∑ j : Fin d, xlowNorm P q0 (fun alpha => mixedCoeffUncurry
          (dtMoment t (sepsMoment eps (S'.a t) - sepsMoment eps' (S'.a t)) alpha j))
        ≤ crossScaleDtConst d P q0 * (1 + T)
            * regRemModulus d P q0 eps eps' * M := by
  classical
  have htI : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht.1
  let K := multiIndexLeDeg d (Nat.floor P.m)
  let R := regRemModulus d P q0 eps eps'
  have hT0 : 0 ≤ T := le_trans ht.1 ht.2
  have hL0 : 0 ≤ 1 + T := by linarith
  have hL1 : 1 ≤ 1 + T := by linarith
  have hmpos : 0 < max eps eps' := lt_of_lt_of_le heps (le_max_left _ _)
  have hR0 : 0 ≤ R := (regRemModulus_pos d C'.hq0 heps C'.heps).le
  have hsqR : max eps eps' ^ 2 ≤ R := by
    dsimp [R]
    rw [regRemModulus]
    have hj0 := (jModulus_pos C'.hq0 hmpos).le
    have hv0 := varpi_nonneg d P (q0 := q0) (eps' := eps') heps
    linarith
  have hjR : jModulus P q0 (max eps eps') ≤ R := by
    dsimp [R]
    rw [regRemModulus]
    have hv0 := varpi_nonneg d P (q0 := q0) (eps' := eps') heps
    have hs0 := sq_nonneg (max eps eps')
    linarith
  have hvR : varpi d P q0 eps eps' ≤ R := by
    dsimp [R]
    rw [regRemModulus]
    have hj0 := (jModulus_pos C'.hq0 hmpos).le
    have hs0 := sq_nonneg (max eps eps')
    linarith
  have hlin : max eps eps' ≤ jModulus P q0 (max eps eps') := by
    rw [jModulus]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hmpos.le _)
  have hmaxR : max eps eps' ≤ R := hlin.trans hjR
  have hM0 : 0 ≤ M := le_trans
    (Finset.sum_nonneg fun alpha _ => gevreyNormB_nonneg P t
      (mixedCoeffUncurry (S'.a t alpha))) (C'.hener t ht)
  have hG : ∀ beta ∈ K,
      gevreyNormB P t (mixedCoeffUncurry (S'.a t beta)) ≤ M := by
    intro beta hbeta
    exact le_trans (Finset.single_le_sum
      (f := fun z => gevreyNormB P t (mixedCoeffUncurry (S'.a t z)))
      (fun z _ => gevreyNormB_nonneg P t _) hbeta) (C'.hener t ht)
  have htime : 1 + |t| ≤ 1 + T := by
    rw [abs_of_nonneg ht.1]
    simpa only [add_comm] using add_le_add_left ht.2 1
  have honeC0 : 0 ≤ 1 + crossScaleMomentConst d (Nat.floor P.m) := by
    exact add_nonneg zero_le_one (crossScaleMomentConst_nonneg d _)
  have hpack : ∀ alpha ∈ K, ∀ j : Fin d,
      AEStronglyMeasurable (mixedCoeffUncurry
        (dtMoment t (sepsMoment eps (S'.a t) - sepsMoment eps' (S'.a t)) alpha j))
          (coeffMeasure d d)
      ∧ (∀ k : LatticeVec d, AEStronglyMeasurable
        (dtMoment t (sepsMoment eps (S'.a t) - sepsMoment eps' (S'.a t)) alpha j k) volume)
      ∧ weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
        (dtMoment t (sepsMoment eps (S'.a t) - sepsMoment eps' (S'.a t)) alpha j)) ≠ ⊤ := by
    intro alpha halpha j
    have h := sobolevNormQ_dtMoment_sepsMoment_sub_le_of_class
      P C' heps hmax ht halpha j
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  refine ⟨hpack, ?_⟩
  have hpoint : ∀ alpha ∈ K, ∀ j : Fin d,
      sobolevNormQ q0 (mixedCoeffUncurry
          (dtMoment t (sepsMoment eps (S'.a t) - sepsMoment eps' (S'.a t)) alpha j))
        ≤ (sepsDtReserveConst P q0
            + ∑ delta ∈ (Finset.Iic alpha).erase 0,
                ((Nonlinear.multiChoose alpha delta : ℕ) : ℝ)
                  * (2 * Hermite.hermiteSupConst delta) * crossScaleStreamConst P q0
            + (alpha j : ℝ) * (1 + crossScaleMomentConst d (Nat.floor P.m)))
          * (1 + T) * R * M := by
    intro alpha halpha j
    have hraw := (sobolevNormQ_dtMoment_sepsMoment_sub_le_of_class
      P C' heps hmax ht halpha j).2.2.2
    have hbase : ((1 + |t|) * max eps eps' ^ 2 * sepsDtReserveConst P q0)
          * gevreyNormB P t (mixedCoeffUncurry (S'.a t alpha))
        ≤ sepsDtReserveConst P q0 * (1 + T) * R * M := by
      have hres0 := sepsDtReserveConst_nonneg P q0
      have hG0 := gevreyNormB_nonneg P t (mixedCoeffUncurry (S'.a t alpha))
      have htime' := mul_le_mul_of_nonneg_left htime hres0
      have hsq' := mul_le_mul_of_nonneg_left hsqR (mul_nonneg hres0 hL0)
      calc
        _ = sepsDtReserveConst P q0 * (1 + |t|) * max eps eps' ^ 2
              * gevreyNormB P t (mixedCoeffUncurry (S'.a t alpha)) := by ring
        _ ≤ sepsDtReserveConst P q0 * (1 + T) * max eps eps' ^ 2
              * gevreyNormB P t (mixedCoeffUncurry (S'.a t alpha)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right htime' (sq_nonneg _)) hG0
        _ ≤ sepsDtReserveConst P q0 * (1 + T) * R
              * gevreyNormB P t (mixedCoeffUncurry (S'.a t alpha)) :=
          mul_le_mul_of_nonneg_right hsq' hG0
        _ ≤ sepsDtReserveConst P q0 * (1 + T) * R * M :=
          mul_le_mul_of_nonneg_left (hG alpha halpha)
            (mul_nonneg (mul_nonneg hres0 hL0) hR0)
    have htail : (∑ delta ∈ (Finset.Iic alpha).erase 0,
          ((((Nonlinear.multiChoose alpha delta : ℕ) : ℝ)
            * (1 + |t|) * (2 * Hermite.hermiteSupConst delta) * max eps eps'
            * crossScaleStreamConst P q0)
            * gevreyNormB P t (mixedCoeffUncurry (S'.a t (alpha - delta)))))
        ≤ (∑ delta ∈ (Finset.Iic alpha).erase 0,
            ((Nonlinear.multiChoose alpha delta : ℕ) : ℝ)
              * (2 * Hermite.hermiteSupConst delta) * crossScaleStreamConst P q0)
            * (1 + T) * R * M := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun delta hdelta => by
        have hsub : alpha - delta ∈ K := Nonlinear.mem_multiIndexLeDeg_sub delta halpha
        let coeff := ((Nonlinear.multiChoose alpha delta : ℕ) : ℝ)
          * (2 * Hermite.hermiteSupConst delta) * crossScaleStreamConst P q0
        have hcoeff0 : 0 ≤ coeff := by
          dsimp [coeff]
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (by positivity) (Hermite.hermiteSupConst_nonneg delta)))
            (crossScaleStreamConst_nonneg P q0)
        have hG0 := gevreyNormB_nonneg P t
          (mixedCoeffUncurry (S'.a t (alpha - delta)))
        have htime' := mul_le_mul_of_nonneg_left htime hcoeff0
        have hmax' := mul_le_mul_of_nonneg_left hmaxR (mul_nonneg hcoeff0 hL0)
        calc
          _ = coeff * (1 + |t|) * max eps eps'
                * gevreyNormB P t (mixedCoeffUncurry (S'.a t (alpha - delta))) := by
              dsimp [coeff]
              ring
          _ ≤ coeff * (1 + T) * max eps eps'
                * gevreyNormB P t (mixedCoeffUncurry (S'.a t (alpha - delta))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right htime' hmpos.le) hG0
          _ ≤ coeff * (1 + T) * R
                * gevreyNormB P t (mixedCoeffUncurry (S'.a t (alpha - delta))) :=
            mul_le_mul_of_nonneg_right hmax' hG0
          _ ≤ coeff * (1 + T) * R * M :=
            mul_le_mul_of_nonneg_left (hG _ hsub)
              (mul_nonneg (mul_nonneg hcoeff0 hL0) hR0)
          _ = _ := by
            dsimp [coeff]
    have hcross := (sepsMoment_sub_meas_fin_norm P C'.hq0 heps C'.heps hmax (S'.a t)
      (fun beta => S'.hmeas t beta)
      (fun beta hbeta => (C'.hfin t htI beta hbeta).2) (C'.hener t ht)).2.2
    have hcrossR : xlowNorm P q0 (fun beta => mixedCoeffUncurry
          (sepsMoment eps (S'.a t) beta - sepsMoment eps' (S'.a t) beta))
        ≤ (1 + crossScaleMomentConst d (Nat.floor P.m)) * R * M := by
      refine hcross.trans ?_
      have hC0 := crossScaleMomentConst_nonneg d (Nat.floor P.m)
      have hCj : crossScaleMomentConst d (Nat.floor P.m)
            * jModulus P q0 (max eps eps')
          ≤ crossScaleMomentConst d (Nat.floor P.m) * R :=
        mul_le_mul_of_nonneg_left hjR hC0
      have hcoef : varpi d P q0 eps eps'
            + crossScaleMomentConst d (Nat.floor P.m)
                * jModulus P q0 (max eps eps')
          ≤ (1 + crossScaleMomentConst d (Nat.floor P.m)) * R := by
        nlinarith
      exact mul_le_mul_of_nonneg_right hcoef hM0
    have hlower : (alpha j : ℝ) * sobolevNormQ q0 (mixedCoeffUncurry
          (sepsMoment eps (S'.a t) (alpha - Pi.single j 1)
            - sepsMoment eps' (S'.a t) (alpha - Pi.single j 1)))
        ≤ ((alpha j : ℝ) * (1 + crossScaleMomentConst d (Nat.floor P.m)))
            * (1 + T) * R * M := by
      have hone : sobolevNormQ q0 (mixedCoeffUncurry
            (sepsMoment eps (S'.a t) (alpha - Pi.single j 1)
              - sepsMoment eps' (S'.a t) (alpha - Pi.single j 1)))
          ≤ xlowNorm P q0 (fun beta => mixedCoeffUncurry
            (sepsMoment eps (S'.a t) beta - sepsMoment eps' (S'.a t) beta)) := by
        rw [xlowNorm_def]
        exact Finset.single_le_sum
          (f := fun beta => sobolevNormQ q0 (mixedCoeffUncurry
            (sepsMoment eps (S'.a t) beta - sepsMoment eps' (S'.a t) beta)))
          (fun beta _ => sobolevNormQ_nonneg q0 _)
          (Nonlinear.mem_multiIndexLeDeg_sub _ halpha)
      calc
        _ ≤ (alpha j : ℝ) * ((1 + crossScaleMomentConst d (Nat.floor P.m)) * R * M) :=
          mul_le_mul_of_nonneg_left (hone.trans hcrossR) (Nat.cast_nonneg _)
        _ ≤ ((alpha j : ℝ) * (1 + crossScaleMomentConst d (Nat.floor P.m)))
              * (1 + T) * R * M := by
          have hRM0 : 0 ≤ R * M := mul_nonneg hR0 hM0
          have hgrow : R * M ≤ (1 + T) * (R * M) :=
            by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL1 hRM0
          calc
            _ = ((alpha j : ℝ) * (1 + crossScaleMomentConst d (Nat.floor P.m)))
                * (R * M) := by ring
            _ ≤ ((alpha j : ℝ) * (1 + crossScaleMomentConst d (Nat.floor P.m)))
                * ((1 + T) * (R * M)) :=
              mul_le_mul_of_nonneg_left hgrow
                (mul_nonneg (Nat.cast_nonneg _) honeC0)
            _ = _ := by ring
    calc
      _ ≤ _ := hraw
      _ ≤ sepsDtReserveConst P q0 * (1 + T) * R * M
          + (∑ delta ∈ (Finset.Iic alpha).erase 0,
              ((Nonlinear.multiChoose alpha delta : ℕ) : ℝ)
                * (2 * Hermite.hermiteSupConst delta) * crossScaleStreamConst P q0)
              * (1 + T) * R * M
          + ((alpha j : ℝ) * (1 + crossScaleMomentConst d (Nat.floor P.m)))
              * (1 + T) * R * M := add_le_add (add_le_add hbase htail) hlower
      _ = _ := by ring
  rw [show (∑ j : Fin d, xlowNorm P q0 (fun alpha => mixedCoeffUncurry
      (dtMoment t (sepsMoment eps (S'.a t) - sepsMoment eps' (S'.a t)) alpha j)))
      = ∑ j : Fin d, ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          sobolevNormQ q0 (mixedCoeffUncurry
            (dtMoment t (sepsMoment eps (S'.a t) - sepsMoment eps' (S'.a t)) alpha j)) by
        simp only [xlowNorm_def]]
  refine le_trans (Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun alpha halpha => hpoint alpha halpha j) ?_
  rw [crossScaleDtConst]
  simp_rw [Finset.sum_mul]
  rfl

end

end Limit

end LandauDamping
