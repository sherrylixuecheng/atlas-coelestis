import LandauDamping.Limit.RegularizerError.Combined
import LandauDamping.Limit.Smoothing.MomentSum

/-!
# P15D item 22 — cross-scale moment symbols

The zero derivative in `sepsMoment` is the ordinary Gaussian multiplier difference and is
controlled by `varpi`.  Every nonzero derivative contains a positive power of the regularization
scale; on the packet regime `max eps eps' <= 1` this gives a linear `max eps eps'` factor.  This
module packages that finite-multi-index interface before the nonlinear remainder assembly.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-- A nonzero `eta`-derivative of the Gaussian symbol is Lipschitz at the origin in the coarse
two-scale sense needed by item 22.  No sharp scale power is claimed. -/
theorem abs_sepsDerivSymbol_sub_le {eps eps' : ℝ}
    (heps : 0 < eps) (heps' : 0 < eps') (hmax : max eps eps' ≤ 1)
    (gamma : Fin d → ℕ) (hgamma : gamma ≠ 0)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    |Nonlinear.sepsDerivSymbol eps gamma k eta
        - Nonlinear.sepsDerivSymbol eps' gamma k eta|
      ≤ 2 * Hermite.hermiteSupConst gamma * max eps eps' := by
  let n := ∑ j, gamma j
  have hn : n ≠ 0 := by
    intro hn0
    apply hgamma
    funext j
    exact (Finset.sum_eq_zero_iff (f := gamma) (s := Finset.univ)).mp hn0 j
      (Finset.mem_univ j)
  have hepsle : eps ≤ max eps eps' := le_max_left _ _
  have heps'le : eps' ≤ max eps eps' := le_max_right _ _
  have hepspow : eps ^ n ≤ max eps eps' :=
    (pow_le_of_le_one heps.le (hepsle.trans hmax) hn).trans hepsle
  have heps'pow : eps' ^ n ≤ max eps eps' :=
    (pow_le_of_le_one heps'.le (heps'le.trans hmax) hn).trans heps'le
  have hexp (e : ℝ) : Real.exp (-(e ^ 2) * mixedBracket k eta ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h : 0 ≤ e ^ 2 * mixedBracket k eta ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hleft : |Nonlinear.sepsDerivSymbol eps gamma k eta|
      ≤ Hermite.hermiteSupConst gamma * max eps eps' := by
    rw [Nonlinear.sepsDerivSymbol_apply]
    calc
      _ ≤ Hermite.hermiteSupConst gamma * eps ^ n
            * Real.exp (-(eps ^ 2) * mixedBracket k eta ^ 2 / 2) := by
          simpa only [n] using
            GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_gaussian gamma heps k eta
      _ ≤ Hermite.hermiteSupConst gamma * eps ^ n := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hexp eps)
            (mul_nonneg (Hermite.hermiteSupConst_nonneg gamma) (pow_nonneg heps.le n))
      _ ≤ Hermite.hermiteSupConst gamma * max eps eps' :=
          mul_le_mul_of_nonneg_left hepspow (Hermite.hermiteSupConst_nonneg gamma)
  have hright : |Nonlinear.sepsDerivSymbol eps' gamma k eta|
      ≤ Hermite.hermiteSupConst gamma * max eps eps' := by
    rw [Nonlinear.sepsDerivSymbol_apply]
    calc
      _ ≤ Hermite.hermiteSupConst gamma * eps' ^ n
            * Real.exp (-(eps' ^ 2) * mixedBracket k eta ^ 2 / 2) := by
          simpa only [n] using
            GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_gaussian gamma heps' k eta
      _ ≤ Hermite.hermiteSupConst gamma * eps' ^ n := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hexp eps')
            (mul_nonneg (Hermite.hermiteSupConst_nonneg gamma) (pow_nonneg heps'.le n))
      _ ≤ Hermite.hermiteSupConst gamma * max eps eps' :=
          mul_le_mul_of_nonneg_left heps'pow (Hermite.hermiteSupConst_nonneg gamma)
  exact (abs_sub _ _).trans (by linarith)

/-- Norm and finiteness of one nonzero derivative-symbol difference summand. -/
theorem sobolevNormQ_sepsMomentTerm_sub_le {eps eps' : ℝ}
    (heps : 0 < eps) (heps' : 0 < eps') (hmax : max eps eps' ≤ 1)
    (q : ℝ) (alpha gamma : Fin d → ℕ) (hgamma : gamma ≠ 0)
    (c : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry c) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry
        (sepsMomentTerm eps alpha gamma c - sepsMomentTerm eps' alpha gamma c)) ≠ ⊤
      ∧ sobolevNormQ q (mixedCoeffUncurry
          (sepsMomentTerm eps alpha gamma c - sepsMomentTerm eps' alpha gamma c))
        ≤ ((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
            * (2 * Hermite.hermiteSupConst gamma) * max eps eps'
            * sobolevNormQ q (mixedCoeffUncurry c) := by
  let C : ℝ := ((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
    * (2 * Hermite.hermiteSupConst gamma) * max eps eps'
  let mu : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ := fun k eta =>
    ((Nonlinear.multiChoose alpha gamma : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, gamma j)
      * (((Nonlinear.sepsDerivSymbol eps gamma k eta
        - Nonlinear.sepsDerivSymbol eps' gamma k eta : ℝ) : ℂ))
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by norm_num) (Hermite.hermiteSupConst_nonneg gamma)))
      (heps.le.trans (le_max_left _ _))
  have hdom : ∀ k eta, ‖mu k eta‖ ≤ C * mixedBracket k eta ^ (0 : ℝ) := by
    intro k eta
    rw [Real.rpow_zero, mul_one]
    dsimp [mu, C]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (abs_sepsDerivSymbol_sub_le heps heps' hmax gamma hgamma k eta)
      (Nat.cast_nonneg (Nonlinear.multiChoose alpha gamma))
  have h := sobolevNormQ_symbol_mul_le (q := q) (n := 0) hC0 mu hdom c (by rwa [add_zero])
  have heq : (fun k eta => mu k eta * c k eta)
      = sepsMomentTerm eps alpha gamma c - sepsMomentTerm eps' alpha gamma c := by
    funext k eta
    dsimp [mu, sepsMomentTerm]
    push_cast
    ring
  rw [add_zero] at h
  rwa [heq] at h

/-- The sum of all nonzero derivative coefficients in the retained moment range. -/
noncomputable def crossScaleMomentConst (d m : ℕ) : ℝ :=
  ∑ alpha ∈ multiIndexLeDeg d m, ∑ gamma ∈ (Finset.Iic alpha).erase 0,
    ((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
      * (2 * Hermite.hermiteSupConst gamma)

theorem crossScaleMomentConst_nonneg (d m : ℕ) : 0 ≤ crossScaleMomentConst d m := by
  rw [crossScaleMomentConst]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by norm_num) (Hermite.hermiteSupConst_nonneg _))

/-- The nonzero-derivative tail of the moment multiplier. -/
def sepsMomentTail (eps : ℝ) (b : (Fin d → ℕ) → MixedCoeffField d d)
    (alpha : Fin d → ℕ) : MixedCoeffField d d :=
  fun k eta => ∑ gamma ∈ (Finset.Iic alpha).erase 0,
    sepsMomentTerm eps alpha gamma (b (alpha - gamma)) k eta

theorem sepsMoment_eq_Seps_add_tail (eps : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (alpha : Fin d → ℕ) :
    sepsMoment eps b alpha = Seps eps (b alpha) + sepsMomentTail eps b alpha := by
  classical
  rw [sepsMoment_eq_finsetSum_term]
  funext k eta
  rw [show Finset.Iic alpha = insert 0 ((Finset.Iic alpha).erase 0) by
    exact (Finset.insert_erase (by simp)).symm]
  simp only [Finset.sum_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
    not_false_eq_true, Pi.add_apply, sepsMomentTail]
  rw [sepsMomentTerm_zero]
  rfl

/-- Measurability, Sobolev-square finiteness, and the `X_low` estimate for the nonzero-derivative
tail across two scales. -/
theorem sepsMomentTail_sub_meas_fin_norm (P : LDParameters d) {eps eps' q M : ℝ}
    (heps : 0 < eps) (heps' : 0 < eps') (hmax : max eps eps' ≤ 1)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ alpha, AEStronglyMeasurable (mixedCoeffUncurry (b alpha)) (coeffMeasure d d))
    (hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (b alpha)) ≠ ⊤)
    (hbound : xlowNorm P q (fun alpha => mixedCoeffUncurry (b alpha)) ≤ M) :
    (∀ alpha, AEStronglyMeasurable (mixedCoeffUncurry
        (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha)) (coeffMeasure d d))
      ∧ (∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry
          (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha)) ≠ ⊤)
      ∧ xlowNorm P q (fun alpha => mixedCoeffUncurry
          (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha))
        ≤ crossScaleMomentConst d (Nat.floor P.m) * max eps eps' * M := by
  classical
  let term := fun (alpha gamma : Fin d → ℕ) =>
    sepsMomentTerm eps alpha gamma (b (alpha - gamma))
      - sepsMomentTerm eps' alpha gamma (b (alpha - gamma))
  have heq : ∀ alpha, sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha
      = fun k eta => ∑ gamma ∈ (Finset.Iic alpha).erase 0, term alpha gamma k eta := by
    intro alpha
    funext k eta
    simp only [sepsMomentTail, Pi.sub_apply, term, Finset.sum_sub_distrib]
  have htermMeas : ∀ alpha gamma,
      AEStronglyMeasurable (mixedCoeffUncurry (term alpha gamma)) (coeffMeasure d d) := by
    intro alpha gamma
    exact (aestronglyMeasurable_sepsMomentTerm eps alpha gamma (b (alpha - gamma))
      (hmeas _)).sub (aestronglyMeasurable_sepsMomentTerm eps' alpha gamma
        (b (alpha - gamma)) (hmeas _))
  have hsubmem : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ gamma,
      alpha - gamma ∈ multiIndexLeDeg d (Nat.floor P.m) :=
    fun alpha halpha gamma => Nonlinear.mem_multiIndexLeDeg_sub gamma halpha
  have hterm : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∀ gamma ∈ (Finset.Iic alpha).erase 0,
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (term alpha gamma)) ≠ ⊤
        ∧ sobolevNormQ q (mixedCoeffUncurry (term alpha gamma))
          ≤ ((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
              * (2 * Hermite.hermiteSupConst gamma) * max eps eps'
              * sobolevNormQ q (mixedCoeffUncurry (b (alpha - gamma))) := by
    intro alpha halpha gamma hgamma
    exact sobolevNormQ_sepsMomentTerm_sub_le heps heps' hmax q alpha gamma
      (Finset.ne_of_mem_erase hgamma) (b (alpha - gamma)) (hfin _ (hsubmem alpha halpha gamma))
  have houtMeas : ∀ alpha, AEStronglyMeasurable (mixedCoeffUncurry
      (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha)) (coeffMeasure d d) := by
    intro alpha
    rw [heq alpha]
    exact aestronglyMeasurable_coeffFinsetSum ((Finset.Iic alpha).erase 0) (term alpha)
      (fun gamma _ => htermMeas alpha gamma)
  have houtFin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry
        (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha)) ≠ ⊤ := by
    intro alpha halpha
    rw [heq alpha]
    exact weightedCoeffSq_coeffFinsetSum_ne_top q (term alpha) ((Finset.Iic alpha).erase 0)
      (fun gamma _ => htermMeas alpha gamma) (fun gamma hgamma => (hterm alpha halpha gamma hgamma).1)
  refine ⟨houtMeas, houtFin, ?_⟩
  have hX0 : 0 ≤ xlowNorm P q (fun alpha => mixedCoeffUncurry (b alpha)) :=
    xlowNorm_nonneg P q _
  have hM0 : 0 ≤ M := hX0.trans hbound
  have hmax0 : 0 ≤ max eps eps' := heps.le.trans (le_max_left _ _)
  have hper : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ q (mixedCoeffUncurry
          (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha))
        ≤ (∑ gamma ∈ (Finset.Iic alpha).erase 0,
            ((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
              * (2 * Hermite.hermiteSupConst gamma))
            * max eps eps' * xlowNorm P q (fun beta => mixedCoeffUncurry (b beta)) := by
    intro alpha halpha
    rw [heq alpha]
    refine le_trans (sobolevNormQ_finsetSum_le q ((Finset.Iic alpha).erase 0) (term alpha)
      (fun gamma _ => htermMeas alpha gamma)
      (fun gamma hgamma => (hterm alpha halpha gamma hgamma).1)) ?_
    calc
      ∑ gamma ∈ (Finset.Iic alpha).erase 0, sobolevNormQ q (mixedCoeffUncurry (term alpha gamma))
        ≤ ∑ gamma ∈ (Finset.Iic alpha).erase 0,
            (((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
              * (2 * Hermite.hermiteSupConst gamma) * max eps eps')
              * sobolevNormQ q (mixedCoeffUncurry (b (alpha - gamma))) := by
            exact Finset.sum_le_sum fun gamma hgamma => by
              simpa only [mul_assoc] using (hterm alpha halpha gamma hgamma).2
      _ ≤ ∑ gamma ∈ (Finset.Iic alpha).erase 0,
            (((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
              * (2 * Hermite.hermiteSupConst gamma) * max eps eps')
              * xlowNorm P q (fun beta => mixedCoeffUncurry (b beta)) := by
            refine Finset.sum_le_sum fun gamma _ => mul_le_mul_of_nonneg_left ?_ ?_
            · rw [xlowNorm_def]
              exact Finset.single_le_sum
                (f := fun beta => sobolevNormQ q (mixedCoeffUncurry (b beta)))
                (fun beta _ => sobolevNormQ_nonneg q _)
                (hsubmem alpha halpha gamma)
            · exact mul_nonneg
                (mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (by norm_num) (Hermite.hermiteSupConst_nonneg gamma))) hmax0
      _ = (∑ gamma ∈ (Finset.Iic alpha).erase 0,
            ((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
              * (2 * Hermite.hermiteSupConst gamma))
            * max eps eps' * xlowNorm P q (fun beta => mixedCoeffUncurry (b beta)) := by
            rw [Finset.sum_mul, Finset.sum_mul]
  rw [xlowNorm_def]
  calc
    ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ q (mixedCoeffUncurry
          (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha))
      ≤ ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          (∑ gamma ∈ (Finset.Iic alpha).erase 0,
            ((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
              * (2 * Hermite.hermiteSupConst gamma))
            * max eps eps' * xlowNorm P q (fun beta => mixedCoeffUncurry (b beta)) :=
        Finset.sum_le_sum hper
    _ = crossScaleMomentConst d (Nat.floor P.m) * max eps eps'
          * xlowNorm P q (fun beta => mixedCoeffUncurry (b beta)) := by
        rw [crossScaleMomentConst, Finset.sum_mul, Finset.sum_mul]
    _ ≤ crossScaleMomentConst d (Nat.floor P.m) * max eps eps' * M :=
        mul_le_mul_of_nonneg_left hbound
          (mul_nonneg (crossScaleMomentConst_nonneg d _) hmax0)

/-- The complete cross-scale `sepsMoment` interface used by the third remainder family.  The
zero-derivative term is charged to `varpi`; the finite nonzero tail is charged to the linear term
inside `jModulus`. -/
theorem sepsMoment_sub_meas_fin_norm (P : LDParameters d) {q eps eps' t M : ℝ}
    (hq : q0Admissible P q) (heps : 0 < eps) (heps' : 0 < eps')
    (hmax : max eps eps' ≤ 1)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ alpha, AEStronglyMeasurable (mixedCoeffUncurry (b alpha)) (coeffMeasure d d))
    (hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b alpha)) ≠ ⊤)
    (hM : ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (b alpha)) ≤ M) :
    (∀ alpha, AEStronglyMeasurable (mixedCoeffUncurry
        (sepsMoment eps b alpha - sepsMoment eps' b alpha)) (coeffMeasure d d))
      ∧ (∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry
          (sepsMoment eps b alpha - sepsMoment eps' b alpha)) ≠ ⊤)
      ∧ xlowNorm P q (fun alpha => mixedCoeffUncurry
          (sepsMoment eps b alpha - sepsMoment eps' b alpha))
        ≤ (varpi d P q eps eps'
            + crossScaleMomentConst d (Nat.floor P.m) * jModulus P q (max eps eps')) * M := by
  classical
  have hfinq : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (b alpha)) ≠ ⊤ := by
    intro alpha halpha
    exact ne_top_of_le_ne_top (hfin alpha halpha)
      (weightedCoeffSq_mono_weight
        (fun k eta => sobolevWeight_le_sobolevGevreyWeight P t hq.2.le k eta)
        (mixedCoeffUncurry (b alpha)))
  have hboundq : xlowNorm P q (fun alpha => mixedCoeffUncurry (b alpha)) ≤ M := by
    rw [xlowNorm_def]
    exact le_trans (Finset.sum_le_sum fun alpha halpha =>
      sobolevNormQ_le_gevreyNormB P t hq.2.le (hfin alpha halpha)) hM
  have htail := sepsMomentTail_sub_meas_fin_norm P heps heps' hmax b hmeas hfinq hboundq
  have hfullMeas : ∀ alpha, AEStronglyMeasurable (mixedCoeffUncurry
      (sepsMoment eps b alpha - sepsMoment eps' b alpha)) (coeffMeasure d d) := by
    intro alpha
    exact (aestronglyMeasurable_sepsMoment eps b alpha hmeas).sub
      (aestronglyMeasurable_sepsMoment eps' b alpha hmeas)
  have hsepsFin : ∀ e : ℝ, 0 < e → ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (sepsMoment e b alpha)) ≠ ⊤ := by
    intro e he alpha halpha
    exact (sobolevNormQ_sepsMoment_le he q b alpha hmeas
      (fun gamma _ => hfinq _ (Nonlinear.mem_multiIndexLeDeg_sub gamma halpha))).1
  have hfullFin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry
        (sepsMoment eps b alpha - sepsMoment eps' b alpha)) ≠ ⊤ := by
    intro alpha halpha
    exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight q)
      (aestronglyMeasurable_sepsMoment eps b alpha hmeas)
      (aestronglyMeasurable_sepsMoment eps' b alpha hmeas)
      (hsepsFin eps heps alpha halpha) (hsepsFin eps' heps' alpha halpha)
  refine ⟨hfullMeas, hfullFin, ?_⟩
  have hbaseMeas : ∀ alpha, AEStronglyMeasurable (mixedCoeffUncurry
      (Seps eps (b alpha) - Seps eps' (b alpha))) (coeffMeasure d d) := by
    intro alpha
    have hm1 := aestronglyMeasurable_sepsMomentTerm eps alpha 0 (b alpha) (hmeas alpha)
    have hm2 := aestronglyMeasurable_sepsMomentTerm eps' alpha 0 (b alpha) (hmeas alpha)
    rw [sepsMomentTerm_zero] at hm1 hm2
    change AEStronglyMeasurable
      (mixedCoeffUncurry (Seps eps (b alpha)) - mixedCoeffUncurry (Seps eps' (b alpha)))
      (coeffMeasure d d)
    exact hm1.sub hm2
  have hbaseFin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry
        (Seps eps (b alpha) - Seps eps' (b alpha))) ≠ ⊤ := by
    intro alpha halpha
    have hm1 := aestronglyMeasurable_sepsMomentTerm eps alpha 0 (b alpha) (hmeas alpha)
    have hm2 := aestronglyMeasurable_sepsMomentTerm eps' alpha 0 (b alpha) (hmeas alpha)
    rw [sepsMomentTerm_zero] at hm1 hm2
    exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight q)
      hm1 hm2
      (weightedCoeffSq_Seps_gain_ne_top 0 heps (b alpha) (by simpa using hfinq alpha halpha))
      (weightedCoeffSq_Seps_gain_ne_top 0 heps' (b alpha) (by simpa using hfinq alpha halpha))
  have hsplit : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ q (mixedCoeffUncurry (sepsMoment eps b alpha - sepsMoment eps' b alpha))
        ≤ sobolevNormQ q (mixedCoeffUncurry (Seps eps (b alpha) - Seps eps' (b alpha)))
          + sobolevNormQ q (mixedCoeffUncurry
            (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha)) := by
    intro alpha halpha
    have heq : sepsMoment eps b alpha - sepsMoment eps' b alpha
        = (Seps eps (b alpha) - Seps eps' (b alpha))
          + (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha) := by
      rw [sepsMoment_eq_Seps_add_tail, sepsMoment_eq_Seps_add_tail]
      abel
    rw [heq]
    exact sobolevNormQ_add_le q (hbaseMeas alpha) (htail.1 alpha)
      (hbaseFin alpha halpha) (htail.2.1 alpha halpha)
  have hsplitX : xlowNorm P q (fun alpha => mixedCoeffUncurry
        (sepsMoment eps b alpha - sepsMoment eps' b alpha))
      ≤ xlowNorm P q (fun alpha => mixedCoeffUncurry
          (Seps eps (b alpha) - Seps eps' (b alpha)))
        + xlowNorm P q (fun alpha => mixedCoeffUncurry
          (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha)) := by
    simp only [xlowNorm_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hsplit
  have hbase := Seps_sub_xlow_le P hq heps heps' hmax b hfin hM
  have hlin : max eps eps' ≤ jModulus P q (max eps eps') := by
    rw [jModulus]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (heps.le.trans (le_max_left _ _)) _)
  have htail' : xlowNorm P q (fun alpha => mixedCoeffUncurry
          (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha))
      ≤ crossScaleMomentConst d (Nat.floor P.m) * jModulus P q (max eps eps') * M := by
    exact htail.2.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlin (crossScaleMomentConst_nonneg d _))
      (le_trans (Finset.sum_nonneg fun alpha _ => gevreyNormB_nonneg P t _) hM))
  calc
    _ ≤ _ := hsplitX
    _ ≤ varpi d P q eps eps' * M
        + crossScaleMomentConst d (Nat.floor P.m) * jModulus P q (max eps eps') * M :=
      add_le_add hbase htail'
    _ = (varpi d P q eps eps'
          + crossScaleMomentConst d (Nat.floor P.m) * jModulus P q (max eps eps')) * M := by
      ring

/-! ## The streamed nonzero-derivative tail -/

/-- Polynomial surplus needed to pay for one streaming bracket on a nonzero derivative-symbol
difference. -/
noncomputable def crossScaleStreamOrder (P : LDParameters d) (q : ℝ) : ℝ :=
  max (q - P.sigma) 0

noncomputable def crossScaleStreamConst (P : LDParameters d) (q : ℝ) : ℝ :=
  (crossScaleStreamOrder P q / P.s / P.lamInf) ^ (crossScaleStreamOrder P q / P.s)
    * Real.exp (-(crossScaleStreamOrder P q / P.s))

theorem crossScaleStreamConst_nonneg (P : LDParameters d) (q : ℝ) :
    0 ≤ crossScaleStreamConst P q := by
  have hp : 0 ≤ crossScaleStreamOrder P q := by
    rw [crossScaleStreamOrder]
    exact le_max_right _ _
  have hs : 0 < P.s := by linarith [P.hs_lo]
  have hlam : 0 < P.lamInf := lamInf_pos P
  rw [crossScaleStreamConst]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

/-- The fixed Gevrey radius absorbs the single streaming bracket multiplying a nonzero
cross-scale derivative-symbol difference. -/
theorem sobolevWeight_mul_dtSymbol_mul_sepsDerivSymbol_sub_le_gevrey
    (P : LDParameters d) (q t : ℝ) {eps eps' : ℝ}
    (heps : 0 < eps) (heps' : 0 < eps') (hmax : max eps eps' ≤ 1)
    (gamma : Fin d → ℕ) (hgamma : gamma ≠ 0) (j : Fin d)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    sobolevWeight q k eta * ‖Nonlinear.dtSymbol t k eta j‖
        * |Nonlinear.sepsDerivSymbol eps gamma k eta
          - Nonlinear.sepsDerivSymbol eps' gamma k eta|
      ≤ (1 + |t|) * (2 * Hermite.hermiteSupConst gamma) * max eps eps'
          * crossScaleStreamConst P q
          * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta := by
  let X := mixedBracket k eta
  let p := crossScaleStreamOrder P q
  let A := crossScaleStreamConst P q
  have hX1 : (1 : ℝ) ≤ X := one_le_mixedBracket k eta
  have hX0 : 0 ≤ X := zero_le_one.trans hX1
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  have hp0 : 0 ≤ p := by dsimp [p, crossScaleStreamOrder]; exact le_max_right _ _
  have hs : 0 < P.s := by linarith [P.hs_lo]
  have hlam : 0 < P.lamInf := lamInf_pos P
  have hlamle : P.lamInf ≤ lam P t := (lamInf_lt_lam P t).le
  have hA0 : 0 ≤ A := by dsimp [A]; exact crossScaleStreamConst_nonneg P q
  have hpowOrder : q + 1 ≤ P.sigma + 1 + p := by
    dsimp [p, crossScaleStreamOrder]
    have := le_max_left (q - P.sigma) 0
    linarith
  have hpow : X ^ (q + 1) ≤ X ^ (P.sigma + 1 + p) :=
    Real.rpow_le_rpow_of_exponent_le hX1 hpowOrder
  have hsharp : X ^ p * Real.exp (-(P.lamInf * X ^ P.s)) ≤ A := by
    dsimp [A, crossScaleStreamConst]
    exact Analysis.rpow_mul_exp_neg_rpow_le hp0 hlam hs hX0
  have habs : X ^ p ≤ A * Real.exp (lam P t * X ^ P.s) := by
    calc
      X ^ p = (X ^ p * Real.exp (-(P.lamInf * X ^ P.s)))
          * Real.exp (P.lamInf * X ^ P.s) := by
            rw [mul_assoc, ← Real.exp_add]
            simp
      _ ≤ A * Real.exp (P.lamInf * X ^ P.s) :=
        mul_le_mul_of_nonneg_right hsharp (Real.exp_pos _).le
      _ ≤ A * Real.exp (lam P t * X ^ P.s) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hlamle (Real.rpow_nonneg hX0 _))) hA0
  have hgev : X ^ (q + 1)
      ≤ A * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta := by
    calc
      X ^ (q + 1) ≤ X ^ (P.sigma + 1 + p) := hpow
      _ = X ^ (P.sigma + 1) * X ^ p := by rw [Real.rpow_add hXpos]
      _ ≤ X ^ (P.sigma + 1) * (A * Real.exp (lam P t * X ^ P.s)) :=
        mul_le_mul_of_nonneg_left habs (Real.rpow_nonneg hX0 _)
      _ = A * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta := by
        rw [sobolevGevreyWeight]
        ring
  have hraw : sobolevWeight q k eta * ‖Nonlinear.dtSymbol t k eta j‖
        * |Nonlinear.sepsDerivSymbol eps gamma k eta
          - Nonlinear.sepsDerivSymbol eps' gamma k eta|
      ≤ (1 + |t|) * (2 * Hermite.hermiteSupConst gamma) * max eps eps'
          * X ^ (q + 1) := by
    have hdt := norm_dtSymbol_le t k eta j
    have hdiff := abs_sepsDerivSymbol_sub_le heps heps' hmax gamma hgamma k eta
    calc
      _ ≤ sobolevWeight q k eta * ((1 + |t|) * X)
          * (2 * Hermite.hermiteSupConst gamma * max eps eps') := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hdt (sobolevWeight_pos q k eta).le)
          hdiff (abs_nonneg _)
          (mul_nonneg (sobolevWeight_pos q k eta).le
            (mul_nonneg (by positivity) hX0))
      _ = (1 + |t|) * (2 * Hermite.hermiteSupConst gamma) * max eps eps'
          * X ^ (q + 1) := by
        change X ^ q * ((1 + |t|) * X)
            * (2 * Hermite.hermiteSupConst gamma * max eps eps')
          = _
        rw [Real.rpow_add_one hXpos.ne' q]
        ring
  have hcoef0 : 0 ≤ (1 + |t|) * (2 * Hermite.hermiteSupConst gamma) * max eps eps' :=
    mul_nonneg
      (mul_nonneg (by positivity)
        (mul_nonneg (by norm_num) (Hermite.hermiteSupConst_nonneg gamma)))
      (heps.le.trans (le_max_left _ _))
  calc
    _ ≤ ((1 + |t|) * (2 * Hermite.hermiteSupConst gamma) * max eps eps')
        * (A * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta) :=
      hraw.trans (mul_le_mul_of_nonneg_left hgev hcoef0)
    _ = _ := by dsimp [A]; ring

/-- Norm and finiteness of the streamed version of one nonzero cross-scale moment summand. -/
theorem sobolevNormQ_dtMul_sepsMomentTerm_sub_le_gevrey
    (P : LDParameters d) (q t : ℝ) {eps eps' : ℝ}
    (heps : 0 < eps) (heps' : 0 < eps') (hmax : max eps eps' ≤ 1)
    (alpha gamma : Fin d → ℕ) (hgamma : gamma ≠ 0)
    (c : MixedCoeffField d d) (j : Fin d)
    (hfin : weightedCoeffSq
      (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry c) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry
        (dtMul t (sepsMomentTerm eps alpha gamma c
          - sepsMomentTerm eps' alpha gamma c) j)) ≠ ⊤
      ∧ sobolevNormQ q (mixedCoeffUncurry
          (dtMul t (sepsMomentTerm eps alpha gamma c
            - sepsMomentTerm eps' alpha gamma c) j))
        ≤ (((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
            * (1 + |t|) * (2 * Hermite.hermiteSupConst gamma) * max eps eps'
            * crossScaleStreamConst P q)
          * gevreyNormB P t (mixedCoeffUncurry c) := by
  let C : ℝ := ((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
    * (1 + |t|) * (2 * Hermite.hermiteSupConst gamma) * max eps eps'
      * crossScaleStreamConst P q
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (by positivity))
          (mul_nonneg (by norm_num) (Hermite.hermiteSupConst_nonneg gamma)))
        (heps.le.trans (le_max_left _ _)))
      (crossScaleStreamConst_nonneg P q)
  have htransfer : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry
        (dtMul t (sepsMomentTerm eps alpha gamma c
          - sepsMomentTerm eps' alpha gamma c) j))
      ≤ weightedCoeffSq
          (fun k eta => C * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta)
          (mixedCoeffUncurry c) := by
    refine weightedCoeffSq_le_of_weight_norm_le
      (fun k eta => (sobolevWeight_pos q k eta).le)
      (fun k eta => mul_nonneg hC0
        (sobolevGevreyWeight_pos (P.sigma + 1) (lam P t) P.s k eta).le)
      (fun k eta => ?_)
    have heq : ‖mixedCoeffUncurry
          (dtMul t (sepsMomentTerm eps alpha gamma c
            - sepsMomentTerm eps' alpha gamma c) j) (k, eta)‖
        = ‖Nonlinear.dtSymbol t k eta j‖
          * ((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
          * |Nonlinear.sepsDerivSymbol eps gamma k eta
            - Nonlinear.sepsDerivSymbol eps' gamma k eta| * ‖c k eta‖ := by
      simp only [mixedCoeffUncurry_apply, dtMul_apply, Pi.sub_apply, sepsMomentTerm]
      have hins :
          ( ((Nonlinear.multiChoose alpha gamma : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, gamma j)
                * ((Nonlinear.sepsDerivSymbol eps gamma k eta : ℝ) : ℂ) * c k eta
            - ((Nonlinear.multiChoose alpha gamma : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, gamma j)
                * ((Nonlinear.sepsDerivSymbol eps' gamma k eta : ℝ) : ℂ) * c k eta)
          = ((Nonlinear.multiChoose alpha gamma : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, gamma j)
              * (((Nonlinear.sepsDerivSymbol eps gamma k eta
                - Nonlinear.sepsDerivSymbol eps' gamma k eta : ℝ) : ℂ)) * c k eta := by
        push_cast
        ring
      rw [hins, norm_mul, norm_mul, norm_mul, norm_mul,
        norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      ring
    rw [heq]
    simp only [mixedCoeffUncurry_apply]
    calc
      sobolevWeight q k eta *
          (‖Nonlinear.dtSymbol t k eta j‖
            * ((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
            * |Nonlinear.sepsDerivSymbol eps gamma k eta
              - Nonlinear.sepsDerivSymbol eps' gamma k eta| * ‖c k eta‖)
        = ((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
          * (sobolevWeight q k eta * ‖Nonlinear.dtSymbol t k eta j‖
            * |Nonlinear.sepsDerivSymbol eps gamma k eta
              - Nonlinear.sepsDerivSymbol eps' gamma k eta|) * ‖c k eta‖ := by ring
      _ ≤ ((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
          * ((1 + |t|) * (2 * Hermite.hermiteSupConst gamma) * max eps eps'
            * crossScaleStreamConst P q
            * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta) * ‖c k eta‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (sobolevWeight_mul_dtSymbol_mul_sepsDerivSymbol_sub_le_gevrey
              P q t heps heps' hmax gamma hgamma j k eta)
            (Nat.cast_nonneg _))
          (norm_nonneg _)
      _ = (C * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta) * ‖c k eta‖ := by
        dsimp [C]
        ring
  have hmajorant : weightedCoeffSq
        (fun k eta => C * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta)
        (mixedCoeffUncurry c) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_
      (weightedCoeffSq_le_of_le_mul hC0 (fun _ _ => le_rfl) (mixedCoeffUncurry c))
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hfin
  have houtfin := ne_top_of_le_ne_top hmajorant htransfer
  refine ⟨houtfin, ?_⟩
  calc
    _ ≤ Real.sqrt (weightedCoeffSq
        (fun k eta => C * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k eta)
        (mixedCoeffUncurry c)).toReal := by
      rw [sobolevNormQ_def]
      exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hmajorant htransfer)
    _ ≤ C * gevreyNormB P t (mixedCoeffUncurry c) :=
      coeffNorm_const_mul_gevrey P t hC0 _ hfin
    _ = _ := rfl

/-! ## A one-Sobolev-order cross-scale interface -/

/-- The Gaussian multiplier difference costs one Sobolev order at the linear scale rate. -/
theorem abs_sepsSymbol_sub_le_linear {eps eps' : ℝ} (heps : 0 < eps) (heps' : 0 < eps')
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    |sepsSymbol eps k eta - sepsSymbol eps' k eta|
      ≤ 2 * max eps eps' * mixedBracket k eta := by
  let x := max eps eps'
  let r := mixedBracket k eta
  have hx : 0 < x := lt_of_lt_of_le heps (le_max_left _ _)
  have hr : 0 < r := mixedBracket_pos k eta
  have he : eps ≤ x := le_max_left _ _
  have he' : eps' ≤ x := le_max_right _ _
  have hs0 := sepsSymbol_nonneg eps k eta
  have hs0' := sepsSymbol_nonneg eps' k eta
  have hs1 := sepsSymbol_le_one eps k eta
  have hs1' := sepsSymbol_le_one eps' k eta
  have htriv : |sepsSymbol eps k eta - sepsSymbol eps' k eta| ≤ 2 := by
    have habs : |sepsSymbol eps k eta - sepsSymbol eps' k eta| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    linarith
  by_cases hxr : 1 ≤ x * r
  · exact htriv.trans (by nlinarith)
  · have hx2 : eps ^ 2 ≤ x ^ 2 := by nlinarith
    have hx2' : eps' ^ 2 ≤ x ^ 2 := by nlinarith
    have hsqdiff : |eps ^ 2 - eps' ^ 2| ≤ x ^ 2 :=
      abs_sub_le_iff.mpr ⟨by nlinarith [sq_nonneg eps, sq_nonneg eps'], by nlinarith⟩
    have hmean := abs_sepsSymbol_sub_le eps eps' k eta
    have hprod : |eps ^ 2 - eps' ^ 2| * r ^ 2 ≤ x ^ 2 * r ^ 2 :=
      mul_le_mul_of_nonneg_right hsqdiff (sq_nonneg r)
    have hsmall : x ^ 2 * r ^ 2 ≤ x * r := by
      have hxr' : x * r < 1 := lt_of_not_ge hxr
      nlinarith [mul_pos hx hr]
    exact hmean.trans (hprod.trans (hsmall.trans (by nlinarith [mul_pos hx hr])))

/-- The zero multi-index symbol difference, priced with one additional Sobolev order. -/
theorem Seps_sub_xlow_le_one (P : LDParameters d) {q eps eps' M : ℝ}
    (heps : 0 < eps) (heps' : 0 < eps')
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q + 1)) (mixedCoeffUncurry (b alpha)) ≠ ⊤)
    (hM : xlowNorm P (q + 1) (fun alpha => mixedCoeffUncurry (b alpha)) ≤ M) :
    xlowNorm P q (fun alpha => mixedCoeffUncurry
        (Seps eps (b alpha) - Seps eps' (b alpha)))
      ≤ 2 * max eps eps' * M := by
  have hC0 : 0 ≤ 2 * max eps eps' := mul_nonneg (by norm_num)
    (lt_of_lt_of_le heps (le_max_left _ _)).le
  have hterm : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ q (mixedCoeffUncurry (Seps eps (b alpha) - Seps eps' (b alpha)))
        ≤ 2 * max eps eps' * sobolevNormQ (q + 1) (mixedCoeffUncurry (b alpha)) := by
    intro alpha halpha
    have h := sobolevNormQ_symbol_mul_le (q := q) (n := 1) hC0
      (fun k eta => ((sepsSymbol eps k eta - sepsSymbol eps' k eta : ℝ) : ℂ))
      (fun k eta => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        simpa only [Real.rpow_one] using abs_sepsSymbol_sub_le_linear heps heps' k eta)
      (b alpha) (by simpa only [add_comm] using hfin alpha halpha)
    rw [show Seps eps (b alpha) - Seps eps' (b alpha) = fun k eta =>
      ((sepsSymbol eps k eta - sepsSymbol eps' k eta : ℝ) : ℂ) * b alpha k eta by
        funext k eta
        simp only [Seps, Pi.sub_apply, Complex.ofReal_sub]
        ring]
    exact h.2
  rw [xlowNorm_def]
  calc
    _ ≤ ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        2 * max eps eps' * sobolevNormQ (q + 1) (mixedCoeffUncurry (b alpha)) :=
      Finset.sum_le_sum hterm
    _ = 2 * max eps eps' * xlowNorm P (q + 1)
        (fun alpha => mixedCoeffUncurry (b alpha)) := by
      rw [xlowNorm_def, Finset.mul_sum]
    _ ≤ 2 * max eps eps' * M := mul_le_mul_of_nonneg_left hM hC0

noncomputable def crossScaleMomentOneConst (d m : ℕ) : ℝ :=
  2 + crossScaleMomentConst d m

theorem crossScaleMomentOneConst_nonneg (d m : ℕ) : 0 ≤ crossScaleMomentOneConst d m := by
  rw [crossScaleMomentOneConst]
  exact add_nonneg (by norm_num) (crossScaleMomentConst_nonneg d m)

/-- Full moment-symbol difference using one additional Sobolev order instead of a Gevrey norm. -/
theorem sepsMoment_sub_meas_fin_norm_one (P : LDParameters d) {eps eps' q M : ℝ}
    (heps : 0 < eps) (heps' : 0 < eps') (hmax : max eps eps' ≤ 1)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ alpha, AEStronglyMeasurable (mixedCoeffUncurry (b alpha)) (coeffMeasure d d))
    (hfin1 : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q + 1)) (mixedCoeffUncurry (b alpha)) ≠ ⊤)
    (hbound1 : xlowNorm P (q + 1) (fun alpha => mixedCoeffUncurry (b alpha)) ≤ M) :
    (∀ alpha, AEStronglyMeasurable (mixedCoeffUncurry
        (sepsMoment eps b alpha - sepsMoment eps' b alpha)) (coeffMeasure d d))
      ∧ (∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry
          (sepsMoment eps b alpha - sepsMoment eps' b alpha)) ≠ ⊤)
      ∧ xlowNorm P q (fun alpha => mixedCoeffUncurry
          (sepsMoment eps b alpha - sepsMoment eps' b alpha))
        ≤ crossScaleMomentOneConst d (Nat.floor P.m) * max eps eps' * M := by
  have hfin0 : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (b alpha)) ≠ ⊤ :=
    fun alpha halpha => weightedCoeffSq_ne_top_of_exponent_le (by linarith) _
      (hfin1 alpha halpha)
  have hbound0 : xlowNorm P q (fun alpha => mixedCoeffUncurry (b alpha)) ≤ M :=
    (xlowNorm_mono_exponent P (by linarith)
      (fun alpha => mixedCoeffUncurry (b alpha)) hfin1).trans hbound1
  have htail := sepsMomentTail_sub_meas_fin_norm P heps heps' hmax b hmeas hfin0 hbound0
  have hbase := Seps_sub_xlow_le_one P heps heps' b hfin1 hbound1
  have hmeasOut : ∀ alpha, AEStronglyMeasurable (mixedCoeffUncurry
      (sepsMoment eps b alpha - sepsMoment eps' b alpha)) (coeffMeasure d d) :=
    fun alpha => (aestronglyMeasurable_sepsMoment eps b alpha hmeas).sub
      (aestronglyMeasurable_sepsMoment eps' b alpha hmeas)
  have hsplit : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      sepsMoment eps b alpha - sepsMoment eps' b alpha =
        (Seps eps (b alpha) - Seps eps' (b alpha))
          + (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha) := by
    intro alpha _
    rw [sepsMoment_eq_Seps_add_tail, sepsMoment_eq_Seps_add_tail]
    abel
  have hbaseMeas : ∀ alpha, AEStronglyMeasurable (mixedCoeffUncurry
      (Seps eps (b alpha) - Seps eps' (b alpha))) (coeffMeasure d d) := by
    intro alpha
    have hm1 := aestronglyMeasurable_sepsMomentTerm eps alpha 0 (b alpha) (hmeas alpha)
    have hm2 := aestronglyMeasurable_sepsMomentTerm eps' alpha 0 (b alpha) (hmeas alpha)
    rw [sepsMomentTerm_zero] at hm1 hm2
    change AEStronglyMeasurable
      (mixedCoeffUncurry (Seps eps (b alpha)) - mixedCoeffUncurry (Seps eps' (b alpha)))
      (coeffMeasure d d)
    exact hm1.sub hm2
  have hbaseFin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry
        (Seps eps (b alpha) - Seps eps' (b alpha))) ≠ ⊤ := by
    intro alpha halpha
    have hm1 := aestronglyMeasurable_sepsMomentTerm eps alpha 0 (b alpha) (hmeas alpha)
    have hm2 := aestronglyMeasurable_sepsMomentTerm eps' alpha 0 (b alpha) (hmeas alpha)
    rw [sepsMomentTerm_zero] at hm1 hm2
    exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight q) hm1 hm2
      (weightedCoeffSq_Seps_gain_ne_top 0 heps (b alpha) (by simpa using hfin0 alpha halpha))
      (weightedCoeffSq_Seps_gain_ne_top 0 heps' (b alpha) (by simpa using hfin0 alpha halpha))
  refine ⟨hmeasOut, ?_, ?_⟩
  · intro alpha halpha
    rw [hsplit alpha halpha]
    exact weightedCoeffSq_add_ne_top (measurable_sobolevWeight q)
      (hbaseMeas alpha) (htail.1 alpha) (hbaseFin alpha halpha) (htail.2.1 alpha halpha)
  · have hsum : xlowNorm P q (fun alpha => mixedCoeffUncurry
          (sepsMoment eps b alpha - sepsMoment eps' b alpha))
        ≤ xlowNorm P q (fun alpha => mixedCoeffUncurry
            (Seps eps (b alpha) - Seps eps' (b alpha)))
          + xlowNorm P q (fun alpha => mixedCoeffUncurry
            (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha)) := by
      simp only [xlowNorm_def, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun alpha halpha => by
        rw [hsplit alpha halpha]
        have heq : mixedCoeffUncurry
            ((Seps eps (b alpha) - Seps eps' (b alpha))
              + (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha)) =
            mixedCoeffUncurry (Seps eps (b alpha) - Seps eps' (b alpha))
              + mixedCoeffUncurry
                (sepsMomentTail eps b alpha - sepsMomentTail eps' b alpha) := by
          funext p
          rfl
        rw [heq]
        exact sobolevNormQ_add_le q (hbaseMeas alpha) (htail.1 alpha)
          (hbaseFin alpha halpha) (htail.2.1 alpha halpha)
    refine hsum.trans ((add_le_add hbase htail.2.2).trans_eq ?_)
    rw [crossScaleMomentOneConst]
    ring


end

end Limit

end LandauDamping
