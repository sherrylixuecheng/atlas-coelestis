import LandauDamping.Limit.Smoothing.MomentSum
import LandauDamping.Limit.Domination
import LandauDamping.Limit.CauchyRepair.Commutator
import LandauDamping.Limit.CauchyRepair.VectorProduct
import LandauDamping.Limit.Existence.FiniteMode
import LandauDamping.Limit.Existence.Duhamel
import LandauDamping.Limit.Scattering

/-! # Retained coefficient norms and uniform triangular multiplier constants

Only the retained indices enter the hypotheses. In particular, no pointwise Sobolev
embedding and no extra velocity moment is used by the multiplier bound.
Implementation checkpoint: elaboration is deferred under the user's no-build instruction.
-/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The admissible low Sobolev order is nonnegative: it exceeds the dimension.

`Limit.q0Admissible` is an `And`, so this is the projection its consumers keep re-deriving. -/
theorem _root_.LandauDamping.Limit.q0Admissible.nonneg {P : LDParameters d} {q0 : ℝ}
    (h : q0Admissible P q0) : (0 : ℝ) ≤ q0 :=
  le_trans (Nat.cast_nonneg d) h.1.le

/-- The Fourier mode normalization `(2π)^{d/2}` is positive.

The tree carries `PeriodicSynthesis.fourierModeNormalization_nonneg`; three sites below need the
strict form to divide by it. -/
theorem fourierModeNormalization_pos (d : ℕ) :
    0 < PeriodicSynthesis.fourierModeNormalization d := by
  rw [PeriodicSynthesis.fourierModeNormalization]
  positivity

/-- Sum of coefficient Sobolev norms through the retained moment order. -/
def retainedSobNorm (N : ℕ) (q : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) : ℝ :=
  ∑ alpha ∈ multiIndexLeDeg d N, sobolevNormQ q (mixedCoeffUncurry (a alpha))

theorem retainedSobNorm_nonneg (N : ℕ) (q : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) : 0 ≤ retainedSobNorm N q a :=
  Finset.sum_nonneg fun alpha _ => sobolevNormQ_nonneg q _

/-- A single retained coefficient's Sobolev norm is at most the retained sum.

`Finset.single_le_sum` with the summand named: the elaborator cannot guess it from the folded
`Limit.retainedSobNorm` on the right, so the sum is unfolded first. -/
theorem sobolevNormQ_le_retainedSobNorm {N : ℕ} (q : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d N) :
    sobolevNormQ q (mixedCoeffUncurry (a alpha)) ≤ retainedSobNorm N q a := by
  rw [retainedSobNorm]
  exact Finset.single_le_sum
    (f := fun beta : Fin d → ℕ => sobolevNormQ q (mixedCoeffUncurry (a beta)))
    (fun beta _ => sobolevNormQ_nonneg q _) halpha

/-- Total triangular multiplier row mass, uniformly in positive regularization scale. -/
def retainedSepsConst (d N : ℕ) : ℝ :=
  1 + ∑ alpha ∈ multiIndexLeDeg d N, ∑ gamma ∈ Finset.Iic alpha,
    (Nonlinear.multiChoose alpha gamma : ℝ) *
      |GaussianSymbol.SigmaConst d (∑ j, gamma j)|

theorem retainedSepsConst_pos (d N : ℕ) : 0 < retainedSepsConst d N := by
  have hsum : 0 ≤ ∑ alpha ∈ multiIndexLeDeg d N, ∑ gamma ∈ Finset.Iic alpha,
      (Nonlinear.multiChoose alpha gamma : ℝ) *
        |GaussianSymbol.SigmaConst d (∑ j, gamma j)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  unfold retainedSepsConst
  linarith

/-- Fixed combinatorial constant for the retained regularized right-hand side. -/
def retainedRhsConst (d N : ℕ) : ℝ :=
  ((multiIndexLeDeg d N).card : ℝ) * ((N : ℝ) + 1) *
    (1 + retainedSepsConst d N) ^ 2

theorem retainedRhsConst_pos (d N : ℕ) : 0 < retainedRhsConst d N := by
  have hzero : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d N :=
    mem_multiIndexLeDeg.mpr (by simp)
  have hcard : 0 < ((multiIndexLeDeg d N).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, hzero⟩
  have hseps := retainedSepsConst_pos d N
  unfold retainedRhsConst
  positivity

/-- Actual coefficient field mass, before Fourier synthesis normalization. -/
def retainedFieldMass (E : LatticeVec d → Fin d → ℂ) : ℝ :=
  ∑ j, ∑' k, ‖E k j‖

theorem retainedFieldMass_nonneg (E : LatticeVec d → Fin d → ℂ) :
    0 ≤ retainedFieldMass E :=
  Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => norm_nonneg _

/-- Positive-scale regularization preserves finiteness and the retained Sobolev norm,
with a constant fixed before the scale and the coefficient family. -/
theorem retainedSobNorm_sepsMoment_le {N : ℕ} {eps q : ℝ} (heps : 0 < eps)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ alpha ∈ multiIndexLeDeg d N,
      AEStronglyMeasurable (mixedCoeffUncurry (a alpha)) (coeffMeasure d d))
    (hfin : ∀ alpha ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (a alpha)) ≠ ⊤) :
    (∀ alpha ∈ multiIndexLeDeg d N,
      AEStronglyMeasurable (mixedCoeffUncurry (sepsMoment eps a alpha)) (coeffMeasure d d)) ∧
    (∀ alpha ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (sepsMoment eps a alpha)) ≠ ⊤) ∧
    retainedSobNorm N q (sepsMoment eps a) ≤
      retainedSepsConst d N * retainedSobNorm N q a := by
  classical
  let c : (Fin d → ℕ) → (Fin d → ℕ) → ℝ := fun alpha gamma =>
    (Nonlinear.multiChoose alpha gamma : ℝ) *
      |GaussianSymbol.SigmaConst d (∑ j, gamma j)|
  have hc : ∀ alpha gamma, 0 ≤ c alpha gamma := fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hsub : ∀ alpha ∈ multiIndexLeDeg d N, ∀ gamma : Fin d → ℕ,
      alpha - gamma ∈ multiIndexLeDeg d N :=
    fun _ halpha gamma => Nonlinear.mem_multiIndexLeDeg_sub gamma halpha
  have htermMeas : ∀ alpha ∈ multiIndexLeDeg d N, ∀ gamma ∈ Finset.Iic alpha,
      AEStronglyMeasurable
        (mixedCoeffUncurry (sepsMomentTerm eps alpha gamma (a (alpha - gamma))))
        (coeffMeasure d d) := fun alpha halpha gamma _ =>
    aestronglyMeasurable_sepsMomentTerm eps alpha gamma _
      (hmeas _ (hsub alpha halpha gamma))
  have hterm : ∀ alpha ∈ multiIndexLeDeg d N, ∀ gamma ∈ Finset.Iic alpha,
      weightedCoeffSq (sobolevWeight q)
        (mixedCoeffUncurry (sepsMomentTerm eps alpha gamma (a (alpha - gamma)))) ≠ ⊤ ∧
      sobolevNormQ q
        (mixedCoeffUncurry (sepsMomentTerm eps alpha gamma (a (alpha - gamma)))) ≤
        c alpha gamma * retainedSobNorm N q a := by
    intro alpha halpha gamma _
    have h := sobolevNormQ_sepsMomentTerm_le heps q alpha gamma _
      (hfin _ (hsub alpha halpha gamma))
    refine ⟨h.1, h.2.trans ?_⟩
    have hn : sobolevNormQ q (mixedCoeffUncurry (a (alpha - gamma))) ≤
        retainedSobNorm N q a :=
      sobolevNormQ_le_retainedSobNorm q a (hsub alpha halpha gamma)
    have hSigma := GaussianSymbol.SigmaConst_nonneg d (∑ j, gamma j)
    simpa only [c, abs_of_nonneg hSigma] using
      mul_le_mul_of_nonneg_left hn (hc alpha gamma)
  have hmeasOut : ∀ alpha ∈ multiIndexLeDeg d N,
      AEStronglyMeasurable (mixedCoeffUncurry (sepsMoment eps a alpha))
        (coeffMeasure d d) := by
    intro alpha halpha
    rw [sepsMoment_eq_finsetSum_term eps a alpha]
    exact aestronglyMeasurable_coeffFinsetSum (Finset.Iic alpha)
      (fun gamma => sepsMomentTerm eps alpha gamma (a (alpha - gamma)))
      (fun gamma hgamma => htermMeas alpha halpha gamma hgamma)
  have hfinOut : ∀ alpha ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (sepsMoment eps a alpha)) ≠ ⊤ := by
    intro alpha halpha
    rw [sepsMoment_eq_finsetSum_term eps a alpha]
    exact weightedCoeffSq_coeffFinsetSum_ne_top q _ _
      (htermMeas alpha halpha) (fun gamma hgamma => (hterm alpha halpha gamma hgamma).1)
  refine ⟨hmeasOut, hfinOut, ?_⟩
  have hrow : ∀ alpha ∈ multiIndexLeDeg d N,
      sobolevNormQ q (mixedCoeffUncurry (sepsMoment eps a alpha)) ≤
        (∑ gamma ∈ Finset.Iic alpha, c alpha gamma) * retainedSobNorm N q a := by
    intro alpha halpha
    rw [sepsMoment_eq_finsetSum_term eps a alpha]
    refine (sobolevNormQ_finsetSum_le q _ _ (htermMeas alpha halpha)
      (fun gamma hgamma => (hterm alpha halpha gamma hgamma).1)).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun gamma hgamma => (hterm alpha halpha gamma hgamma).2
  calc
    retainedSobNorm N q (sepsMoment eps a) ≤
        ∑ alpha ∈ multiIndexLeDeg d N,
          (∑ gamma ∈ Finset.Iic alpha, c alpha gamma) * retainedSobNorm N q a :=
      Finset.sum_le_sum hrow
    _ = (∑ alpha ∈ multiIndexLeDeg d N, ∑ gamma ∈ Finset.Iic alpha, c alpha gamma) *
        retainedSobNorm N q a := by rw [Finset.sum_mul]
    _ ≤ retainedSepsConst d N * retainedSobNorm N q a := by
      apply mul_le_mul_of_nonneg_right _ (retainedSobNorm_nonneg N q a)
      dsimp [retainedSepsConst, c]
      linarith

/-- The streaming moment derivative costs one frequency weight, not an extra moment. -/
theorem retained_dtMoment_le {N : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ alpha ∈ multiIndexLeDeg d N,
      AEStronglyMeasurable (mixedCoeffUncurry (a alpha)) (coeffMeasure d d))
    (hfin : ∀ alpha ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevWeight 1) (mixedCoeffUncurry (a alpha)) ≠ ⊤)
    (j : Fin d) :
    (∀ alpha ∈ multiIndexLeDeg d N,
      AEStronglyMeasurable (mixedCoeffUncurry (dtMoment t a alpha j)) (coeffMeasure d d)) ∧
    (∀ alpha ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevWeight 0) (mixedCoeffUncurry (dtMoment t a alpha j)) ≠ ⊤) ∧
    retainedSobNorm N 0 (fun alpha => dtMoment t a alpha j) ≤
      (((multiIndexLeDeg d N).card : ℝ) * ((N : ℝ) + 1)) *
        (1 + t) * retainedSobNorm N 1 a := by
  classical
  have hsub : ∀ alpha ∈ multiIndexLeDeg d N,
      alpha - Pi.single j 1 ∈ multiIndexLeDeg d N :=
    fun _ halpha => Nonlinear.mem_multiIndexLeDeg_sub _ halpha
  have hf0 : ∀ alpha ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevWeight 0) (mixedCoeffUncurry (a alpha)) ≠ ⊤ :=
    fun alpha halpha => weightedCoeffSq_ne_top_of_exponent_le (by norm_num) _ (hfin alpha halpha)
  have hnorm : ∀ alpha ∈ multiIndexLeDeg d N,
      sobolevNormQ 1 (mixedCoeffUncurry (a alpha)) ≤ retainedSobNorm N 1 a :=
    fun _ halpha => sobolevNormQ_le_retainedSobNorm 1 a halpha
  have hnorm0 : ∀ alpha ∈ multiIndexLeDeg d N,
      sobolevNormQ 0 (mixedCoeffUncurry (a alpha)) ≤ retainedSobNorm N 1 a :=
    fun alpha halpha => (sobolevNormQ_mono_exponent (by norm_num) _
      (hfin alpha halpha)).trans (hnorm alpha halpha)
  have hbound : ∀ alpha ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevWeight 0) (mixedCoeffUncurry (dtMoment t a alpha j)) ≠ ⊤ ∧
      sobolevNormQ 0 (mixedCoeffUncurry (dtMoment t a alpha j)) ≤
        ((N : ℝ) + 1) * (1 + t) * retainedSobNorm N 1 a := by
    intro alpha halpha
    have hb := sobolevNormQ_dtMoment_le 0 t a alpha j (hmeas alpha halpha)
      (hmeas _ (hsub alpha halpha)) (by simpa using hfin alpha halpha)
      (hf0 _ (hsub alpha halpha))
    refine ⟨hb.1, hb.2.trans ?_⟩
    simp only [zero_add, abs_of_nonneg ht]
    have halphaN : (alpha j : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.single_le_sum (fun i _ => Nat.zero_le (alpha i))
        (Finset.mem_univ j)).trans (mem_multiIndexLeDeg.mp halpha)
    have hA := mul_le_mul_of_nonneg_left (hnorm alpha halpha)
      (show 0 ≤ 1 + t by linarith)
    have hB := mul_le_mul_of_nonneg_left (hnorm0 _ (hsub alpha halpha))
      (Nat.cast_nonneg (alpha j) : (0 : ℝ) ≤ (alpha j : ℝ))
    have hC := mul_le_mul_of_nonneg_right halphaN (retainedSobNorm_nonneg N 1 a)
    have hD : 0 ≤ (N : ℝ) * t * retainedSobNorm N 1 a :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg N) ht) (retainedSobNorm_nonneg N 1 a)
    nlinarith
  refine ⟨?_, (fun alpha halpha => (hbound alpha halpha).1), ?_⟩
  · intro alpha halpha
    have hmA := aestronglyMeasurable_symbol_mul
      (μs := fun k eta => Nonlinear.dtSymbol t k eta j)
      (measurable_dtSymbol_uncurry t j) (a alpha) (hmeas alpha halpha)
    have hmB := (hmeas _ (hsub alpha halpha)).const_mul ((alpha j : ℕ) : ℂ)
    exact hmA.add hmB
  · calc
      retainedSobNorm N 0 (fun alpha => dtMoment t a alpha j) ≤
          ∑ _alpha ∈ multiIndexLeDeg d N,
            ((N : ℝ) + 1) * (1 + t) * retainedSobNorm N 1 a :=
        Finset.sum_le_sum fun alpha halpha => (hbound alpha halpha).2
      _ = (((multiIndexLeDeg d N).card : ℝ) * ((N : ℝ) + 1)) *
          (1 + t) * retainedSobNorm N 1 a := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- The equilibrium velocity-gradient coefficients are the streaming moment coefficients at
time zero.  This lets the background term reuse the same one-weight estimate as the quadratic
term, without a separate regularity hypothesis. -/
theorem gradVCoeff_apply_eq_dtMoment_zero
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (alpha : Fin d → ℕ) (j : Fin d) :
    gradVCoeff f0 alpha j = dtMoment 0 f0 alpha j := by
  funext k eta
  rw [gradVCoeff_apply, dtMoment_apply, Nonlinear.dtSymbol_apply]
  simp only [zero_smul, sub_zero]

/-- Retained `L²` control of every component of the equilibrium velocity gradient. -/
theorem retained_gradVCoeff_le {N : ℕ}
    (f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ alpha ∈ multiIndexLeDeg d N,
      AEStronglyMeasurable (mixedCoeffUncurry (f0 alpha)) (coeffMeasure d d))
    (hfin : ∀ alpha ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevWeight 1) (mixedCoeffUncurry (f0 alpha)) ≠ ⊤)
    (j : Fin d) :
    (∀ alpha ∈ multiIndexLeDeg d N,
      AEStronglyMeasurable (mixedCoeffUncurry (gradVCoeff f0 alpha j))
        (coeffMeasure d d)) ∧
    (∀ alpha ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevWeight 0)
        (mixedCoeffUncurry (gradVCoeff f0 alpha j)) ≠ ⊤) ∧
    retainedSobNorm N 0 (fun alpha => gradVCoeff f0 alpha j) ≤
      (((multiIndexLeDeg d N).card : ℝ) * ((N : ℝ) + 1)) * retainedSobNorm N 1 f0 := by
  have h := retained_dtMoment_le (N := N) (t := 0) (by norm_num) f0 hmeas hfin j
  simpa only [gradVCoeff_apply_eq_dtMoment_zero, add_zero, mul_one] using h

/-- Full retained Gevrey energy controls the H1 norm at every lower retained order. -/
theorem retained_h1_le_energy {P : LDParameters d} {N : ℕ} (hN : N ≤ Nat.floor P.m)
    (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (a alpha)) (coeffMeasure d d))
    (hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (a alpha)) ≠ ⊤) :
    (∀ alpha ∈ multiIndexLeDeg d N,
      AEStronglyMeasurable (mixedCoeffUncurry (a alpha)) (coeffMeasure d d)) ∧
    (∀ alpha ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevWeight 1) (mixedCoeffUncurry (a alpha)) ≠ ⊤) ∧
    retainedSobNorm N 1 a ≤
      EnergyBootstrap.enerFun P (fun _ alpha => mixedCoeffUncurry (a alpha)) t := by
  classical
  have hsub : multiIndexLeDeg d N ⊆ multiIndexLeDeg d (Nat.floor P.m) :=
    fun alpha halpha => mem_multiIndexLeDeg.mpr ((mem_multiIndexLeDeg.mp halpha).trans hN)
  have hq : (1 : ℝ) ≤ P.sigma + 1 := by
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hb := P.hb
    have hsigma := P.hsigma
    linarith
  refine ⟨(fun alpha halpha => hmeas alpha (hsub halpha)), ?_, ?_⟩
  · intro alpha halpha
    exact ne_top_of_le_ne_top (hfin alpha (hsub halpha))
      (weightedCoeffSq_mono_weight
        (fun k eta => sobolevWeight_le_sobolevGevreyWeight P t hq k eta) _)
  · calc
      retainedSobNorm N 1 a ≤ ∑ alpha ∈ multiIndexLeDeg d N,
          gevreyNormB P t (mixedCoeffUncurry (a alpha)) :=
        Finset.sum_le_sum fun alpha halpha =>
          sobolevNormQ_le_gevreyNormB P t hq (hfin alpha (hsub halpha))
      _ ≤ EnergyBootstrap.enerFun P (fun _ alpha => mixedCoeffUncurry (a alpha)) t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun alpha _ _ => gevreyNormB_nonneg P t _)

/-- An unweighted vector shear costs only the lattice `L¹` mass of the field.
The explicit summability hypothesis records exactly when the defining `tsum` may be split into
its finitely many vector components; regularized fields discharge it from their finite support. -/
theorem sobolevNormQ_shearDot_vector_zero_le (t : ℝ)
    (E : LatticeVec d → Fin d → ℂ) (u : Fin d → MixedCoeffField d d)
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hu : ∀ j : Fin d,
      AEStronglyMeasurable (mixedCoeffUncurry (u j)) (coeffMeasure d d))
    (hufin : ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight 0) (mixedCoeffUncurry (u j)) ≠ ⊤)
    (hsum : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      Summable fun l : LatticeVec d =>
        E l j * u j (k - l) (eta - t • latticeToEuclidean l)) :
    AEStronglyMeasurable (mixedCoeffUncurry (shearDot t E u)) (coeffMeasure d d) ∧
    weightedCoeffSq (sobolevWeight 0) (mixedCoeffUncurry (shearDot t E u)) ≠ ⊤ ∧
    sobolevNormQ 0 (mixedCoeffUncurry (shearDot t E u)) ≤
      ∑ j : Fin d, (∑' l : LatticeVec d, ‖E l j‖) *
        sobolevNormQ 0 (mixedCoeffUncurry (u j)) := by
  classical
  have hufib : ∀ (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (u j k) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro j k
    have hj := hu j
    rw [coeffMeasure_eq_prod] at hj
    exact Measure.ae_count_iff.mp hj.prodMk_left k
  have hslot : ∀ j : Fin d,
      sobolevNormQ 0
          (mixedCoeffUncurry (shearDot t (singleField E j) (fun _ => u j))) ≤
        (∑' l : LatticeVec d, ‖E l j‖) *
          sobolevNormQ 0 (mixedCoeffUncurry (u j)) := by
    intro j
    apply sobolevNormQ_zero_le_of_shearConv_majorant t
      (shearDot t (singleField E j) (fun _ => u j)) (u j)
      (fun l => ‖E l j‖) (fun l => norm_nonneg _) (hE j) (hufib j) (hufin j)
    intro k eta
    have h := enorm_shearDot_scalar_le t (singleField E j) (u j) k eta
    simpa only [sum_norm_singleField, sobolevWeight_apply, Real.rpow_zero,
      Complex.ofReal_one, one_mul] using h
  have hmeasSlot : ∀ j : Fin d,
      AEStronglyMeasurable
        (mixedCoeffUncurry (shearDot t (singleField E j) (fun _ => u j)))
        (coeffMeasure d d) := by
    intro j
    apply aestronglyMeasurable_coeffMeasure_of_forall_slice
    intro k
    apply aestronglyMeasurable_shearDot t (singleField E j) (fun _ => u j)
      (fun _ k' => hufib j k') k
    exact Filter.Eventually.of_forall fun eta =>
      (hsum k eta j).congr fun l => (sum_singleField_mul E j l _).symm
  have hrewrite : shearDot t E u =
      fun k eta => ∑ j : Fin d, shearDot t (singleField E j) (fun _ => u j) k eta := by
    funext k eta
    exact shearDot_eq_sum_singleField t E u k eta (fun j => hsum k eta j)
  have hfinSlot : ∀ j : Fin d, weightedCoeffSq (sobolevWeight 0)
      (mixedCoeffUncurry (shearDot t (singleField E j) (fun _ => u j))) ≠ ⊤ := by
    intro j
    exact weightedCoeffSq_ne_top_of_ennMixedL2_le _
      (show ennMixedL2 (fun k eta => ENNReal.ofReal (sobolevWeight 0 k eta) *
          ‖shearDot t (singleField E j) (fun _ => u j) k eta‖ₑ) ≤
          ENNReal.ofReal ((∑' l : LatticeVec d, ‖E l j‖) *
            sobolevNormQ 0 (mixedCoeffUncurry (u j))) by
        have hpoint : ∀ k eta,
            ‖shearDot t (singleField E j) (fun _ => u j) k eta‖ₑ ≤
              ∑' l : LatticeVec d, ENNReal.ofReal ‖E l j‖ *
                ‖u j (k - l) (eta - t • latticeToEuclidean l)‖ₑ := by
          intro k eta
          simpa only [sum_norm_singleField] using
            enorm_shearDot_scalar_le t (singleField E j) (u j) k eta
        have hconv := Nonlinear.ennMixedL2_enorm_shearConv_le t
          (fun l : LatticeVec d => ENNReal.ofReal ‖E l j‖) (u j) (hufib j)
        rw [ENNReal.ofReal_mul (tsum_nonneg fun l => norm_nonneg (E l j)),
          ENNReal.ofReal_tsum_of_nonneg (fun l => norm_nonneg _) (hE j),
          ← ennMixedL2_weighted_eq_ofReal_sobolevNormQ (u j) (hufin j)]
        simpa only [sobolevWeight_apply, Real.rpow_zero, ENNReal.ofReal_one, one_mul] using
          (ennMixedL2_mono hpoint).trans hconv)
  have hmeasOut : AEStronglyMeasurable (mixedCoeffUncurry (shearDot t E u))
      (coeffMeasure d d) := by
    rw [hrewrite]
    exact aestronglyMeasurable_coeffFinsetSum Finset.univ
      (fun j => shearDot t (singleField E j) (fun _ => u j)) (fun j _ => hmeasSlot j)
  have hfinOut : weightedCoeffSq (sobolevWeight 0)
      (mixedCoeffUncurry (shearDot t E u)) ≠ ⊤ := by
    rw [hrewrite]
    exact weightedCoeffSq_coeffFinsetSum_ne_top 0 _ _
      (fun j _ => hmeasSlot j) (fun j _ => hfinSlot j)
  refine ⟨hmeasOut, hfinOut, ?_⟩
  rw [hrewrite]
  refine (sobolevNormQ_finsetSum_le 0 Finset.univ
    (fun j => shearDot t (singleField E j) (fun _ => u j))
    (fun j _ => hmeasSlot j) ?_).trans ?_
  · intro j _
    exact hfinSlot j
  · exact Finset.sum_le_sum fun j _ => hslot j

/-- The complete regularized profile right-hand side is uniformly `L²` at every retained
moment.  The field occurs only through its lattice `L¹` mass; both Gaussian moment operators
are paid for by `retainedSepsConst`, while streaming spends exactly one Sobolev weight. -/
theorem regProfileRhs_retained_eLpNorm_le {N : ℕ} {eps t : ℝ}
    (heps : 0 < eps) (ht : 0 ≤ t) (W : LatticeVec d → ℂ)
    (a f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (haMeas : ∀ alpha ∈ multiIndexLeDeg d N,
      AEStronglyMeasurable (mixedCoeffUncurry (a alpha)) (coeffMeasure d d))
    (haFin : ∀ alpha ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevWeight 1) (mixedCoeffUncurry (a alpha)) ≠ ⊤)
    (hf0Meas : ∀ alpha ∈ multiIndexLeDeg d N,
      AEStronglyMeasurable (mixedCoeffUncurry (f0 alpha)) (coeffMeasure d d))
    (hf0Fin : ∀ alpha ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevWeight 1) (mixedCoeffUncurry (f0 alpha)) ≠ ⊤)
    (hE : ∀ j : Fin d, Summable fun k : LatticeVec d =>
      ‖fieldCoeff eps W (a 0) t k j‖) :
    (∀ alpha ∈ multiIndexLeDeg d N, MemLp
      (mixedCoeffUncurry (regProfileRhs eps W f0 t a alpha)) 2 (coeffMeasure d d)) ∧
    (∑ alpha ∈ multiIndexLeDeg d N, eLpNorm
      (mixedCoeffUncurry (regProfileRhs eps W f0 t a alpha)) 2 (coeffMeasure d d)) ≤
      ENNReal.ofReal (retainedRhsConst d N *
        (retainedSobNorm N 1 f0 + retainedSobNorm N 1 a) *
        (1 + t) * retainedFieldMass (fieldCoeff eps W (a 0) t)) := by
  classical
  let E := fieldCoeff eps W (a 0) t
  let C0 : ℝ := ((multiIndexLeDeg d N).card : ℝ) * ((N : ℝ) + 1)
  have hsep := retainedSobNorm_sepsMoment_le (N := N) heps a haMeas haFin
  have hdt : ∀ j : Fin d,
      (∀ beta ∈ multiIndexLeDeg d N, AEStronglyMeasurable
        (mixedCoeffUncurry (dtMoment t (sepsMoment eps a) beta j)) (coeffMeasure d d)) ∧
      (∀ beta ∈ multiIndexLeDeg d N, weightedCoeffSq (sobolevWeight 0)
        (mixedCoeffUncurry (dtMoment t (sepsMoment eps a) beta j)) ≠ ⊤) ∧
      retainedSobNorm N 0 (fun beta => dtMoment t (sepsMoment eps a) beta j) ≤
        C0 * (1 + t) * retainedSepsConst d N * retainedSobNorm N 1 a := by
    intro j
    have h := retained_dtMoment_le (N := N) ht (sepsMoment eps a) hsep.1 hsep.2.1 j
    refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
    have hC0 : (0 : ℝ) ≤ C0 := by
      have hpos : (0 : ℝ) ≤ ((multiIndexLeDeg d N).card : ℝ) * ((N : ℝ) + 1) := by positivity
      exact hpos
    have ht1 : (0 : ℝ) ≤ 1 + t := by linarith
    calc C0 * (1 + t) * retainedSobNorm N 1 (sepsMoment eps a)
        ≤ C0 * (1 + t) * (retainedSepsConst d N * retainedSobNorm N 1 a) :=
          mul_le_mul_of_nonneg_left hsep.2.2 (mul_nonneg hC0 ht1)
      _ = C0 * (1 + t) * retainedSepsConst d N * retainedSobNorm N 1 a := by ring
  let g : (Fin d → ℕ) → MixedCoeffField d d := fun beta =>
    shearDot t E (dtMoment t (sepsMoment eps a) beta)
  have hg : ∀ beta ∈ multiIndexLeDeg d N,
      AEStronglyMeasurable (mixedCoeffUncurry (g beta)) (coeffMeasure d d) ∧
      weightedCoeffSq (sobolevWeight 0) (mixedCoeffUncurry (g beta)) ≠ ⊤ ∧
      sobolevNormQ 0 (mixedCoeffUncurry (g beta)) ≤
        retainedFieldMass E * (C0 * (1 + t) * retainedSepsConst d N *
          retainedSobNorm N 1 a) := by
    intro beta hbeta
    have hs := sobolevNormQ_shearDot_vector_zero_le t E
      (dtMoment t (sepsMoment eps a) beta) hE
      (fun j => (hdt j).1 beta hbeta) (fun j => (hdt j).2.1 beta hbeta)
      (shearSummable_reg heps W (a 0) t (dtMoment t (sepsMoment eps a) beta))
    refine ⟨hs.1, hs.2.1, hs.2.2.trans ?_⟩
    calc
      (∑ j : Fin d, (∑' l, ‖E l j‖) * sobolevNormQ 0
          (mixedCoeffUncurry (dtMoment t (sepsMoment eps a) beta j)))
          ≤ ∑ j : Fin d, (∑' l, ‖E l j‖) *
              (C0 * (1 + t) * retainedSepsConst d N * retainedSobNorm N 1 a) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          ((sobolevNormQ_le_retainedSobNorm 0
            (fun beta => dtMoment t (sepsMoment eps a) beta j) hbeta).trans
            (hdt j).2.2) (tsum_nonneg fun l => norm_nonneg _)
      _ = retainedFieldMass E * (C0 * (1 + t) * retainedSepsConst d N *
            retainedSobNorm N 1 a) := by rw [retainedFieldMass, Finset.sum_mul]
  have hgNorm : retainedSobNorm N 0 g ≤
      retainedFieldMass E * (C0 * (1 + t) * retainedSepsConst d N *
        retainedSobNorm N 1 a) := by
    calc
      retainedSobNorm N 0 g ≤ ∑ beta ∈ multiIndexLeDeg d N,
          ∑ j : Fin d, (∑' l, ‖E l j‖) * sobolevNormQ 0
            (mixedCoeffUncurry (dtMoment t (sepsMoment eps a) beta j)) :=
        Finset.sum_le_sum fun beta hbeta =>
          (sobolevNormQ_shearDot_vector_zero_le t E
            (dtMoment t (sepsMoment eps a) beta) hE
            (fun j => (hdt j).1 beta hbeta) (fun j => (hdt j).2.1 beta hbeta)
            (shearSummable_reg heps W (a 0) t
              (dtMoment t (sepsMoment eps a) beta))).2.2
      _ = ∑ j : Fin d, (∑' l, ‖E l j‖) *
          retainedSobNorm N 0 (fun beta => dtMoment t (sepsMoment eps a) beta j) := by
        rw [Finset.sum_comm]; simp only [retainedSobNorm, Finset.mul_sum]
      _ ≤ ∑ j : Fin d, (∑' l, ‖E l j‖) *
          (C0 * (1 + t) * retainedSepsConst d N * retainedSobNorm N 1 a) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdt j).2.2
          (tsum_nonneg fun l => norm_nonneg _)
      _ = retainedFieldMass E * (C0 * (1 + t) * retainedSepsConst d N *
            retainedSobNorm N 1 a) := by rw [retainedFieldMass, Finset.sum_mul]
  have hquad := retainedSobNorm_sepsMoment_le (N := N) heps g
    (fun beta hbeta => (hg beta hbeta).1) (fun beta hbeta => (hg beta hbeta).2.1)
  have hgrad := fun j : Fin d => retained_gradVCoeff_le (N := N) f0 hf0Meas hf0Fin j
  let bg : (Fin d → ℕ) → MixedCoeffField d d := fun alpha =>
    shearDot t E (gradVCoeff f0 alpha)
  have hbg : ∀ alpha ∈ multiIndexLeDeg d N,
      AEStronglyMeasurable (mixedCoeffUncurry (bg alpha)) (coeffMeasure d d) ∧
      weightedCoeffSq (sobolevWeight 0) (mixedCoeffUncurry (bg alpha)) ≠ ⊤ := by
    intro alpha halpha
    have hs := sobolevNormQ_shearDot_vector_zero_le t E (gradVCoeff f0 alpha) hE
      (fun j => (hgrad j).1 alpha halpha) (fun j => (hgrad j).2.1 alpha halpha)
      (shearSummable_reg heps W (a 0) t (gradVCoeff f0 alpha))
    exact ⟨hs.1, hs.2.1⟩
  have hbgNorm : retainedSobNorm N 0 bg ≤
      retainedFieldMass E * (C0 * retainedSobNorm N 1 f0) := by
    calc
      retainedSobNorm N 0 bg ≤ ∑ alpha ∈ multiIndexLeDeg d N,
          ∑ j : Fin d, (∑' l, ‖E l j‖) * sobolevNormQ 0
            (mixedCoeffUncurry (gradVCoeff f0 alpha j)) :=
        Finset.sum_le_sum fun alpha halpha =>
          (sobolevNormQ_shearDot_vector_zero_le t E (gradVCoeff f0 alpha) hE
            (fun j => (hgrad j).1 alpha halpha) (fun j => (hgrad j).2.1 alpha halpha)
            (shearSummable_reg heps W (a 0) t (gradVCoeff f0 alpha))).2.2
      _ = ∑ j : Fin d, (∑' l, ‖E l j‖) *
          retainedSobNorm N 0 (fun alpha => gradVCoeff f0 alpha j) := by
        rw [Finset.sum_comm]; simp only [retainedSobNorm, Finset.mul_sum]
      _ ≤ ∑ j : Fin d, (∑' l, ‖E l j‖) * (C0 * retainedSobNorm N 1 f0) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hgrad j).2.2
          (tsum_nonneg fun l => norm_nonneg _)
      _ = retainedFieldMass E * (C0 * retainedSobNorm N 1 f0) := by
        rw [retainedFieldMass, Finset.sum_mul]
  have hrhsMeas : ∀ alpha ∈ multiIndexLeDeg d N, AEStronglyMeasurable
      (mixedCoeffUncurry (regProfileRhs eps W f0 t a alpha)) (coeffMeasure d d) := by
    intro alpha halpha
    rw [show regProfileRhs eps W f0 t a alpha = -bg alpha - sepsMoment eps g alpha by rfl]
    exact (hbg alpha halpha).1.neg.sub (hquad.1 alpha halpha)
  have hrhsFin : ∀ alpha ∈ multiIndexLeDeg d N, weightedCoeffSq (sobolevWeight 0)
      (mixedCoeffUncurry (regProfileRhs eps W f0 t a alpha)) ≠ ⊤ := by
    intro alpha halpha
    rw [show regProfileRhs eps W f0 t a alpha = -bg alpha - sepsMoment eps g alpha by rfl]
    refine weightedCoeffSq_sub_ne_top (measurable_sobolevWeight (0 : ℝ))
      (hbg alpha halpha).1.neg (hquad.1 alpha halpha) ?_ (hquad.2.1 alpha halpha)
    rw [show mixedCoeffUncurry (-bg alpha) = -(mixedCoeffUncurry (bg alpha)) from rfl,
      weightedCoeffSq_neg]
    exact (hbg alpha halpha).2
  have hmem : ∀ alpha ∈ multiIndexLeDeg d N, MemLp
      (mixedCoeffUncurry (regProfileRhs eps W f0 t a alpha)) 2 (coeffMeasure d d) :=
    fun alpha halpha => memLp_two_of_weightedCoeffSq_zero_ne_top
      (hrhsMeas alpha halpha) (hrhsFin alpha halpha)
  refine ⟨hmem, ?_⟩
  have hreal : retainedSobNorm N 0 (regProfileRhs eps W f0 t a) ≤
      retainedRhsConst d N * (retainedSobNorm N 1 f0 + retainedSobNorm N 1 a) *
        (1 + t) * retainedFieldMass E := by
    have htri : retainedSobNorm N 0 (regProfileRhs eps W f0 t a) ≤
        retainedSobNorm N 0 bg + retainedSobNorm N 0 (sepsMoment eps g) := by
      rw [retainedSobNorm, retainedSobNorm, retainedSobNorm, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun alpha halpha => ?_
      rw [show regProfileRhs eps W f0 t a alpha = -bg alpha - sepsMoment eps g alpha from rfl]
      have hneg : weightedCoeffSq (sobolevWeight (0 : ℝ))
          (-(mixedCoeffUncurry (bg alpha))) ≠ ⊤ := by
        rw [weightedCoeffSq_neg]; exact (hbg alpha halpha).2
      change sobolevNormQ 0 (-(mixedCoeffUncurry (bg alpha)) -
          mixedCoeffUncurry (sepsMoment eps g alpha)) ≤ _
      simpa only [sobolevNormQ_neg] using sobolevNormQ_sub_le (0 : ℝ)
        (hbg alpha halpha).1.neg (hquad.1 alpha halpha) hneg (hquad.2.1 alpha halpha)
    have hS0 : (0 : ℝ) ≤ retainedSepsConst d N := (retainedSepsConst_pos d N).le
    have hMass : (0 : ℝ) ≤ retainedFieldMass E := retainedFieldMass_nonneg E
    have hF0 : (0 : ℝ) ≤ retainedSobNorm N 1 f0 := retainedSobNorm_nonneg N 1 f0
    have hAn : (0 : ℝ) ≤ retainedSobNorm N 1 a := retainedSobNorm_nonneg N 1 a
    have hC0 : (0 : ℝ) ≤ C0 := by
      have hpos : (0 : ℝ) ≤ ((multiIndexLeDeg d N).card : ℝ) * ((N : ℝ) + 1) := by positivity
      exact hpos
    have hQ : retainedSobNorm N 0 (sepsMoment eps g) ≤
        retainedSepsConst d N *
          (retainedFieldMass E * (C0 * (1 + t) * retainedSepsConst d N *
            retainedSobNorm N 1 a)) :=
      hquad.2.2.trans (mul_le_mul_of_nonneg_left hgNorm hS0)
    have hb2 : retainedFieldMass E * (C0 * retainedSobNorm N 1 f0)
        ≤ C0 * (1 + retainedSepsConst d N) ^ 2 * retainedSobNorm N 1 f0 * (1 + t) *
          retainedFieldMass E := by
      have hbase : (0 : ℝ) ≤ C0 * retainedSobNorm N 1 f0 * retainedFieldMass E :=
        mul_nonneg (mul_nonneg hC0 hF0) hMass
      have hfac : (1 : ℝ) ≤ (1 + retainedSepsConst d N) ^ 2 * (1 + t) := by
        have h1 : (1 : ℝ) ≤ (1 + retainedSepsConst d N) ^ 2 := by nlinarith
        nlinarith
      calc retainedFieldMass E * (C0 * retainedSobNorm N 1 f0)
          = C0 * retainedSobNorm N 1 f0 * retainedFieldMass E * 1 := by ring
        _ ≤ C0 * retainedSobNorm N 1 f0 * retainedFieldMass E *
              ((1 + retainedSepsConst d N) ^ 2 * (1 + t)) :=
            mul_le_mul_of_nonneg_left hfac hbase
        _ = C0 * (1 + retainedSepsConst d N) ^ 2 * retainedSobNorm N 1 f0 * (1 + t) *
              retainedFieldMass E := by ring
    have hq2 : retainedSepsConst d N *
        (retainedFieldMass E * (C0 * (1 + t) * retainedSepsConst d N *
          retainedSobNorm N 1 a))
        ≤ C0 * (1 + retainedSepsConst d N) ^ 2 * retainedSobNorm N 1 a * (1 + t) *
          retainedFieldMass E := by
      have hbase : (0 : ℝ) ≤ C0 * retainedSobNorm N 1 a * retainedFieldMass E * (1 + t) :=
        mul_nonneg (mul_nonneg (mul_nonneg hC0 hAn) hMass) (by linarith)
      have hfac : retainedSepsConst d N ^ 2 ≤ (1 + retainedSepsConst d N) ^ 2 := by nlinarith
      calc retainedSepsConst d N *
            (retainedFieldMass E * (C0 * (1 + t) * retainedSepsConst d N *
              retainedSobNorm N 1 a))
          = C0 * retainedSobNorm N 1 a * retainedFieldMass E * (1 + t) *
              retainedSepsConst d N ^ 2 := by ring
        _ ≤ C0 * retainedSobNorm N 1 a * retainedFieldMass E * (1 + t) *
              (1 + retainedSepsConst d N) ^ 2 := mul_le_mul_of_nonneg_left hfac hbase
        _ = C0 * (1 + retainedSepsConst d N) ^ 2 * retainedSobNorm N 1 a * (1 + t) *
              retainedFieldMass E := by ring
    have hring : C0 * (1 + retainedSepsConst d N) ^ 2 * retainedSobNorm N 1 f0 * (1 + t) *
          retainedFieldMass E
        + C0 * (1 + retainedSepsConst d N) ^ 2 * retainedSobNorm N 1 a * (1 + t) *
          retainedFieldMass E
        = retainedRhsConst d N *
            (retainedSobNorm N 1 f0 + retainedSobNorm N 1 a) * (1 + t) *
            retainedFieldMass E := by
      have hC0def : C0 = ((multiIndexLeDeg d N).card : ℝ) * ((N : ℝ) + 1) := rfl
      rw [retainedRhsConst, hC0def]
      ring
    dsimp only [E] at hbgNorm hMass hb2 hq2 hQ hring ⊢
    linarith [htri, hbgNorm, hQ, hb2, hq2, hring]
  have hconv : (∑ alpha ∈ multiIndexLeDeg d N, eLpNorm
        (mixedCoeffUncurry (regProfileRhs eps W f0 t a alpha)) 2 (coeffMeasure d d))
      = ENNReal.ofReal (retainedSobNorm N 0 (regProfileRhs eps W f0 t a)) := by
    rw [retainedSobNorm,
      ENNReal.ofReal_sum_of_nonneg (fun alpha _ => sobolevNormQ_nonneg 0 _)]
    refine Finset.sum_congr rfl fun alpha halpha => ?_
    rw [sobolevNormQ_zero_eq_eLpNorm (hmem alpha halpha).aestronglyMeasurable,
      ENNReal.ofReal_toReal (hmem alpha halpha).eLpNorm_ne_top]
  rw [hconv]
  exact ENNReal.ofReal_le_ofReal hreal


end

end LandauDamping.Limit
