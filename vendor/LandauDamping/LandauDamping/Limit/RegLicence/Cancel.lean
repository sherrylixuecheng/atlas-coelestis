import LandauDamping.Limit.RegLicence.Shear
import LandauDamping.Limit.Existence.Barrier.Energy
import LandauDamping.Limit.Smoothing.GaussianGain
import LandauDamping.Limit.CauchyRepair.Finiteness
import LandauDamping.Limit.CauchyRepair.PairingAlgebra

/-!
# Cancellation licences at arbitrary nonnegative Sobolev order

The spatial field has finite lattice support at positive regularization scale.  The remaining
velocity integrals are licensed by the Gaussian in `Seps`: after Peetre transports the shifted
Sobolev weight, the outer Gaussian absorbs the worst power `2*q+1` and leaves the fixed integrable
decay `mixedBracket ^ (-2*(d+1))`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace GaussianSymbol Geometry MeasureTheory PeriodicBox
open scoped ComplexConjugate ENNReal

noncomputable section

variable {d : ℕ}

private def orderShiftConst (t : ℝ) (l : LatticeVec d) : ℝ :=
  Real.sqrt 2 * mixedBracket (-l) (-t • latticeToEuclidean l)

private theorem orderShiftConst_pos (t : ℝ) (l : LatticeVec d) :
    0 < orderShiftConst t l := by
  rw [orderShiftConst]
  exact mul_pos (Real.sqrt_pos.2 (by norm_num)) (mixedBracket_pos _ _)

private theorem shifted_mixedBracket_rpow_le {q : ℝ} (hq : 0 ≤ q) (t : ℝ)
    (k l : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ q
      ≤ orderShiftConst t l ^ q * mixedBracket k eta ^ q := by
  have hp := mixedBracket_peetre k (-l) eta (-t • latticeToEuclidean l)
  have hp' : mixedBracket (k - l) (eta - t • latticeToEuclidean l)
      ≤ orderShiftConst t l * mixedBracket k eta := by
    simpa [orderShiftConst, sub_eq_add_neg, neg_smul, mul_assoc, mul_comm, mul_left_comm] using hp
  have hpow := Real.rpow_le_rpow (mixedBracket_nonneg _ _) hp' hq
  rw [Real.mul_rpow (orderShiftConst_pos t l).le (mixedBracket_nonneg k eta)] at hpow
  exact hpow

/-- A positive Gaussian absorbs any prescribed nonnegative real power and leaves a prescribed
nonnegative inverse power. -/
private theorem mixedBracket_rpow_mul_sepsSymbol_le_decay {eps r R : ℝ}
    (heps : 0 < eps) (_hr : 0 ≤ r) (_hR : 0 ≤ R)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k eta ^ r * sepsSymbol eps k eta
      ≤ sepsGainConst (Nat.ceil (r + R)) eps * mixedBracket k eta ^ (-R) := by
  let N : ℕ := Nat.ceil (r + R)
  have hB : 0 < mixedBracket k eta := mixedBracket_pos k eta
  have hN : r + R ≤ (N : ℝ) := Nat.le_ceil _
  have hgain := sepsSymbol_le_gain N heps k eta
  have hpow : mixedBracket k eta ^ (r - (N : ℝ)) ≤ mixedBracket k eta ^ (-R) := by
    exact Real.rpow_le_rpow_of_exponent_le (one_le_mixedBracket k eta)
      (by linarith)
  calc
    mixedBracket k eta ^ r * sepsSymbol eps k eta
        ≤ mixedBracket k eta ^ r
            * (sepsGainConst N eps * mixedBracket k eta ^ (-(N : ℝ))) :=
      mul_le_mul_of_nonneg_left hgain (Real.rpow_nonneg hB.le _)
    _ = sepsGainConst N eps * mixedBracket k eta ^ (r - (N : ℝ)) := by
      calc
        mixedBracket k eta ^ r *
              (sepsGainConst N eps * mixedBracket k eta ^ (-(N : ℝ)))
            = sepsGainConst N eps *
                (mixedBracket k eta ^ r * mixedBracket k eta ^ (-(N : ℝ))) := by ring
        _ = sepsGainConst N eps * mixedBracket k eta ^ (r + (-(N : ℝ))) := by
          rw [Real.rpow_add hB]
        _ = _ := by ring_nf
    _ ≤ sepsGainConst N eps * mixedBracket k eta ^ (-R) :=
      mul_le_mul_of_nonneg_left hpow (sepsGainConst_nonneg N eps)

private def orderPairConst (d : ℕ) (eps q t S : ℝ) (l : LatticeVec d) : ℝ :=
  S ^ 2 * (1 + |t|) * (1 + orderShiftConst t l ^ q)
    * sepsGainConst (Nat.ceil (2 * q + 1 + 2 * ((d : ℝ) + 1))) eps

private theorem orderPairConst_nonneg (d : ℕ) (eps q t S : ℝ) (l : LatticeVec d) :
    0 ≤ orderPairConst d eps q t S l := by
  rw [orderPairConst]
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (sq_nonneg S) (by positivity))
      (add_nonneg zero_le_one (Real.rpow_nonneg (orderShiftConst_pos t l).le q)))
    (sepsGainConst_nonneg _ eps)

private theorem norm_order_shearPairingIntegrand_le {eps q S : ℝ}
    (heps : 0 < eps) (hq : 0 ≤ q) (W : LatticeVec d → ℂ)
    {c g : MixedCoeffField d d}
    (hbdd : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)), ‖g k eta‖ ≤ S)
    (t : ℝ) (k l : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖shearPairingIntegrand t (fieldCoeff eps W c t)
        (sobolevMulCoeff q (Seps eps g)) k l eta‖
      ≤ fieldRowMass eps W c t l * orderPairConst d eps q t S l
          * mixedBracket k eta ^ (-(2 * ((d : ℝ) + 1))) := by
  classical
  let B : ℝ := mixedBracket k eta
  let A : ℝ := orderShiftConst t l
  have hS0 : 0 ≤ S := le_trans (norm_nonneg _) (hbdd 0 0)
  have hB : 0 < B := mixedBracket_pos k eta
  have hA : 0 < A := orderShiftConst_pos t l
  have hshiftPow := shifted_mixedBracket_rpow_le hq t k l eta
  have houter : ‖(starRingEnd ℂ) (sobolevMulCoeff q (Seps eps g) k eta)‖
      ≤ B ^ q * sepsSymbol eps k eta * S := by
    rw [Complex.norm_conj, sobolevMulCoeff_apply, Seps_apply, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real]
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (mixedBracket_nonneg k eta) q),
      abs_of_nonneg (sepsSymbol_nonneg eps k eta)]
    simpa only [B, mul_assoc] using
      mul_le_mul_of_nonneg_left (hbdd k eta)
        (mul_nonneg (Real.rpow_nonneg (mixedBracket_nonneg k eta) q)
          (sepsSymbol_nonneg eps k eta))
  have hshift : ‖sobolevMulCoeff q (Seps eps g) (k - l)
      (eta - t • latticeToEuclidean l)‖ ≤ A ^ q * B ^ q * S := by
    rw [sobolevMulCoeff_apply, Seps_apply, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real]
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (mixedBracket_nonneg _ _) _),
      abs_of_nonneg (sepsSymbol_nonneg eps _ _)]
    calc
      mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ q
            * (sepsSymbol eps (k - l) (eta - t • latticeToEuclidean l) *
              ‖g (k - l) (eta - t • latticeToEuclidean l)‖)
          ≤ mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ q * (1 * S) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (sepsSymbol_le_one _ _ _) (hbdd _ _) (norm_nonneg _) zero_le_one)
              (Real.rpow_nonneg (mixedBracket_nonneg _ _) q)
      _ ≤ (A ^ q * B ^ q) * S := by
        simpa only [one_mul, A, B] using mul_le_mul_of_nonneg_right hshiftPow hS0
      _ = A ^ q * B ^ q * S := rfl
  have hsum : ‖∑ j : Fin d, fieldCoeff eps W c t l j * Nonlinear.dtSymbol t k eta j
        * sobolevMulCoeff q (Seps eps g) (k - l)
            (eta - t • latticeToEuclidean l)‖
      ≤ fieldRowMass eps W c t l * ((1 + |t|) * B) * (A ^ q * B ^ q * S) := by
    calc
      ‖∑ j : Fin d, fieldCoeff eps W c t l j * Nonlinear.dtSymbol t k eta j
          * sobolevMulCoeff q (Seps eps g) (k - l)
              (eta - t • latticeToEuclidean l)‖
          ≤ ∑ j : Fin d, ‖fieldCoeff eps W c t l j‖ * ((1 + |t|) * B)
              * (A ^ q * B ^ q * S) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_mul, norm_mul]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left (by simpa [B] using norm_dtSymbol_le t k eta j)
                (norm_nonneg _))
              hshift (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) hB.le))
      _ = fieldRowMass eps W c t l * ((1 + |t|) * B) * (A ^ q * B ^ q * S) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, fieldRowMass]
  have hpow : B ^ q * B ^ q * B = B ^ (2 * q + 1) := by
    calc
      B ^ q * B ^ q * B = B ^ (q + q) * B := by rw [Real.rpow_add hB]
      _ = B ^ (q + q) * B ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = B ^ (q + q + 1) := (Real.rpow_add hB (q + q) 1).symm
      _ = B ^ (2 * q + 1) := by ring_nf
  have hgain := mixedBracket_rpow_mul_sepsSymbol_le_decay heps
    (show 0 ≤ 2 * q + 1 by positivity)
    (show 0 ≤ 2 * ((d : ℝ) + 1) by positivity) k eta
  have hrow0 := fieldRowMass_nonneg eps W c t l
  calc
    ‖shearPairingIntegrand t (fieldCoeff eps W c t)
        (sobolevMulCoeff q (Seps eps g)) k l eta‖
        = ‖(starRingEnd ℂ) (sobolevMulCoeff q (Seps eps g) k eta)‖
            * ‖∑ j : Fin d, fieldCoeff eps W c t l j * Nonlinear.dtSymbol t k eta j
              * sobolevMulCoeff q (Seps eps g) (k - l)
                  (eta - t • latticeToEuclidean l)‖ := by
          rw [shearPairingIntegrand_apply, norm_mul]
    _ ≤ (B ^ q * sepsSymbol eps k eta * S)
          * (fieldRowMass eps W c t l * ((1 + |t|) * B) * (A ^ q * B ^ q * S)) :=
      mul_le_mul houter hsum (norm_nonneg _)
        (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg hB.le q) (sepsSymbol_nonneg eps k eta)) hS0)
    _ ≤ fieldRowMass eps W c t l *
          (S ^ 2 * (1 + |t|) * (1 + A ^ q))
            * (B ^ (2 * q + 1) * sepsSymbol eps k eta) := by
      have hAq0 := Real.rpow_nonneg hA.le q
      have hX0 : 0 ≤ B ^ (2 * q + 1) * sepsSymbol eps k eta :=
        mul_nonneg (Real.rpow_nonneg hB.le _) (sepsSymbol_nonneg eps k eta)
      calc
        (B ^ q * sepsSymbol eps k eta * S) *
              (fieldRowMass eps W c t l * ((1 + |t|) * B) * (A ^ q * B ^ q * S))
            = fieldRowMass eps W c t l *
                (S ^ 2 * (1 + |t|) * A ^ q) *
                  (B ^ (2 * q + 1) * sepsSymbol eps k eta) := by
              rw [← hpow]
              ring
        _ ≤ fieldRowMass eps W c t l *
              (S ^ 2 * (1 + |t|) * (1 + A ^ q)) *
                (B ^ (2 * q + 1) * sepsSymbol eps k eta) := by
              gcongr
              linarith
    _ ≤ fieldRowMass eps W c t l *
          (S ^ 2 * (1 + |t|) * (1 + A ^ q))
            * (sepsGainConst (Nat.ceil (2 * q + 1 + 2 * ((d : ℝ) + 1))) eps
              * B ^ (-(2 * ((d : ℝ) + 1)))) := by
      gcongr
    _ = fieldRowMass eps W c t l * orderPairConst d eps q t S l
          * mixedBracket k eta ^ (-(2 * ((d : ℝ) + 1))):= by
      simp only [orderPairConst, A, B]
      ring

private theorem measurable_order_shearPairingIntegrand {eps q : ℝ}
    (W : LatticeVec d → ℂ) {c g : MixedCoeffField d d}
    (hcont : ∀ k : LatticeVec d, Continuous (g k)) (t : ℝ)
    (k l : LatticeVec d) :
    Measurable (shearPairingIntegrand t (fieldCoeff eps W c t)
      (sobolevMulCoeff q (Seps eps g)) k l) := by
  have hg : ∀ m : LatticeVec d, Measurable (sobolevMulCoeff q (Seps eps g) m) := by
    intro m
    exact ((Complex.continuous_ofReal.comp (continuous_mixedBracket_rpow q m)).mul
      (continuous_Seps_fibre eps (hcont m))).measurable
  have hshift : Measurable fun eta : EuclideanSpace ℝ (Fin d) =>
      sobolevMulCoeff q (Seps eps g) (k - l) (eta - t • latticeToEuclidean l) :=
    (hg (k - l)).comp (measurable_id.sub_const _)
  have hsum : Measurable fun eta : EuclideanSpace ℝ (Fin d) =>
      ∑ j : Fin d, fieldCoeff eps W c t l j * Nonlinear.dtSymbol t k eta j
        * sobolevMulCoeff q (Seps eps g) (k - l)
            (eta - t • latticeToEuclidean l) :=
    Finset.measurable_sum _ fun j _ =>
      (measurable_const.mul (measurable_dtSymbol_fibre t k j)).mul hshift
  exact (Complex.continuous_conj.measurable.comp (hg k)).mul hsum

private theorem integrable_order_shearPairingIntegrand {eps q S : ℝ}
    (heps : 0 < eps) (hq : 0 ≤ q) (W : LatticeVec d → ℂ)
    {c g : MixedCoeffField d d} (hcont : ∀ k : LatticeVec d, Continuous (g k))
    (hbdd : ∀ k eta, ‖g k eta‖ ≤ S) (t : ℝ) (k l : LatticeVec d) :
    Integrable (shearPairingIntegrand t (fieldCoeff eps W c t)
      (sobolevMulCoeff q (Seps eps g)) k l) volume := by
  have hd1 : (d : ℝ) < (d : ℝ) + 1 := by linarith
  exact Integrable.mono'
    ((integrable_mixedBracket_rpow_neg (q0 := (d : ℝ) + 1) hd1 k).const_mul
      (fieldRowMass eps W c t l * orderPairConst d eps q t S l))
    (measurable_order_shearPairingIntegrand W hcont t k l).aestronglyMeasurable
    (Filter.Eventually.of_forall fun eta =>
      norm_order_shearPairingIntegrand_le heps hq W hbdd t k l eta)

private theorem norm_order_shearPairing_le {eps q S : ℝ}
    (heps : 0 < eps) (hq : 0 ≤ q) (W : LatticeVec d → ℂ)
    {c g : MixedCoeffField d d} (hbdd : ∀ k eta, ‖g k eta‖ ≤ S)
    (t : ℝ) (k l : LatticeVec d) :
    ‖shearPairing t (fieldCoeff eps W c t) (sobolevMulCoeff q (Seps eps g)) k l‖
      ≤ (∫ eta : EuclideanSpace ℝ (Fin d),
          mixedBracket k eta ^ (-(2 * ((d : ℝ) + 1))))
        * (fieldRowMass eps W c t l * orderPairConst d eps q t S l) := by
  have hd1 : (d : ℝ) < (d : ℝ) + 1 := by linarith
  rw [shearPairing_apply]
  calc
    ‖∫ eta, shearPairingIntegrand t (fieldCoeff eps W c t)
        (sobolevMulCoeff q (Seps eps g)) k l eta‖
        ≤ ∫ eta, fieldRowMass eps W c t l * orderPairConst d eps q t S l
            * mixedBracket k eta ^ (-(2 * ((d : ℝ) + 1))) :=
      norm_integral_le_of_norm_le
        ((integrable_mixedBracket_rpow_neg (q0 := (d : ℝ) + 1) hd1 k).const_mul
          (fieldRowMass eps W c t l * orderPairConst d eps q t S l))
        (Filter.Eventually.of_forall fun eta =>
          norm_order_shearPairingIntegrand_le heps hq W hbdd t k l eta)
    _ = _ := by rw [integral_const_mul]; ring

private def orderCommTerm (q t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (g : MixedCoeffField d d) (k l : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (starRingEnd ℂ) (((mixedBracket k eta ^ q : ℝ) : ℂ) * g k eta) *
    ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k eta j
      * ((mixedBracket k eta ^ q -
          mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
      * g (k - l) (eta - t • latticeToEuclidean l)

private theorem norm_orderCommTerm_le {eps q S : ℝ}
    (heps : 0 < eps) (hq : 0 ≤ q) (W : LatticeVec d → ℂ)
    {c g : MixedCoeffField d d} (hbdd : ∀ k eta, ‖g k eta‖ ≤ S)
    (t : ℝ) (k l : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖orderCommTerm q t (fieldCoeff eps W c t) (Seps eps g) k l eta‖
      ≤ fieldRowMass eps W c t l * orderPairConst d eps q t S l
          * mixedBracket k eta ^ (-(2 * ((d : ℝ) + 1))) := by
  classical
  let B := mixedBracket k eta
  let A := orderShiftConst t l
  have hS0 : 0 ≤ S := le_trans (norm_nonneg _) (hbdd 0 0)
  have hB : 0 < B := mixedBracket_pos k eta
  have hA : 0 < A := orderShiftConst_pos t l
  have hshiftPow := shifted_mixedBracket_rpow_le hq t k l eta
  have houter : ‖(starRingEnd ℂ) (((mixedBracket k eta ^ q : ℝ) : ℂ)
      * Seps eps g k eta)‖ ≤ B ^ q * sepsSymbol eps k eta * S := by
    rw [Complex.norm_conj, norm_mul, Seps_apply, norm_mul, Complex.norm_real,
      Complex.norm_real]
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (mixedBracket_nonneg k eta) q),
      abs_of_nonneg (sepsSymbol_nonneg eps k eta)]
    simpa only [B, mul_assoc] using mul_le_mul_of_nonneg_left (hbdd k eta)
      (mul_nonneg (Real.rpow_nonneg (mixedBracket_nonneg k eta) q)
        (sepsSymbol_nonneg eps k eta))
  have hshift : ‖Seps eps g (k - l) (eta - t • latticeToEuclidean l)‖ ≤ S := by
    rw [Seps_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sepsSymbol_nonneg eps _ _)]
    exact (mul_le_mul (sepsSymbol_le_one _ _ _) (hbdd _ _) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul S)
  have hdiff : |mixedBracket k eta ^ q -
      mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ q|
      ≤ (1 + A ^ q) * B ^ q := by
    calc
      |mixedBracket k eta ^ q - mixedBracket (k - l)
          (eta - t • latticeToEuclidean l) ^ q|
          ≤ mixedBracket k eta ^ q + mixedBracket (k - l)
              (eta - t • latticeToEuclidean l) ^ q := by
            rw [sub_eq_add_neg]
            exact (abs_add_le _ _).trans_eq (by
              rw [abs_of_nonneg (Real.rpow_nonneg (mixedBracket_nonneg k eta) q),
                abs_neg, abs_of_nonneg (Real.rpow_nonneg (mixedBracket_nonneg _ _) q)])
      _ ≤ B ^ q + A ^ q * B ^ q := by
        simpa only [A, B, add_comm] using
          add_le_add_left hshiftPow (mixedBracket k eta ^ q)
      _ = (1 + A ^ q) * B ^ q := by ring
  have hsum : ‖∑ j : Fin d, fieldCoeff eps W c t l j * Nonlinear.dtSymbol t k eta j
        * ((mixedBracket k eta ^ q - mixedBracket (k - l)
            (eta - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
        * Seps eps g (k - l) (eta - t • latticeToEuclidean l)‖
      ≤ fieldRowMass eps W c t l * ((1 + |t|) * B)
          * ((1 + A ^ q) * B ^ q) * S := by
    calc
      ‖∑ j : Fin d, fieldCoeff eps W c t l j * Nonlinear.dtSymbol t k eta j
          * ((mixedBracket k eta ^ q - mixedBracket (k - l)
              (eta - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
          * Seps eps g (k - l) (eta - t • latticeToEuclidean l)‖
          ≤ ∑ j : Fin d, ‖fieldCoeff eps W c t l j‖ * ((1 + |t|) * B)
              * ((1 + A ^ q) * B ^ q) * S := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul
              (mul_le_mul
                (mul_le_mul_of_nonneg_left (by simpa [B] using norm_dtSymbol_le t k eta j)
                  (norm_nonneg _)) hdiff (abs_nonneg _)
                  (mul_nonneg (norm_nonneg _) (by positivity)))
              hshift (norm_nonneg _) (by positivity)
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, fieldRowMass]
  have hpow : B ^ q * B ^ q * B = B ^ (2 * q + 1) := by
    calc
      B ^ q * B ^ q * B = B ^ (q + q) * B := by rw [Real.rpow_add hB]
      _ = B ^ (q + q) * B ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = B ^ (q + q + 1) := (Real.rpow_add hB (q + q) 1).symm
      _ = B ^ (2 * q + 1) := by ring_nf
  have hgain := mixedBracket_rpow_mul_sepsSymbol_le_decay heps
    (show 0 ≤ 2 * q + 1 by positivity)
    (show 0 ≤ 2 * ((d : ℝ) + 1) by positivity) k eta
  calc
    ‖orderCommTerm q t (fieldCoeff eps W c t) (Seps eps g) k l eta‖
        = ‖(starRingEnd ℂ) (((mixedBracket k eta ^ q : ℝ) : ℂ) * Seps eps g k eta)‖
            * ‖∑ j : Fin d, fieldCoeff eps W c t l j * Nonlinear.dtSymbol t k eta j
              * ((mixedBracket k eta ^ q - mixedBracket (k - l)
                  (eta - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
              * Seps eps g (k - l) (eta - t • latticeToEuclidean l)‖ := by
          rw [orderCommTerm, norm_mul]
    _ ≤ (B ^ q * sepsSymbol eps k eta * S) *
          (fieldRowMass eps W c t l * ((1 + |t|) * B)
            * ((1 + A ^ q) * B ^ q) * S) := by
      exact mul_le_mul houter hsum (norm_nonneg _)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hB.le q)
          (sepsSymbol_nonneg eps k eta)) hS0)
    _ = fieldRowMass eps W c t l * (S ^ 2 * (1 + |t|) * (1 + A ^ q))
          * (B ^ (2 * q + 1) * sepsSymbol eps k eta) := by rw [← hpow]; ring
    _ ≤ fieldRowMass eps W c t l * (S ^ 2 * (1 + |t|) * (1 + A ^ q))
          * (sepsGainConst (Nat.ceil (2 * q + 1 + 2 * ((d : ℝ) + 1))) eps
            * B ^ (-(2 * ((d : ℝ) + 1)))) := by
      exact mul_le_mul_of_nonneg_left hgain
        (mul_nonneg (fieldRowMass_nonneg eps W c t l)
          (mul_nonneg
            (mul_nonneg (sq_nonneg S) (by positivity))
            (add_nonneg zero_le_one (Real.rpow_nonneg hA.le q))))
    _ = _ := by simp only [orderPairConst, A, B]; ring

private theorem measurable_orderCommTerm {eps q : ℝ} (W : LatticeVec d → ℂ)
    {c g : MixedCoeffField d d} (hcont : ∀ k, Continuous (g k))
    (t : ℝ) (k l : LatticeVec d) :
    Measurable (orderCommTerm q t (fieldCoeff eps W c t) (Seps eps g) k l) := by
  have hSeps : ∀ m : LatticeVec d, Measurable (Seps eps g m) := fun m =>
    (continuous_Seps_fibre eps (hcont m)).measurable
  have hshift : Measurable fun eta : EuclideanSpace ℝ (Fin d) =>
      Seps eps g (k - l) (eta - t • latticeToEuclidean l) :=
    (hSeps (k - l)).comp (measurable_id.sub_const _)
  have hp : Measurable fun eta : EuclideanSpace ℝ (Fin d) =>
      ((mixedBracket k eta ^ q - mixedBracket (k - l)
        (eta - t • latticeToEuclidean l) ^ q : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp
      ((continuous_mixedBracket_rpow q k).measurable.sub
        ((continuous_mixedBracket_rpow q (k - l)).measurable.comp
          (measurable_id.sub_const _)))
  have hsum : Measurable fun eta : EuclideanSpace ℝ (Fin d) =>
      ∑ j : Fin d, fieldCoeff eps W c t l j * Nonlinear.dtSymbol t k eta j
        * ((mixedBracket k eta ^ q - mixedBracket (k - l)
          (eta - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
        * Seps eps g (k - l) (eta - t • latticeToEuclidean l) :=
    Finset.measurable_sum _ fun j _ =>
      ((measurable_const.mul (measurable_dtSymbol_fibre t k j)).mul hp).mul hshift
  exact (Complex.continuous_conj.measurable.comp
    ((Complex.measurable_ofReal.comp (continuous_mixedBracket_rpow q k).measurable).mul
      (hSeps k))).mul hsum

private theorem integrable_orderCommTerm {eps q S : ℝ}
    (heps : 0 < eps) (hq : 0 ≤ q) (W : LatticeVec d → ℂ)
    {c g : MixedCoeffField d d} (hcont : ∀ k, Continuous (g k))
    (hbdd : ∀ k eta, ‖g k eta‖ ≤ S) (t : ℝ) (k l : LatticeVec d) :
    Integrable (orderCommTerm q t (fieldCoeff eps W c t) (Seps eps g) k l) volume := by
  have hd1 : (d : ℝ) < (d : ℝ) + 1 := by linarith
  exact Integrable.mono'
    ((integrable_mixedBracket_rpow_neg (q0 := (d : ℝ) + 1) hd1 k).const_mul
      (fieldRowMass eps W c t l * orderPairConst d eps q t S l))
    (measurable_orderCommTerm W hcont t k l).aestronglyMeasurable
    (Filter.Eventually.of_forall fun eta => norm_orderCommTerm_le heps hq W hbdd t k l eta)

private theorem norm_integral_orderCommTerm_le {eps q S : ℝ}
    (heps : 0 < eps) (hq : 0 ≤ q) (W : LatticeVec d → ℂ)
    {c g : MixedCoeffField d d} (hbdd : ∀ k eta, ‖g k eta‖ ≤ S)
    (t : ℝ) (k l : LatticeVec d) :
    ‖∫ eta, orderCommTerm q t (fieldCoeff eps W c t) (Seps eps g) k l eta‖
      ≤ (∫ eta : EuclideanSpace ℝ (Fin d),
          mixedBracket k eta ^ (-(2 * ((d : ℝ) + 1))))
        * (fieldRowMass eps W c t l * orderPairConst d eps q t S l) := by
  have hd1 : (d : ℝ) < (d : ℝ) + 1 := by linarith
  calc
    ‖∫ eta, orderCommTerm q t (fieldCoeff eps W c t) (Seps eps g) k l eta‖
        ≤ ∫ eta, fieldRowMass eps W c t l * orderPairConst d eps q t S l
            * mixedBracket k eta ^ (-(2 * ((d : ℝ) + 1))) :=
      norm_integral_le_of_norm_le
        ((integrable_mixedBracket_rpow_neg (q0 := (d : ℝ) + 1) hd1 k).const_mul
          (fieldRowMass eps W c t l * orderPairConst d eps q t S l))
        (Filter.Eventually.of_forall fun eta => norm_orderCommTerm_le heps hq W hbdd t k l eta)
    _ = _ := by rw [integral_const_mul]; ring

/-- A mixed-datum version of the regularized cancellation licence.  Finite lattice support is
supplied by `c`, while continuity and the pointwise bound are required only of `g`. -/
theorem cancelLicense_reg_order_of_bound {eps q S : ℝ} (heps : 0 < eps) (hq : 0 ≤ q)
    (W : LatticeVec d → ℂ) {c g : MixedCoeffField d d}
    (hcont : ∀ k : LatticeVec d, Continuous (g k))
    (hbdd : ∀ k eta, ‖g k eta‖ ≤ S) (t : ℝ) :
    CancelLicense q t (fieldCoeff eps W c t) (Seps eps g) := by
  classical
  have hd1 : (d : ℝ) < (d : ℝ) + 1 := by linarith
  let R := regModes (d := d) heps
  have hcommzero : ∀ k eta l, l ∉ R →
      (∑ j : Fin d, fieldCoeff eps W c t l j * Nonlinear.dtSymbol t k eta j
        * ((mixedBracket k eta ^ q - mixedBracket (k - l)
          (eta - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
        * Seps eps g (k - l) (eta - t • latticeToEuclidean l)) = 0 := by
    intro k eta l hl
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [fieldCoeff_eq_zero_of_not_mem_regModes heps W c t hl j, zero_mul, zero_mul, zero_mul]
  have hcommfin : ∀ k eta,
      commCoeff q t (fieldCoeff eps W c t) (Seps eps g) k eta =
        ∑ l ∈ R, ∑ j : Fin d, fieldCoeff eps W c t l j * Nonlinear.dtSymbol t k eta j
          * ((mixedBracket k eta ^ q - mixedBracket (k - l)
            (eta - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
          * Seps eps g (k - l) (eta - t • latticeToEuclidean l) := by
    intro k eta
    rw [commCoeff_apply, tsum_eq_sum (hcommzero k eta)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k eta
    refine summable_of_ne_finset_zero (s := R) fun l hl => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [fieldCoeff_eq_zero_of_not_mem_regModes heps W c t hl j, zero_mul, zero_mul, zero_mul]
  · intro k eta
    refine summable_of_ne_finset_zero (s := R) fun l hl => hcommzero k eta l hl
  · intro k l
    exact (measurable_order_shearPairingIntegrand W hcont t k l).aestronglyMeasurable
  · intro k
    have hzero : ∀ l ∉ R, (∫⁻ eta : EuclideanSpace ℝ (Fin d),
        ‖shearPairingIntegrand t (fieldCoeff eps W c t)
          (sobolevMulCoeff q (Seps eps g)) k l eta‖ₑ) = 0 := by
      intro l hl
      have hz : (fun eta : EuclideanSpace ℝ (Fin d) =>
          ‖shearPairingIntegrand t (fieldCoeff eps W c t)
            (sobolevMulCoeff q (Seps eps g)) k l eta‖ₑ) = fun _ => 0 := by
        funext eta
        rw [shearPairingIntegrand_eq_zero_of_not_mem_regModes heps W c t _ hl k eta,
          enorm_zero]
      rw [hz, lintegral_zero]
    rw [tsum_eq_sum hzero]
    exact ENNReal.sum_ne_top.mpr fun l _ =>
      (integrable_order_shearPairingIntegrand heps hq W hcont hbdd t k l).hasFiniteIntegral.ne
  · have hlprof : Summable fun l : LatticeVec d =>
        fieldRowMass eps W c t l * orderPairConst d eps q t S l := by
      refine summable_of_ne_finset_zero (s := R) fun l hl => ?_
      rw [fieldRowMass_eq_zero_of_not_mem_regModes heps W c t hl, zero_mul]
    have hmaj : Summable fun p : LatticeVec d × LatticeVec d =>
        (∫ eta : EuclideanSpace ℝ (Fin d),
          mixedBracket p.1 eta ^ (-(2 * ((d : ℝ) + 1)))) *
          (fieldRowMass eps W c t p.2 * orderPairConst d eps q t S p.2) :=
      Summable.mul_of_nonneg (summable_integral_mixedBracket_rpow_neg hd1) hlprof
        (fun k => integral_mixedBracket_rpow_neg_nonneg ((d : ℝ) + 1) k)
        (fun l => mul_nonneg (fieldRowMass_nonneg eps W c t l)
          (orderPairConst_nonneg d eps q t S l))
    exact Summable.of_nonneg_of_le (fun p => norm_nonneg _)
      (fun p => norm_order_shearPairing_le heps hq W hbdd t p.1 p.2) hmaj
  · intro k
    have hfin : (fun eta : EuclideanSpace ℝ (Fin d) => ∑' l : LatticeVec d,
          shearPairingIntegrand t (fieldCoeff eps W c t)
            (sobolevMulCoeff q (Seps eps g)) k l eta) =
        fun eta => ∑ l ∈ R, shearPairingIntegrand t (fieldCoeff eps W c t)
          (sobolevMulCoeff q (Seps eps g)) k l eta := by
      funext eta
      exact tsum_eq_sum fun l hl =>
        shearPairingIntegrand_eq_zero_of_not_mem_regModes heps W c t _ hl k eta
    rw [hfin]
    exact integrable_finsetSum _ fun l _ =>
      integrable_order_shearPairingIntegrand heps hq W hcont hbdd t k l
  · intro k
    have hfun : (fun eta : EuclideanSpace ℝ (Fin d) =>
        (starRingEnd ℂ) (((mixedBracket k eta ^ q : ℝ) : ℂ) * Seps eps g k eta) *
          commCoeff q t (fieldCoeff eps W c t) (Seps eps g) k eta) =
        fun eta => ∑ l ∈ R,
          orderCommTerm q t (fieldCoeff eps W c t) (Seps eps g) k l eta := by
      funext eta
      rw [hcommfin k eta, Finset.mul_sum]
      rfl
    rw [hfun]
    refine integrable_finsetSum R ?_
    intro l _
    exact integrable_orderCommTerm heps hq W hcont hbdd t k l
  · have hfun : (fun k : LatticeVec d => ∫ eta,
        (starRingEnd ℂ) (((mixedBracket k eta ^ q : ℝ) : ℂ) * Seps eps g k eta) *
          commCoeff q t (fieldCoeff eps W c t) (Seps eps g) k eta) =
        fun k => ∑ l ∈ R, ∫ eta,
          orderCommTerm q t (fieldCoeff eps W c t) (Seps eps g) k l eta := by
      funext k
      rw [← integral_finsetSum R fun l _ =>
        integrable_orderCommTerm heps hq W hcont hbdd t k l]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun eta => by
        change (starRingEnd ℂ) (((mixedBracket k eta ^ q : ℝ) : ℂ) * Seps eps g k eta) *
          commCoeff q t (fieldCoeff eps W c t) (Seps eps g) k eta = _
        rw [hcommfin k eta, Finset.mul_sum]
        rfl
    rw [hfun]
    induction R using Finset.induction_on with
    | empty => simp
    | @insert l R hl ih =>
        simp only [Finset.sum_insert hl]
        apply Summable.add
        · apply Summable.of_norm
          exact Summable.of_nonneg_of_le (fun k => norm_nonneg _)
            (fun k => norm_integral_orderCommTerm_le heps hq W hbdd t k l)
            ((summable_integral_mixedBracket_rpow_neg hd1).mul_right
              (fieldRowMass eps W c t l * orderPairConst d eps q t S l))
        · exact ih
  · have hmode : ∀ k : LatticeVec d, Measurable fun eta =>
        commCoeff q t (fieldCoeff eps W c t) (Seps eps g) k eta := by
      intro k
      rw [show (fun eta => commCoeff q t (fieldCoeff eps W c t) (Seps eps g) k eta) =
          fun eta => ∑ l ∈ R, ∑ j : Fin d,
            fieldCoeff eps W c t l j * Nonlinear.dtSymbol t k eta j
              * ((mixedBracket k eta ^ q - mixedBracket (k - l)
                (eta - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
              * Seps eps g (k - l) (eta - t • latticeToEuclidean l) by
        funext eta; exact hcommfin k eta]
      refine Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun j _ => ?_
      have hp : Measurable fun eta : EuclideanSpace ℝ (Fin d) =>
          ((mixedBracket k eta ^ q - mixedBracket (k - l)
            (eta - t • latticeToEuclidean l) ^ q : ℝ) : ℂ) :=
        Complex.measurable_ofReal.comp
          ((continuous_mixedBracket_rpow q k).measurable.sub
            ((continuous_mixedBracket_rpow q (k - l)).measurable.comp
              (measurable_id.sub_const _)))
      have hs : Measurable fun eta : EuclideanSpace ℝ (Fin d) =>
          Seps eps g (k - l) (eta - t • latticeToEuclidean l) :=
        (continuous_Seps_fibre eps (hcont (k - l))).measurable.comp
          (measurable_id.sub_const _)
      exact (((measurable_const.mul (measurable_dtSymbol_fibre t k j)).mul hp).mul hs)
    exact (measurable_from_prod_countable_right hmode).aestronglyMeasurable

/-- The exact arbitrary-order regularized cancellation licence from blueprint item 16. -/
theorem cancelLicense_reg_order {eps q S : ℝ} (heps : 0 < eps) (hq : 0 ≤ q)
    (W : LatticeVec d → ℂ) {c : MixedCoeffField d d}
    (hcont : ∀ k : LatticeVec d, Continuous (c k))
    (hbdd : ∀ k eta, ‖c k eta‖ ≤ S) (t : ℝ) :
    CancelLicense q t (fieldCoeff eps W c t) (Seps eps c) :=
  cancelLicense_reg_order_of_bound heps hq W hcont hbdd t

private def reverseShiftConst (t : ℝ) (l : LatticeVec d) : ℝ :=
  Real.sqrt 2 * mixedBracket l (t • latticeToEuclidean l)

private theorem mixedBracket_le_reverseShiftConst_mul (t : ℝ) (k l : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k eta ≤ reverseShiftConst t l *
      mixedBracket (k - l) (eta - t • latticeToEuclidean l) := by
  have h := mixedBracket_peetre (k - l) l (eta - t • latticeToEuclidean l)
    (t • latticeToEuclidean l)
  calc
    mixedBracket k eta ≤ Real.sqrt 2 *
        mixedBracket (k - l) (eta - t • latticeToEuclidean l) *
          mixedBracket l (t • latticeToEuclidean l) := by simpa only [sub_add_cancel] using h
    _ = reverseShiftConst t l *
        mixedBracket (k - l) (eta - t • latticeToEuclidean l) := by
      rw [reverseShiftConst]
      ring

set_option maxHeartbeats 3000000 in
-- The L² bridge assembles several global product-measure and finite-support estimates.
/-- The mixed-data L² bridge used by regularized profile pairs. -/
theorem cancelLicense_reg_order_of_l2 (P : LDParameters d)
    (_hq : d < 2 * Nat.floor P.m) {q0 eps : ℝ} (hq0 : q0Admissible P q0)
    (heps : 0 < eps) (W : LatticeVec d → ℂ) {c g : MixedCoeffField d d}
    (hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (g k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (_hL2 : ∀ k : LatticeVec d, Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      (sobolevWeight (q0 + 1) k eta * ‖g k eta‖) ^ 2))
    (hfin : weightedCoeffSq (sobolevWeight (q0 + 1)) (mixedCoeffUncurry g) ≠ ⊤)
    (t : ℝ) : CancelLicense q0 t (fieldCoeff eps W c t) (Seps eps g) := by
  classical
  let E := fieldCoeff eps W c t
  let R := regModes (d := d) heps
  let A := sobolevMulCoeff q0 (Seps eps g)
  let H := sobolevMulCoeff (q0 + 1) g
  let J : LatticeVec d → MixedCoeffField d d := fun l k eta =>
    ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k eta j *
      sobolevMulCoeff q0 (Seps eps g) (k - l) (eta - t • latticeToEuclidean l)
  have hq : 0 ≤ q0 := hq0.pos.le
  have hgm : AEStronglyMeasurable (mixedCoeffUncurry g) (coeffMeasure d d) :=
    aestronglyMeasurable_coeffMeasure_of_forall_slice hmeas
  have hSm : ∀ k : LatticeVec d, AEStronglyMeasurable (Seps eps g k) volume :=
    aestronglyMeasurable_Seps eps g hmeas
  have hSmp : AEStronglyMeasurable (mixedCoeffUncurry (Seps eps g)) (coeffMeasure d d) :=
    aestronglyMeasurable_coeffMeasure_of_forall_slice hSm
  have hfinq : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry g) ≠ ⊤ :=
    weightedCoeffSq_ne_top_of_exponent_le (by linarith) (mixedCoeffUncurry g) hfin
  have hfinS : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (Seps eps g)) ≠ ⊤ :=
    weightedCoeffSq_Seps_gain_ne_top 0 heps g (by simpa using hfinq)
  have hA : MemLp (mixedCoeffUncurry A) 2 (coeffMeasure d d) := by
    exact memLp_two_sobolevMulCoeff q0 hSmp hfinS
  have hH : MemLp (mixedCoeffUncurry H) 2 (coeffMeasure d d) := by
    exact memLp_two_sobolevMulCoeff (q0 + 1) hgm hfin
  have hJm : ∀ l, AEStronglyMeasurable (mixedCoeffUncurry (J l)) (coeffMeasure d d) := by
    intro l
    apply aestronglyMeasurable_coeffMeasure_of_forall_slice
    intro k
    have hs : AEStronglyMeasurable (fun eta : EuclideanSpace ℝ (Fin d) =>
        sobolevMulCoeff q0 (Seps eps g) (k - l) (eta - t • latticeToEuclidean l)) volume := by
      have hm := (aestronglyMeasurable_sobolevMulCoeff q0 (Seps eps g) hSmp)
      exact (aestronglyMeasurable_slice_of_coeffMeasure hm (k - l)).comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume (t • latticeToEuclidean l)).quasiMeasurePreserving
    change AEStronglyMeasurable (fun eta : EuclideanSpace ℝ (Fin d) =>
      ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k eta j *
        sobolevMulCoeff q0 (Seps eps g) (k - l)
          (eta - t • latticeToEuclidean l)) volume
    have hsum : AEStronglyMeasurable (fun eta : EuclideanSpace ℝ (Fin d) =>
        ∑ j ∈ (Finset.univ : Finset (Fin d)),
          E l j * Nonlinear.dtSymbol t k eta j *
            sobolevMulCoeff q0 (Seps eps g) (k - l)
              (eta - t • latticeToEuclidean l)) volume := by
      let s : Finset (Fin d) := Finset.univ
      change AEStronglyMeasurable (fun eta => ∑ j ∈ s,
        E l j * Nonlinear.dtSymbol t k eta j *
          sobolevMulCoeff q0 (Seps eps g) (k - l)
            (eta - t • latticeToEuclidean l)) volume
      induction s using Finset.induction_on with
      | empty =>
          exact (aestronglyMeasurable_const : AEStronglyMeasurable
            (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ)) volume)
      | @insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          exact ((measurable_const.aestronglyMeasurable.mul
            (measurable_dtSymbol_fibre t k j).aestronglyMeasurable).mul hs).add ih
    simpa using hsum
  have hJ : ∀ l, MemLp (mixedCoeffUncurry (J l)) 2 (coeffMeasure d d) := by
    intro l
    let sh : CoeffIndex d d → CoeffIndex d d := fun p =>
      (p.1 - l, p.2 - t • latticeToEuclidean l)
    have hmp : MeasurePreserving sh (coeffMeasure d d) (coeffMeasure d d) := by
      simpa only [coeffMeasure_eq_prod, sh, Prod.map_def] using
        (measurePreserving_sub_right Measure.count l).prod
          (measurePreserving_sub_right volume (t • latticeToEuclidean l))
    have hHs : MemLp (fun p => mixedCoeffUncurry H (sh p)) 2 (coeffMeasure d d) :=
      hH.comp_measurePreserving hmp
    refine MemLp.of_le_mul
      (c := fieldRowMass eps W c t l * ((1 + |t|) * reverseShiftConst t l))
      hHs (hJm l) (Filter.Eventually.of_forall fun p => ?_)
    have hB := mixedBracket_le_reverseShiftConst_mul t p.1 l p.2
    have hC : 0 ≤ reverseShiftConst t l := by
      exact mul_nonneg (Real.sqrt_nonneg _) (mixedBracket_nonneg _ _)
    have hdt : ∀ j : Fin d, ‖Nonlinear.dtSymbol t p.1 p.2 j‖ ≤
        (1 + |t|) * reverseShiftConst t l *
          mixedBracket (p.1 - l) (p.2 - t • latticeToEuclidean l) := by
      intro j
      exact (norm_dtSymbol_le t p.1 p.2 j).trans (by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (1 + |t|)))
    have hterm : ∀ j : Fin d,
        ‖E l j * Nonlinear.dtSymbol t p.1 p.2 j *
          sobolevMulCoeff q0 (Seps eps g) (p.1 - l)
            (p.2 - t • latticeToEuclidean l)‖ ≤
        ‖E l j‖ * ((1 + |t|) * reverseShiftConst t l) *
          ‖H (p.1 - l) (p.2 - t • latticeToEuclidean l)‖ := by
      intro j
      rw [norm_mul, norm_mul, sobolevMulCoeff_apply, Seps_apply, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real]
      simp only [Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (mixedBracket_nonneg _ _) q0),
        abs_of_nonneg (sepsSymbol_nonneg eps _ _), H, sobolevMulCoeff_apply,
        norm_mul, Complex.norm_real]
      simp only [abs_of_nonneg (Real.rpow_nonneg (mixedBracket_nonneg _ _) (q0 + 1))]
      calc
        ‖E l j‖ * ‖Nonlinear.dtSymbol t p.1 p.2 j‖ *
            (mixedBracket (p.1 - l) (p.2 - t • latticeToEuclidean l) ^ q0 *
              (sepsSymbol eps _ _ * ‖g _ _‖))
          ≤ ‖E l j‖ * ((1 + |t|) * reverseShiftConst t l *
              mixedBracket (p.1 - l) (p.2 - t • latticeToEuclidean l)) *
              (mixedBracket (p.1 - l) (p.2 - t • latticeToEuclidean l) ^ q0 *
                (sepsSymbol eps _ _ * ‖g _ _‖)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hdt j) (norm_nonneg _))
              (mul_nonneg (Real.rpow_nonneg (mixedBracket_nonneg _ _) q0)
                (mul_nonneg (sepsSymbol_nonneg eps _ _) (norm_nonneg _)))
        _ ≤ ‖E l j‖ * ((1 + |t|) * reverseShiftConst t l *
              mixedBracket (p.1 - l) (p.2 - t • latticeToEuclidean l)) *
              (mixedBracket (p.1 - l) (p.2 - t • latticeToEuclidean l) ^ q0 *
                (1 * ‖g _ _‖)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (sepsSymbol_le_one eps _ _) (norm_nonneg _))
                (Real.rpow_nonneg (mixedBracket_nonneg _ _) q0))
              (mul_nonneg (norm_nonneg _)
                (mul_nonneg (mul_nonneg (by positivity) hC) (mixedBracket_nonneg _ _)))
        _ = ‖E l j‖ * ((1 + |t|) * reverseShiftConst t l) *
            (mixedBracket (p.1 - l) (p.2 - t • latticeToEuclidean l) ^ (q0 + 1) *
              ‖g _ _‖) := by
          have hrpow : mixedBracket (p.1 - l) (p.2 - t • latticeToEuclidean l) *
                mixedBracket (p.1 - l) (p.2 - t • latticeToEuclidean l) ^ q0 =
              mixedBracket (p.1 - l) (p.2 - t • latticeToEuclidean l) ^ (q0 + 1) := by
            calc
              mixedBracket (p.1 - l) (p.2 - t • latticeToEuclidean l) *
                    mixedBracket (p.1 - l) (p.2 - t • latticeToEuclidean l) ^ q0 =
                  mixedBracket (p.1 - l) (p.2 - t • latticeToEuclidean l) ^ (1 : ℝ) *
                    mixedBracket (p.1 - l) (p.2 - t • latticeToEuclidean l) ^ q0 := by
                    rw [Real.rpow_one]
              _ = mixedBracket (p.1 - l) (p.2 - t • latticeToEuclidean l) ^ (1 + q0) :=
                (Real.rpow_add (mixedBracket_pos _ _) 1 q0).symm
              _ = mixedBracket (p.1 - l) (p.2 - t • latticeToEuclidean l) ^ (q0 + 1) := by
                congr 1
                ring
          rw [← hrpow]
          ring
    calc
      ‖mixedCoeffUncurry (J l) p‖ ≤ ∑ j : Fin d,
          ‖E l j‖ * ((1 + |t|) * reverseShiftConst t l) * ‖H (sh p).1 (sh p).2‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm j)
      _ = (fieldRowMass eps W c t l * ((1 + |t|) * reverseShiftConst t l)) *
          ‖mixedCoeffUncurry H (sh p)‖ := by
        simp only [E, fieldRowMass, mixedCoeffUncurry_apply, sh]
        rw [← Finset.sum_mul, ← Finset.sum_mul]
  let F : LatticeVec d → CoeffIndex d d → ℂ := fun l p =>
    (starRingEnd ℂ) (A p.1 p.2) * J l p.1 p.2
  have hF_apply : ∀ l k eta, shearPairingIntegrand t E A k l eta = F l (k, eta) := by
    intro l k eta
    rfl
  have hF_fun : ∀ l k, (fun eta => shearPairingIntegrand t E A k l eta) =
      fun eta => F l (k, eta) := by
    intro l k
    funext eta
    exact hF_apply l k eta
  have hFI : ∀ l, Integrable (F l) (coeffMeasure d d) := fun l =>
    MemLp.integrable_mul hA.star (hJ l)
  have hFfib : ∀ l k, Integrable (fun eta => F l (k, eta)) volume := by
    intro l k
    have h := hFI l
    rw [coeffMeasure_eq_prod] at h
    exact Measure.ae_count_iff.mp h.prod_right_ae k
  have hFsum : ∀ l, Summable fun k => ‖∫ eta, F l (k, eta)‖ := by
    intro l
    have h := hFI l
    rw [coeffMeasure_eq_prod] at h
    have hn := h.integral_norm_prod_left
    have hs : Summable fun k : LatticeVec d => ∫ eta, ‖F l (k, eta)‖ := by
      refine (integrable_count_iff.mp hn).congr fun k => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact Summable.of_nonneg_of_le (fun k => norm_nonneg _)
      (fun k => norm_integral_le_integral_norm _) hs
  have hEzero : ∀ l ∉ R, E l = 0 := by
    intro l hl
    funext j
    exact fieldCoeff_eq_zero_of_not_mem_regModes heps W c t hl j
  have hJzero : ∀ l ∉ R, J l = 0 := by
    intro l hl
    funext k eta
    simp only [J, hEzero l hl, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  have hFzero : ∀ l ∉ R, F l = 0 := by
    intro l hl
    funext p
    change (starRingEnd ℂ) (A p.1 p.2) * J l p.1 p.2 = 0
    rw [hJzero l hl]
    simp only [Pi.zero_apply, mul_zero]
  have hEcomm : Summable fun l : LatticeVec d =>
      latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖E l j‖ := by
    refine summable_of_ne_finset_zero (s := R) fun l hl => ?_
    simp only [hEzero l hl, Pi.zero_apply, norm_zero, Finset.sum_const_zero, mul_zero]
  have hcommfin := weightedCoeffSq_zero_commCoeff_ne_top (t := t) P hq0 E (Seps eps g)
    hEcomm hSm hfinS
  have hcommm : ∀ k, AEStronglyMeasurable
      (commCoeff q0 t E (Seps eps g) k) volume := by
    intro k
    have hz : (fun eta => commCoeff q0 t E (Seps eps g) k eta) = fun eta =>
        ∑ l ∈ R, ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k eta j *
          ((mixedBracket k eta ^ q0 - mixedBracket (k - l)
            (eta - t • latticeToEuclidean l) ^ q0 : ℝ) : ℂ) *
          Seps eps g (k - l) (eta - t • latticeToEuclidean l) := by
      funext eta
      rw [commCoeff_apply, tsum_eq_sum]
      intro l hl
      simp only [hEzero l hl, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    change AEStronglyMeasurable
      (fun eta => commCoeff q0 t E (Seps eps g) k eta) volume
    rw [hz]
    have hinner : ∀ l, AEStronglyMeasurable (fun eta : EuclideanSpace ℝ (Fin d) =>
        ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k eta j *
          ((mixedBracket k eta ^ q0 - mixedBracket (k - l)
            (eta - t • latticeToEuclidean l) ^ q0 : ℝ) : ℂ) *
          Seps eps g (k - l) (eta - t • latticeToEuclidean l)) volume := by
      intro l
      have hs := (hSm (k - l)).comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume (t • latticeToEuclidean l)).quasiMeasurePreserving
      have hp : Measurable fun eta : EuclideanSpace ℝ (Fin d) =>
          ((mixedBracket k eta ^ q0 - mixedBracket (k - l)
            (eta - t • latticeToEuclidean l) ^ q0 : ℝ) : ℂ) :=
        Complex.measurable_ofReal.comp ((measurable_mixedBracket_rpow q0 k).sub
          ((measurable_mixedBracket_rpow q0 (k - l)).comp (measurable_id.sub_const _)))
      let sj : Finset (Fin d) := Finset.univ
      change AEStronglyMeasurable (fun eta => ∑ j ∈ sj,
        E l j * Nonlinear.dtSymbol t k eta j *
          ((mixedBracket k eta ^ q0 - mixedBracket (k - l)
            (eta - t • latticeToEuclidean l) ^ q0 : ℝ) : ℂ) *
          Seps eps g (k - l) (eta - t • latticeToEuclidean l)) volume
      induction sj using Finset.induction_on with
      | empty =>
          exact (aestronglyMeasurable_const : AEStronglyMeasurable
            (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ)) volume)
      | @insert j sj hj ih =>
          simp only [Finset.sum_insert hj]
          have hm : AEStronglyMeasurable (fun eta : EuclideanSpace ℝ (Fin d) =>
              E l j * Nonlinear.dtSymbol t k eta j *
                ((mixedBracket k eta ^ q0 - mixedBracket (k - l)
                  (eta - t • latticeToEuclidean l) ^ q0 : ℝ) : ℂ)) volume :=
            ((measurable_const.mul
              (measurable_dtSymbol_fibre t k j)).mul hp).aestronglyMeasurable
          exact (hm.mul hs).add ih
    let s : Finset (LatticeVec d) := R
    change AEStronglyMeasurable (fun eta => ∑ l ∈ s, ∑ j : Fin d,
      E l j * Nonlinear.dtSymbol t k eta j *
        ((mixedBracket k eta ^ q0 - mixedBracket (k - l)
          (eta - t • latticeToEuclidean l) ^ q0 : ℝ) : ℂ) *
        Seps eps g (k - l) (eta - t • latticeToEuclidean l)) volume
    induction s using Finset.induction_on with
    | empty =>
        exact (aestronglyMeasurable_const : AEStronglyMeasurable
          (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ)) volume)
    | @insert l s hl ih =>
        simp only [Finset.sum_insert hl]
        exact (hinner l).add ih
  have hcommmp : AEStronglyMeasurable
      (mixedCoeffUncurry (commCoeff q0 t E (Seps eps g))) (coeffMeasure d d) :=
    aestronglyMeasurable_coeffMeasure_of_forall_slice hcommm
  have hC : MemLp (mixedCoeffUncurry (commCoeff q0 t E (Seps eps g))) 2
      (coeffMeasure d d) := by
    exact memLp_two_of_weightedCoeffSq_zero_ne_top hcommmp hcommfin
  let CF : CoeffIndex d d → ℂ := fun p =>
    (starRingEnd ℂ) (A p.1 p.2) * commCoeff q0 t E (Seps eps g) p.1 p.2
  have hCFI : Integrable CF (coeffMeasure d d) := MemLp.integrable_mul hA.star hC
  have hCFfib : ∀ k, Integrable (fun eta => CF (k, eta)) volume := by
    have h := hCFI
    rw [coeffMeasure_eq_prod] at h
    exact Measure.ae_count_iff.mp h.prod_right_ae
  have hCFsum : Summable fun k => ∫ eta, CF (k, eta) := by
    have h := hCFI
    rw [coeffMeasure_eq_prod] at h
    have hn := h.integral_norm_prod_left
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _)
      (fun k => norm_integral_le_integral_norm _) ?_
    refine (integrable_count_iff.mp hn).congr fun k => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcommmp⟩
  · intro k eta
    refine summable_of_ne_finset_zero (s := R) fun l hl => ?_
    simp only [E, hEzero l hl, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  · intro k eta
    refine summable_of_ne_finset_zero (s := R) fun l hl => ?_
    simp only [E, hEzero l hl, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  · intro k l
    exact (hFfib l k).aestronglyMeasurable
  · intro k
    change (∑' l, ∫⁻ eta, ‖shearPairingIntegrand t E A k l eta‖ₑ) ≠ ⊤
    rw [tsum_eq_sum (s := R)]
    · exact ENNReal.sum_ne_top.mpr fun l _ => by
        have hi : Integrable (fun eta => shearPairingIntegrand t E A k l eta) :=
          (hF_fun l k).symm ▸ hFfib l k
        exact hi.hasFiniteIntegral.ne
    · intro l hl
      have hz : ∀ eta, shearPairingIntegrand t E A k l eta = 0 := by
        intro eta
        rw [hF_apply l k eta, hFzero l hl]
        rfl
      simp only [hz, enorm_zero, lintegral_zero]
  · apply (summable_prod_of_nonneg
      (f := fun p : LatticeVec d × LatticeVec d => ‖shearPairing t E A p.1 p.2‖)
      (fun _ => norm_nonneg _)).2
    constructor
    · intro k
      have hs : Summable fun l => ‖∫ eta, F l (k, eta)‖ := by
        refine summable_of_ne_finset_zero (s := R) fun l hl => ?_
        rw [hFzero l hl]
        simp only [Pi.zero_apply, integral_zero, norm_zero]
      have heq : (fun l => ‖shearPairing t E A k l‖) =
          fun l => ‖∫ eta, F l (k, eta)‖ := by
        funext l; rw [shearPairing_apply, hF_fun l k]
      rw [heq]
      exact hs
    · have heq : (fun k => ∑' l, ‖∫ eta, F l (k, eta)‖) =
          fun k => ∑ l ∈ R, ‖∫ eta, F l (k, eta)‖ := by
        funext k
        rw [tsum_eq_sum]
        intro l hl
        rw [hFzero l hl]
        simp only [Pi.zero_apply, integral_zero, norm_zero]
      have hs : Summable fun k => ∑' l, ‖∫ eta, F l (k, eta)‖ := by
        rw [heq]
        exact summable_finsetSum R fun l _ => hFsum l
      have hshear : (fun k => ∑' l, ‖shearPairing t E A k l‖) =
          fun k => ∑' l, ‖∫ eta, F l (k, eta)‖ := by
        funext k
        congr 1
      rw [hshear]
      exact hs
  · intro k
    have heq : (fun eta => ∑' l, shearPairingIntegrand t E A k l eta) =
        fun eta => ∑ l ∈ R, F l (k, eta) := by
      funext eta
      simp only [hF_apply]
      rw [tsum_eq_sum]
      intro l hl
      rw [hFzero l hl]
      rfl
    rw [heq]
    exact integrable_finsetSum R fun l _ => hFfib l k
  · intro k
    exact hCFfib k
  · exact hCFsum

end

end Limit

end LandauDamping
