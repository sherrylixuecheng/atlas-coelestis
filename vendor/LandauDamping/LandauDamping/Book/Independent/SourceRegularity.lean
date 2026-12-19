import LandauDamping.Book.Independent.SourceDatum
import LandauDamping.Limit.EpsilonLimit.HkmClass.GevreyDomination

/-!
# Frequency regularity of the independent source datum

Positive Gevrey radius and exponent turn the zeroth retained coefficient's weighted `L²` bound
into `L¹` control after multiplication by any polynomial frequency weight.
-/

namespace LandauDamping.IndepMV

open CylinderFourier MeasureTheory

noncomputable section

variable {d m : ℕ} {lam s : ℝ}
variable {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
variable {a : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}

private theorem bracket_eq_mixedBracket_low (k : Fin d → ℤ)
    (eta : EuclideanSpace ℝ (Fin d)) : bracket k eta = mixedBracket k eta := by
  simp only [bracket, mixedBracket, freqSq, latticeNorm_sq]

/-- A finite positive-radius Gevrey coefficient is absolutely integrable after multiplication by
any polynomial frequency weight. -/
theorem FiniteGevreyCoeff.integrable_poly_mul
    {b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hfinite : FiniteGevreyCoeff lam s b)
    (hlam : 0 < lam) (hs : 0 < s) (r : ℕ) :
    Integrable (fun p : CoeffIndex d d =>
      mixedBracket p.1 p.2 ^ (r : ℝ) * ‖b p.1 p.2‖)
      (Measure.count.prod volume) := by
  let A : CoeffIndex d d → ℝ := fun p =>
    mixedBracket p.1 p.2 ^ (r : ℝ) *
      Real.exp (-(lam * mixedBracket p.1 p.2 ^ s))
  let B : CoeffIndex d d → ℝ := fun p =>
    gevWeight lam s p.1 p.2 * ‖b p.1 p.2‖
  have hwm : Measurable (fun p : CoeffIndex d d => gevWeight lam s p.1 p.2) := by
    refine measurable_weight_uncurry (W := fun k eta => gevWeight lam s k eta) ?_
    intro k
    simp only [gevWeight, bracket_eq_mixedBracket_low]
    exact Real.measurable_exp.comp ((measurable_sobolevWeight s k).const_mul lam)
  have hBm : AEStronglyMeasurable B (Measure.count.prod volume) :=
    hwm.aestronglyMeasurable.mul hfinite.1.norm
  have hB2 : MemLp B 2 (Measure.count.prod volume) := by
    rw [memLp_two_iff_integrable_sq_norm hBm]
    refine ⟨hBm.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun p => sq_nonneg ‖B p‖)]
    have heq : (fun p : CoeffIndex d d => ENNReal.ofReal (‖B p‖ ^ 2)) =
        fun p => ENNReal.ofReal ((gevWeight lam s p.1 p.2 * ‖b p.1 p.2‖) ^ 2) := by
      funext p
      rw [Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (gevWeight_pos _ _ _ _).le (norm_nonneg _)
    rw [heq]
    exact lt_top_iff_ne_top.mpr hfinite.2
  have hAm : AEStronglyMeasurable A (Measure.count.prod volume) :=
    (Limit.measurable_gevreyMajorant d lam s r).aestronglyMeasurable
  have hA2 : MemLp A 2 (Measure.count.prod volume) := by
    rw [memLp_two_iff_integrable_sq_norm hAm]
    have hi := Limit.integrable_gevreyMajorant_coeffMeasure d (lam := 2 * lam)
      (s := s) (rho := (2 * r : ℕ)) (by positivity) hs (by positivity)
    refine hi.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [A, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (mixedBracket_nonneg _ _) _) (Real.exp_pos _).le),
      Limit.gevreyMajorant]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (mixedBracket_nonneg _ _)]
    rw [← Real.exp_nat_mul]
    congr 1
    · simp [Nat.mul_comm]
    · congr 1
      push_cast
      ring_nf
  haveI : ENNReal.HolderTriple 2 2 1 :=
    ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
  have hAB : Integrable (A * B) (Measure.count.prod volume) :=
    memLp_one_iff_integrable.mp (hA2.mul hB2)
  refine hAB.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [Pi.mul_apply, A, B, gevWeight, bracket_eq_mixedBracket_low]
  have he : Real.exp (-(lam * mixedBracket p.1 p.2 ^ s)) *
      Real.exp (lam * mixedBracket p.1 p.2 ^ s) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  calc
    mixedBracket p.1 p.2 ^ (r : ℝ) * Real.exp (-(lam * mixedBracket p.1 p.2 ^ s)) *
          (Real.exp (lam * mixedBracket p.1 p.2 ^ s) * ‖b p.1 p.2‖)
        = mixedBracket p.1 p.2 ^ (r : ℝ) *
          ((Real.exp (-(lam * mixedBracket p.1 p.2 ^ s)) *
            Real.exp (lam * mixedBracket p.1 p.2 ^ s)) * ‖b p.1 p.2‖) := by ring
    _ = mixedBracket p.1 p.2 ^ (r : ℝ) * ‖b p.1 p.2‖ := by rw [he, one_mul]

/-- The zeroth source coefficient is absolutely integrable after every polynomial frequency
weight.  Only frequency weights are spent; no higher velocity moment is inferred. -/
theorem SourceDatum.integrable_poly_mul_coeff (D : SourceDatum m lam s u a)
    (hlam : 0 < lam) (hs : 0 < s) (r : ℕ) :
    Integrable (fun p : CoeffIndex d d =>
      mixedBracket p.1 p.2 ^ (r : ℝ) * ‖a 0 p.1 p.2‖)
      (Measure.count.prod volume) := by
  have hzero : (0 : Fin d → ℕ) ∈ multiIdx d m := by simp [mem_multiIdx]
  exact (D.finite 0 hzero).integrable_poly_mul hlam hs r

end

end LandauDamping.IndepMV
