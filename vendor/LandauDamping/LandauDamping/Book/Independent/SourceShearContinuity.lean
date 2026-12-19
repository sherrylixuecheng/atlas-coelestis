import LandauDamping.Book.Independent.SourceShearGevrey
import LandauDamping.Book.IndependentComparator
import AnalysisBase.MeasureTheory.Function.LpDominatedConvergence

/-! # Weighted coefficient continuity from dominated convergence -/

namespace LandauDamping.IndepMV

open CylinderFourier FieldTrace Geometry MeasureTheory Filter PeriodicBox
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- The product-space `L²` seminorm of a weighted coefficient is its iterated mixed norm. -/
theorem eLpNorm_weightedCoeff_eq_ennMixedL2
    (W : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : MixedCoeffField d d)
    (hW : ∀ k, Measurable (W k)) (ha : ∀ k, AEStronglyMeasurable (a k) volume) :
    eLpNorm (fun p : CoeffIndex d d => (W p.1 p.2 : ℂ) * a p.1 p.2) 2 (coeffMeasure d d) =
      ennMixedL2 (fun k eta => ENNReal.ofReal |W k eta| * ‖a k eta‖ₑ) := by
  have hj : AEStronglyMeasurable
      (fun p : CoeffIndex d d => (W p.1 p.2 : ℂ) * a p.1 p.2) (coeffMeasure d d) :=
    aestronglyMeasurable_coeffMeasure_of_forall_slice fun k =>
      (Complex.measurable_ofReal.comp (hW k)).aestronglyMeasurable.mul (ha k)
  rw [eLpNorm_two_eq_rpow_lintegral _ _ hj, ennMixedL2, ennL2]
  congr 1
  rw [lintegral_coeffMeasure_eq_tsum_lintegral]
  · apply tsum_congr
    intro k
    rw [ennFiberL2_sq]
    apply lintegral_congr
    intro eta
    rw [enorm_mul, ← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs]
  · exact hj.enorm.pow_const 2

/-- Weighted mixed `L²` dominated convergence, stated directly on coefficient fibres. -/
theorem tendsto_ennMixedL2_weighted_of_dominated
    (W : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ)
    (a : ℝ → MixedCoeffField d d) (t₀ : ℝ)
    (hW : ∀ k, Measurable (W k))
    (ha : ∀ t k, AEStronglyMeasurable (a t k) volume)
    (b : CoeffIndex d d → ℝ≥0∞)
    (hb : ∫⁻ p, b p ^ (2 : ℝ) ∂(coeffMeasure d d) ≠ ⊤)
    (hdom : ∀ t k eta, ENNReal.ofReal |W k eta| * ‖a t k eta - a t₀ k eta‖ₑ ≤ b (k, eta))
    (hlim : ∀ k eta, Tendsto (fun t => a t k eta) (nhds t₀) (nhds (a t₀ k eta))) :
    Tendsto (fun t => (ennMixedL2 (fun k eta =>
      ENNReal.ofReal |W k eta| * ‖a t k eta - a t₀ k eta‖ₑ)).toReal)
      (nhds t₀) (nhds 0) := by
  have h := MeasureTheory.tendsto_eLpNorm_two_of_dominated
    (fun (t : ℝ) (p : CoeffIndex d d) =>
      (W p.1 p.2 : ℂ) * (a t p.1 p.2 - a t₀ p.1 p.2))
    t₀
    (fun t => (aestronglyMeasurable_coeffMeasure_of_forall_slice fun k =>
      (Complex.measurable_ofReal.comp (hW k)).aestronglyMeasurable.mul
        ((ha t k).sub (ha t₀ k))).aemeasurable)
    b hb
    (fun t p => by
      rw [enorm_mul, ← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs]
      exact hdom t p.1 p.2)
    (fun p => by
      have hc : Tendsto (fun _ : ℝ => (W p.1 p.2 : ℂ)) (nhds t₀)
          (nhds (W p.1 p.2 : ℂ)) := tendsto_const_nhds
      have hs := (hlim p.1 p.2).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => a t₀ p.1 p.2) (nhds t₀)
          (nhds (a t₀ p.1 p.2)))
      simpa only [sub_self, mul_zero] using hc.mul hs)
  have heq : (fun t => (eLpNorm
      (fun p : CoeffIndex d d => (W p.1 p.2 : ℂ) * (a t p.1 p.2 - a t₀ p.1 p.2))
      2 (coeffMeasure d d)).toReal) =
      (fun t => (ennMixedL2 (fun k eta =>
        ENNReal.ofReal |W k eta| * ‖a t k eta - a t₀ k eta‖ₑ)).toReal) := by
    funext t
    apply congrArg ENNReal.toReal
    exact eLpNorm_weightedCoeff_eq_ennMixedL2 W
      (fun k eta => a t k eta - a t₀ k eta) hW (fun k => (ha t k).sub (ha t₀ k))
  rw [heq] at h
  exact h

/-- Uniform decay at radius `lam` and pointwise time continuity imply weighted `L²`
continuity at the strictly smaller radius `lam / 2`. -/
theorem tendsto_ennMixedL2_gevWeight_sub_of_uniform_decay
    (a : ℝ → MixedCoeffField d d) (t₀ C lam s : ℝ)
    (hdec : ∀ t, Limit.HasMixedGevreyDecay (a t) C lam s)
    (hcont : ∀ k eta, Tendsto (fun t => a t k eta) (nhds t₀) (nhds (a t₀ k eta))) :
    Tendsto (fun t => (ennMixedL2 (fun k eta =>
      ENNReal.ofReal (gevWeight (lam / 2) s k eta) *
        ‖a t k eta - a t₀ k eta‖ₑ)).toReal) (nhds t₀) (nhds 0) := by
  have hlam : 0 < lam := (hdec t₀).lam_pos
  have hs : 0 < s := (hdec t₀).s_pos
  have hC : 0 ≤ C := (hdec t₀).const_nonneg
  let b : CoeffIndex d d → ℝ≥0∞ := fun p => ENNReal.ofReal
    (2 * C * Real.exp (-(lam / 2 * mixedBracket p.1 p.2 ^ s)))
  have hb : ∫⁻ p, b p ^ (2 : ℝ) ∂(coeffMeasure d d) ≠ ⊤ := by
    have hi := (Limit.integrable_gevreyMajorant_coeffMeasure d (lam := lam) (s := s) (rho := 0)
      hlam hs (by positivity)).const_mul ((2 * C) ^ 2)
    have hfi := hi.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => by
      exact mul_nonneg (sq_nonneg (2 * C)) (Limit.gevreyMajorant_nonneg d lam s 0 p))] at hfi
    have heq : (fun p : CoeffIndex d d => b p ^ (2 : ℝ)) = fun p =>
        ENNReal.ofReal ((2 * C) ^ 2 * Limit.gevreyMajorant d lam s 0 p) := by
      funext p
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * C *
          Real.exp (-(lam / 2 * mixedBracket p.1 p.2 ^ s)))]
      apply congrArg ENNReal.ofReal
      simp only [Limit.gevreyMajorant, Real.rpow_zero, one_mul]
      ring_nf
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [heq]
    exact hfi.ne
  have hdom : ∀ t k eta, ENNReal.ofReal |gevWeight (lam / 2) s k eta| *
      ‖a t k eta - a t₀ k eta‖ₑ ≤ b (k, eta) := by
    intro t k eta
    have htri := norm_sub_le (a t k eta) (a t₀ k eta)
    have ht := (hdec t).norm_le k eta
    have h0 := (hdec t₀).norm_le k eta
    have hn : ‖a t k eta - a t₀ k eta‖ ≤
        2 * C * Real.exp (-(lam * mixedBracket k eta ^ s)) := by linarith
    rw [abs_of_pos (gevWeight_pos (lam / 2) s k eta)]
    rw [← ofReal_norm_eq_enorm]
    rw [← ENNReal.ofReal_mul (gevWeight_pos _ _ _ _).le]
    apply ENNReal.ofReal_le_ofReal
    calc
      gevWeight (lam / 2) s k eta * ‖a t k eta - a t₀ k eta‖
          ≤ gevWeight (lam / 2) s k eta *
            (2 * C * Real.exp (-(lam * mixedBracket k eta ^ s))) :=
        mul_le_mul_of_nonneg_left hn (gevWeight_pos _ _ _ _).le
      _ = 2 * C * Real.exp (-(lam / 2 * mixedBracket k eta ^ s)) := by
        rw [gevWeight, bracket_eq_mixedBracket]
        calc
          Real.exp (lam / 2 * mixedBracket k eta ^ s) *
              (2 * C * Real.exp (-(lam * mixedBracket k eta ^ s))) =
              2 * C * (Real.exp (lam / 2 * mixedBracket k eta ^ s) *
                Real.exp (-(lam * mixedBracket k eta ^ s))) := by ring
          _ = 2 * C * Real.exp (-(lam / 2 * mixedBracket k eta ^ s)) := by
            rw [← Real.exp_add]
            congr 2
            ring
  have htend := tendsto_ennMixedL2_weighted_of_dominated
    (fun k eta => gevWeight (lam / 2) s k eta) a t₀
    (fun k => by
      simp only [gevWeight, bracket_eq_mixedBracket]
      exact Real.measurable_exp.comp
        ((measurable_sobolevWeight s k).const_mul (lam / 2)))
    (fun t k => (hdec t).fiber_cont k |>.aestronglyMeasurable) b hb hdom hcont
  simpa only [abs_of_pos (gevWeight_pos (lam / 2) s _ _)] using htend

/-- Pointwise exponential decay at radius `lam` gives the finite weighted coefficient condition at
the strictly smaller radius `lam / 2`. -/
theorem Limit.HasMixedGevreyDecay.finiteGevreyCoeff_half
    {a : MixedCoeffField d d} {C lam s : ℝ}
    (h : Limit.HasMixedGevreyDecay a C lam s) :
    FiniteGevreyCoeff (lam / 2) s a := by
  refine ⟨aestronglyMeasurable_coeffMeasure_of_forall_slice
    (fun k => (h.fiber_cont k).aestronglyMeasurable), ?_⟩
  have hC : 0 ≤ C := h.const_nonneg
  have hi := (Limit.integrable_gevreyMajorant_coeffMeasure d (lam := lam) (s := s) (rho := 0)
    h.lam_pos h.s_pos (by positivity)).const_mul (C ^ 2)
  have hfi := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p =>
    mul_nonneg (sq_nonneg C) (Limit.gevreyMajorant_nonneg d lam s 0 p))] at hfi
  apply ne_top_of_le_ne_top hfi.ne
  apply lintegral_mono
  intro p
  apply ENNReal.ofReal_le_ofReal
  have hn := h.norm_le p.1 p.2
  have hw : gevWeight (lam / 2) s p.1 p.2 * ‖a p.1 p.2‖ ≤
      C * Real.exp (-(lam / 2 * mixedBracket p.1 p.2 ^ s)) := by
    calc
      gevWeight (lam / 2) s p.1 p.2 * ‖a p.1 p.2‖ ≤
          gevWeight (lam / 2) s p.1 p.2 *
            (C * Real.exp (-(lam * mixedBracket p.1 p.2 ^ s))) :=
        mul_le_mul_of_nonneg_left hn (gevWeight_pos _ _ _ _).le
      _ = C * Real.exp (-(lam / 2 * mixedBracket p.1 p.2 ^ s)) := by
        rw [gevWeight, bracket_eq_mixedBracket]
        calc
          Real.exp (lam / 2 * mixedBracket p.1 p.2 ^ s) *
              (C * Real.exp (-(lam * mixedBracket p.1 p.2 ^ s))) =
              C * (Real.exp (lam / 2 * mixedBracket p.1 p.2 ^ s) *
                Real.exp (-(lam * mixedBracket p.1 p.2 ^ s))) := by ring
          _ = C * Real.exp (-(lam / 2 * mixedBracket p.1 p.2 ^ s)) := by
            rw [← Real.exp_add]
            congr 2
            ring
  calc
    (gevWeight (lam / 2) s p.1 p.2 * ‖a p.1 p.2‖) ^ 2 ≤
        (C * Real.exp (-(lam / 2 * mixedBracket p.1 p.2 ^ s))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (gevWeight_pos _ _ _ _).le (norm_nonneg _)) hw 2
    _ = C ^ 2 * Limit.gevreyMajorant d lam s 0 p := by
      simp only [Limit.gevreyMajorant, Real.rpow_zero, one_mul, mul_pow]
      rw [← Real.exp_nat_mul]
      congr 1
      ring

end
end LandauDamping.IndepMV
