import LandauDamping.Book.Independent.SourceDatum
import LandauDamping.Book.Independent.FiniteSynthesisLp
import LandauDamping.Book.Independent.SourceInverseSlice
import LandauDamping.Book.Independent.SourceFibreSummability
import LandauDamping.Physical.MomentIntegrability

/-!
# Integrability consequences of the finite source datum

This module records the measure-theoretic part of the retained-moment argument.  The remaining
identification of the independent pointwise synthesis with the cylinder `L²` inverse transform is
kept explicit in `integrable_of_memLp_moments`; it is the normalization-sensitive Plancherel seam.
-/

namespace LandauDamping.IndepMV

open CylinderFourier MeasureTheory

noncomputable section

variable {d m : ℕ} {lam s : ℝ}
variable {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
variable {a : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Retained `L²` moments through order `q` imply physical integrability.  This isolates the
physical Cauchy--Schwarz argument from the normalization-sensitive inverse-synthesis bridge. -/
theorem SourceDatum.integrable_of_memLp_moments (D : SourceDatum m lam s u a)
    {q : ℕ} (hq : d < 2 * q) (_hqm : q ≤ m)
    (hmem : ∀ alpha ∈ multiIdx d q,
      MemLp (Function.uncurry
        (fun x v => CylinderFourier.velMonomial alpha v * u x v)) 2
        (Limit.physProdMeasure d)) :
    Integrable (Function.uncurry u) (Limit.physProdMeasure d) := by
  classical
  let z : Fin d → ℕ := 0
  have hz : z ∈ multiIdx d q := by simp [z, mem_multiIdx]
  have h0 := hmem z hz
  have hjs : ∀ j : Fin d,
      MemLp (Function.uncurry
        (fun x v => CylinderFourier.velMonomial (Pi.single j q) v * u x v)) 2
        (Limit.physProdMeasure d) := by
    intro j
    apply hmem
    rw [mem_multiIdx]
    exact le_of_eq (Limit.sum_pi_single_nat_eq j q)
  have hweighted : MemLp (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
      velocityBracket p.2 ^ q * ‖u p.1 p.2‖) 2 (Limit.physProdMeasure d) := by
    have h0' : MemLp (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
        ‖Function.uncurry (fun x v => CylinderFourier.velMonomial z v * u x v) p‖) 2
        (Limit.physProdMeasure d) := h0.norm
    have hjs' : ∀ j : Fin d, MemLp (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
        ‖Function.uncurry (fun x v => CylinderFourier.velMonomial (Pi.single j q) v * u x v) p‖)
          2 (Limit.physProdMeasure d) := by
      intro j
      exact (hjs j).norm
    have hsum : MemLp (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
        ∑ j : Fin d, ‖Function.uncurry
          (fun x v => CylinderFourier.velMonomial (Pi.single j q) v * u x v) p‖) 2
        (Limit.physProdMeasure d) :=
      memLp_finsetSum Finset.univ fun j _ => hjs' j
    have hdom := (h0'.add hsum).const_mul (Limit.physMomentDomConst d q)
    refine hdom.of_le ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (((continuous_velocityBracket.comp continuous_snd).pow q).mul
        D.smooth.continuous.norm).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg
          (velocityBracket_pos p.2).le q) (norm_nonneg _))]
      have hsum0 : 0 ≤ ‖Function.uncurry
          (fun x v => CylinderFourier.velMonomial z v * u x v) p‖ +
          ∑ j : Fin d, ‖Function.uncurry
            (fun x v => CylinderFourier.velMonomial (Pi.single j q) v * u x v) p‖ := by
        positivity
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      change velocityBracket p.2 ^ q * ‖u p.1 p.2‖ ≤
        |Limit.physMomentDomConst d q| *
          |‖Function.uncurry (fun x v => CylinderFourier.velMonomial z v * u x v) p‖ +
            ∑ j : Fin d, ‖Function.uncurry
              (fun x v => CylinderFourier.velMonomial (Pi.single j q) v * u x v) p‖|
      rw [
        abs_of_nonneg (Limit.physMomentDomConst_nonneg d q), abs_of_nonneg hsum0]
      change velocityBracket p.2 ^ q * ‖u p.1 p.2‖ ≤
        Limit.physMomentDomConst d q *
          (‖Limit.physMoment (0 : Fin d → ℕ) u p‖ +
            ∑ j : Fin d, ‖Limit.physMoment (Pi.single j q) u p‖)
      exact Limit.velocityBracket_pow_mul_norm_le q u p
  have hneg := Limit.memLp_velocityBracket_neg_pow d hq
  haveI : ENNReal.HolderTriple 2 2 1 :=
    ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
  have hprod : MemLp (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ q)⁻¹ *
        (velocityBracket p.2 ^ q * ‖u p.1 p.2‖)) 1 (Limit.physProdMeasure d) :=
    hneg.fun_mul hweighted
  have hint := memLp_one_iff_integrable.mp hprod
  refine hint.mono D.smooth.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  have hB : 0 < velocityBracket p.2 := velocityBracket_pos p.2
  change ‖u p.1 p.2‖ ≤
    |(velocityBracket p.2 ^ q)⁻¹ * (velocityBracket p.2 ^ q * ‖u p.1 p.2‖)|
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hB.le q))
      (mul_nonneg (pow_nonneg hB.le q) (norm_nonneg _))), ← mul_assoc,
    inv_mul_cancel₀ (pow_pos hB q).ne', one_mul]

/-- Every retained physical velocity moment belongs to `L²` on the source box. -/
theorem SourceDatum.memLp_moment (D : SourceDatum m lam s u a)
    (hlam : 0 < lam) (hs : 0 < s) (alpha : Fin d → ℕ)
    (halpha : alpha ∈ multiIdx d m) :
    MemLp (Function.uncurry
      (fun x v => ((velMonomial alpha v : ℝ) : ℂ) * u x v)) 2
      (Limit.physProdMeasure d) :=
  (D.finite alpha halpha).memLp_of_isMixedSynthesis hlam hs (D.synthesis alpha halpha)

/-- Enough retained `L²` velocity moments make the physical source datum integrable. -/
theorem SourceDatum.integrable (D : SourceDatum m lam s u a)
    (hlam : 0 < lam) (hs : 0 < s) {q : ℕ} (hq : d < 2 * q) (hqm : q ≤ m) :
    Integrable (Function.uncurry u) (Limit.physProdMeasure d) := by
  apply D.integrable_of_memLp_moments hq hqm
  intro alpha halpha
  have hm := D.memLp_moment hlam hs alpha (by
    rw [mem_multiIdx] at halpha ⊢
    exact halpha.trans hqm)
  convert hm using 1
  funext p
  change CylinderFourier.velMonomial alpha p.2 * u p.1 p.2 =
    ((velMonomial alpha p.2 : ℝ) : ℂ) * u p.1 p.2
  congr 1
  unfold CylinderFourier.velMonomial velMonomial
  push_cast
  rfl

end

end LandauDamping.IndepMV
