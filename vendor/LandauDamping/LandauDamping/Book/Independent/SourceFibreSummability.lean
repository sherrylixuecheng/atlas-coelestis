import LandauDamping.Book.Independent.SourceDatum
import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction.GevreyTails
import AnalysisBase.HarmonicAnalysis.Cylinder.Trilinear.EnnEstimate
import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.Slice

/-!
# Summability of velocity-fibre L2 norms

A finite mixed positive-radius Gevrey norm controls the lattice `l1` sum of the unweighted
velocity-fibre `L2` norms. This is the mixed-norm input required by Minkowski for literal source
synthesis.
-/

namespace LandauDamping.IndepMV

open CylinderFourier MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem bracket_eq_mixedBracket_fibre (k : Fin d → ℤ)
    (eta : EuclideanSpace ℝ (Fin d)) : bracket k eta = mixedBracket k eta := by
  simp only [bracket, mixedBracket, freqSq, latticeNorm_sq]

private theorem latticeBracket_le_mixedBracket_fibre (k : Fin d → ℤ)
    (eta : EuclideanSpace ℝ (Fin d)) : latticeBracket k ≤ mixedBracket k eta := by
  rw [latticeBracket_eq_sqrt, mixedBracket]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖eta‖])

/-- Quantitative weighted `L²` control of the lattice `L¹` sum of velocity-fibre `L²` norms.
The second conjunct records that the displayed majorant is finite. -/
theorem FiniteGevreyCoeff.lintegral_eLpNorm_fibre_le_weighted_and_ne_top
    {lam s : ℝ} {b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : FiniteGevreyCoeff lam s b) (hlam : 0 < lam) (hs : 0 < s) :
    (∫⁻ k : Fin d → ℤ, eLpNorm (fun eta => b k eta) 2 volume ∂Measure.count) ≤
        ennL2 (fun k : Fin d → ℤ => ENNReal.ofReal
          (Real.exp (-(lam * latticeBracket k ^ s)))) *
        ennMixedL2 (fun k eta => ENNReal.ofReal (gevWeight lam s k eta) * ‖b k eta‖ₑ) ∧
      ennL2 (fun k : Fin d → ℤ => ENNReal.ofReal
          (Real.exp (-(lam * latticeBracket k ^ s)))) *
        ennMixedL2 (fun k eta => ENNReal.ofReal (gevWeight lam s k eta) * ‖b k eta‖ₑ) ≠ ⊤ ∧
      ennMixedL2 (fun k eta => ENNReal.ofReal (gevWeight lam s k eta) * ‖b k eta‖ₑ) ≠ ⊤ := by
  let G := fun k eta => ENNReal.ofReal (gevWeight lam s k eta) * ‖b k eta‖ₑ
  let A := fun k : Fin d → ℤ => ennFiberL2 G k
  let D := fun k : Fin d → ℤ => ENNReal.ofReal
    (Real.exp (-(lam * latticeBracket k ^ s)))
  have hmixed_sq : ennMixedL2 G ^ 2 =
      ∫⁻ p, ENNReal.ofReal ((gevWeight lam s p.1 p.2 * ‖b p.1 p.2‖) ^ 2)
        ∂(Measure.count.prod volume) := by
    rw [ennMixedL2, ennL2_sq, ← lintegral_count]
    calc
      (∫⁻ k, ennFiberL2 G k ^ 2 ∂Measure.count) =
          ∫⁻ k, ∫⁻ eta, G k eta ^ 2 ∂volume ∂Measure.count :=
        lintegral_congr fun k => ennFiberL2_sq G k
      _ = ∫⁻ p, G p.1 p.2 ^ 2 ∂(Measure.count.prod volume) :=
        (lintegral_prod _ (((measurable_weight_uncurry (W := fun k eta => gevWeight lam s k eta)
        (fun k => by
          simp only [gevWeight, bracket_eq_mixedBracket_fibre]
          exact Real.measurable_exp.comp ((measurable_sobolevWeight s k).const_mul lam))).ennreal_ofReal.aemeasurable.mul
            h.1.enorm).pow_const 2)).symm
      _ = _ := by
        refine lintegral_congr fun p => ?_
        dsimp [G]
        rw [ENNReal.ofReal_pow (mul_nonneg (gevWeight_pos _ _ _ _).le (norm_nonneg _)),
          ENNReal.ofReal_mul (gevWeight_pos _ _ _ _).le, ofReal_norm_eq_enorm, mul_pow]
  have hmixed : ennMixedL2 G ≠ ⊤ := by
    intro htop
    apply h.2
    rw [← hmixed_sq, htop]
    norm_num
  have hDsq : ennL2 D ≠ ⊤ := by
    have hsum := (Limit.summable_exp_neg_mul_latticeBracket_rpow
      (d := d) (by linarith : 0 < 2 * lam) hs)
    have hterm : ∀ k : Fin d → ℤ, D k ^ 2 =
        ENNReal.ofReal (Real.exp (-(2 * lam * latticeBracket k ^ s))) := by
      intro k
      dsimp [D]
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2
      ring
    have htsum : (∑' k : Fin d → ℤ, D k ^ 2) ≠ ⊤ := by
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k => (Real.exp_pos (-(2 * lam * latticeBracket k ^ s))).le) hsum]
      exact ENNReal.ofReal_ne_top
    intro htop
    apply htsum
    rw [← ennL2_sq, htop]
    norm_num
  have hpoint : ∀ k, eLpNorm (fun eta => b k eta) 2 volume ≤ D k * A k := by
    intro k
    rw [← ennFiberL2_enorm_eq_eLpNorm b k
      (aestronglyMeasurable_slice_of_coeffMeasure h.1 k)]
    have hmono : ennFiberL2 (fun k eta => ‖b k eta‖ₑ) k ≤
        ennFiberL2 (fun k eta => D k * G k eta) k := by
      apply ennFiberL2_mono
      intro ell eta
      dsimp [D, G]
      have hreal : 1 ≤ Real.exp (-(lam * latticeBracket ell ^ s)) *
          gevWeight lam s ell eta := by
        rw [gevWeight, ← Real.exp_add]
        apply Real.one_le_exp
        rw [bracket_eq_mixedBracket_fibre]
        have hbr := latticeBracket_le_mixedBracket_fibre ell eta
        have hlat : 0 ≤ latticeBracket ell := by
          rw [latticeBracket_eq_sqrt]
          exact Real.sqrt_nonneg _
        have hp := Real.rpow_le_rpow hlat hbr hs.le
        have hmul := mul_le_mul_of_nonneg_left hp hlam.le
        linarith
      calc
        ‖b ell eta‖ₑ = 1 * ‖b ell eta‖ₑ := (one_mul _).symm
        _ ≤ ENNReal.ofReal (Real.exp (-(lam * latticeBracket ell ^ s)) *
            gevWeight lam s ell eta) * ‖b ell eta‖ₑ := by
              gcongr
              simpa using ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (Real.exp (-(lam * latticeBracket ell ^ s))) *
            (ENNReal.ofReal (gevWeight lam s ell eta) * ‖b ell eta‖ₑ) := by
              rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
              ring
    refine hmono.trans_eq ?_
    dsimp [ennFiberL2]
    have hsq : ∀ eta, (D k * G k eta) ^ 2 = D k ^ 2 * G k eta ^ 2 := fun eta => by ring
    rw [lintegral_congr hsq, lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
      ← ENNReal.rpow_natCast (D k) 2, ← ENNReal.rpow_mul]
    dsimp [A, ennFiberL2]
    norm_num
  have hle : (∫⁻ k : Fin d → ℤ, eLpNorm (fun eta => b k eta) 2 volume
      ∂Measure.count) ≤ ennL2 D * ennMixedL2 G := by
    rw [lintegral_count]
    exact (ENNReal.tsum_le_tsum hpoint).trans (ennL2_tsum_mul_le D A)
  exact ⟨hle, ENNReal.mul_ne_top hDsq hmixed, hmixed⟩

/-- A finite mixed Gevrey coefficient has summable unweighted velocity-fibre `L2` norms. -/
theorem FiniteGevreyCoeff.lintegral_eLpNorm_fibre_ne_top
    {lam s : ℝ} {b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : FiniteGevreyCoeff lam s b) (hlam : 0 < lam) (hs : 0 < s) :
    (∫⁻ k : Fin d → ℤ, eLpNorm (fun eta => b k eta) 2 volume ∂Measure.count) ≠ ⊤ := by
  obtain ⟨hle, htop, _hmixed⟩ :=
    h.lintegral_eLpNorm_fibre_le_weighted_and_ne_top hlam hs
  exact ne_top_of_le_ne_top htop hle

end

end LandauDamping.IndepMV
