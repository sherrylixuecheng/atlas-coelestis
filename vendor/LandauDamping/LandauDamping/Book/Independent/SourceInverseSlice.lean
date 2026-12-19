import LandauDamping.Book.Independent.Statement
import LandauDamping.Physical.PlancherelBridge
import AnalysisBase.HarmonicAnalysis.ApproximateIdentityL2

/-!
# The velocity inverse integral as an `L²` function

The independent convention uses `exp (i⟪η,v⟫)` and the prefactor `(2π)⁻ᵈ`.  It is Mathlib's
forward integral Fourier transform evaluated at `-v/(2π)`, so its `L²` membership follows from
the existing `L¹ ∩ L²` agreement and one Euclidean dilation.
-/

namespace LandauDamping.IndepMV

open MeasureTheory FourierTransform ComplexInnerProductSpace
open scoped FourierTransform RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-- The dimension-only `L²` cost of the source-normalized velocity inverse transform. -/
def inverseVelSliceL2Const (d : ℕ) : ENNReal :=
  ENNReal.ofReal |((2 * Real.pi) ^ d : ℝ)⁻¹| *
    (ENNReal.ofReal ((((2 * Real.pi)⁻¹ : ℝ) ^ d)))⁻¹ ^ (1 / 2 : ℝ)

theorem inverseVelSliceL2Const_pos (d : ℕ) : 0 < inverseVelSliceL2Const d := by
  unfold inverseVelSliceL2Const
  apply ENNReal.mul_pos
  · exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr
      (inv_ne_zero (pow_ne_zero d (by positivity))))).ne'
  · apply (ENNReal.rpow_pos (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top) ?_).ne'
    rw [ENNReal.inv_ne_top]
    exact (ENNReal.ofReal_pos.mpr (pow_pos (by positivity) d)).ne'

theorem inverseVelSliceL2Const_ne_top (d : ℕ) : inverseVelSliceL2Const d ≠ ⊤ := by
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
  rw [ENNReal.inv_ne_top]
  exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)

private theorem eLpNorm_comp_pos_smul_euclidean {r : ℝ} (hr : 0 < r)
    {G : EuclideanSpace ℝ (Fin d) → ℂ} (hG : AEStronglyMeasurable G) :
    eLpNorm (fun v => G (r • v)) 2 =
      (ENNReal.ofReal (r ^ d))⁻¹ ^ (1 / 2 : ℝ) * eLpNorm G 2 := by
  have hcomp : AEStronglyMeasurable (fun v => G (r • v)) volume :=
    hG.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul
      (volume : Measure (EuclideanSpace ℝ (Fin d))) hr.ne')
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hcomp]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [Limit.lintegral_comp_smul_euclidean (d := d) hr (hG.enorm.pow_const 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hG]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]

/-- One velocity inverse-Fourier slice in the independent normalization. -/
def inverseVelSlice (b : EuclideanSpace ℝ (Fin d) → ℂ)
    (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
    ∫ eta, b eta * velChar eta v

/-- The literal independent inverse integral is a rescaled forward Fourier integral. -/
theorem inverseVelSlice_eq_fourier (b : EuclideanSpace ℝ (Fin d) → ℂ)
    (v : EuclideanSpace ℝ (Fin d)) :
    inverseVelSlice b v =
      ((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
        𝓕 b (((-(2 * Real.pi)⁻¹ : ℝ)) • v) := by
  rw [inverseVelSlice, Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards with eta
  rw [smul_eq_mul, mul_comm (b eta)]
  congr 1
  rw [velChar]
  congr 1
  push_cast
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  rw [real_inner_smul_right]
  norm_cast
  field_simp
  ring_nf
  norm_num
  ring

/-- An `L¹ ∩ L²` coefficient has an `L²` inverse slice in the source normalization. -/
theorem memLp_inverseVelSlice {b : EuclideanSpace ℝ (Fin d) → ℂ}
    (hint : Integrable b) (hL2 : MemLp b 2) :
    MemLp (inverseVelSlice b) 2 := by
  let G : EuclideanSpace ℝ (Fin d) → ℂ := 𝓕 b
  have hGc : Continuous G :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hint
  have hG2 : MemLp G 2 := by
    have hcoe : (𝓕 (hL2.toLp b) : Lp ℂ 2 volume) =ᵐ[volume] G :=
      FourierPlancherelL1L2.lpFourier_coeFn_ae_eq_fourierIntegral hint hL2
    refine (Lp.memLp (𝓕 (hL2.toLp b))).congr_norm hGc.aestronglyMeasurable ?_
    filter_upwards [hcoe] with x hx
    rw [hx]
  have hcompMeas : AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) => G (((2 * Real.pi)⁻¹ : ℝ) • v)) :=
    (hGc.comp (continuous_const_smul _)).aestronglyMeasurable
  have hcomp : MemLp
      (fun v : EuclideanSpace ℝ (Fin d) => G (((2 * Real.pi)⁻¹ : ℝ) • v)) 2 := by
    rw [memLp_two_iff_integrable_sq_norm hcompMeas]
    refine ⟨hcompMeas.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun v => sq_nonneg ‖G (((2 * Real.pi)⁻¹ : ℝ) • v)‖)]
    have hf : AEMeasurable (fun v : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (‖G v‖ ^ 2)) volume := hGc.norm.pow 2 |>.aemeasurable.ennreal_ofReal
    rw [Limit.lintegral_comp_smul_euclidean (d := d) (by positivity) hf]
    exact ENNReal.mul_lt_top (by finiteness) (by
      rw [← hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun v => sq_nonneg ‖G v‖)]
      exact (memLp_two_iff_integrable_sq_norm hGc.aestronglyMeasurable).mp hG2 |>.2)
  have hneg : MemLp
      (fun v : EuclideanSpace ℝ (Fin d) => G ((-(2 * Real.pi)⁻¹ : ℝ) • v)) 2 := by
    have hpres := Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
    simpa [Function.comp_def, neg_smul] using hcomp.comp_measurePreserving hpres
  rw [show inverseVelSlice b = fun v =>
      ((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) * G ((-(2 * Real.pi)⁻¹ : ℝ) • v) by
        funext v; exact inverseVelSlice_eq_fourier b v]
  exact hneg.const_mul _

/-- Integral-form Plancherel as an `eLpNorm` equality, proved through squared lower integrals to
avoid unfolding the `Lp` representative through `eLpNorm_congr_ae`. -/
theorem eLpNorm_fourierIntegral_eq {b : EuclideanSpace ℝ (Fin d) → ℂ}
    (hint : Integrable b) (hL2 : MemLp b 2) : eLpNorm (𝓕 b) 2 = eLpNorm b 2 := by
  let B : Lp ℂ 2 volume := hL2.toLp b
  let FB : Lp ℂ 2 volume := 𝓕 B
  have hcoe : (FB : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 𝓕 b := by
    exact FourierPlancherelL1L2.lpFourier_coeFn_ae_eq_fourierIntegral hint hL2
  have hBcoe : (B : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] b := hL2.coeFn_toLp
  have hintSq :
      (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖𝓕 b x‖ₑ ^ 2) =
        ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖b x‖ₑ ^ 2 := by
    calc
      (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖𝓕 b x‖ₑ ^ 2) =
          ∫⁻ x, ‖(FB : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ 2 := by
            apply lintegral_congr_ae
            filter_upwards [hcoe] with x hx
            rw [hx]
      _ = ‖FB‖ₑ ^ 2 := (Limit.enorm_sq_eq_lintegral FB).symm
      _ = ‖B‖ₑ ^ 2 := by
            congr 1
            rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
            exact congrArg ENNReal.ofReal (Lp.norm_fourier_eq B)
      _ = ∫⁻ x, ‖(B : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ 2 :=
        Limit.enorm_sq_eq_lintegral B
      _ = ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖b x‖ₑ ^ 2 := by
            apply lintegral_congr_ae
            filter_upwards [hBcoe] with x hx
            rw [hx]
  have hFourierMeas : AEStronglyMeasurable (𝓕 b) volume :=
    (Lp.aestronglyMeasurable FB).congr hcoe
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hFourierMeas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hint.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact congrArg (fun z : ENNReal => z ^ (1 / 2 : ℝ)) hintSq

/-- Quantitative inverse-slice estimate in the exact independent normalization. -/
theorem eLpNorm_inverseVelSlice_le {b : EuclideanSpace ℝ (Fin d) → ℂ}
    (hint : Integrable b) (hL2 : MemLp b 2) :
    eLpNorm (inverseVelSlice b) 2 ≤ inverseVelSliceL2Const d * eLpNorm b 2 := by
  let G : EuclideanSpace ℝ (Fin d) → ℂ := 𝓕 b
  have hGc : Continuous G :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hint
  have hneg : eLpNorm (fun v : EuclideanSpace ℝ (Fin d) =>
      G ((-(2 * Real.pi)⁻¹ : ℝ) • v)) 2 =
      eLpNorm (fun v : EuclideanSpace ℝ (Fin d) =>
        G (((2 * Real.pi)⁻¹ : ℝ) • v)) 2 := by
    have hp := Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
    have hm := (hGc.comp (continuous_const_smul ((2 * Real.pi)⁻¹ : ℝ))).aestronglyMeasurable
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    simpa [Function.comp_def, neg_smul] using
      eLpNorm_comp_measurePreserving hm hp (p := (2 : ENNReal))
  rw [show inverseVelSlice b = fun v =>
      ((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
        G ((-(2 * Real.pi)⁻¹ : ℝ) • v) by
      funext v; exact inverseVelSlice_eq_fourier b v]
  rw [show (fun v => ((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
      G ((-(2 * Real.pi)⁻¹ : ℝ) • v)) =
      ((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) •
        (fun v => G ((-(2 * Real.pi)⁻¹ : ℝ) • v)) by rfl,
    eLpNorm_const_smul, hneg,
    eLpNorm_comp_pos_smul_euclidean (d := d) (by positivity) hGc.aestronglyMeasurable,
    eLpNorm_fourierIntegral_eq hint hL2]
  rw [inverseVelSliceL2Const, ← ofReal_norm_eq_enorm, Complex.norm_real,
    Real.norm_eq_abs]
  rw [mul_assoc]

/-! ## Position characters on the physical source box -/

/-- A single position mode times its velocity inverse slice.  The position coordinate is measured
on the source box `(0,2π]^d`, through `Limit.physProdMeasure`. -/
def inversePhysicalMode (b : EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ)
    (p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) : ℂ :=
  posChar k p.1 * inverseVelSlice b p.2

/-- The family of physical modes is jointly measurable in the physical point and the discrete
lattice frequency. -/
theorem aestronglyMeasurable_inversePhysicalMode
    {b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hint : ∀ k, Integrable (b k)) :
    AEStronglyMeasurable
      (fun q : ((Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) × (Fin d → ℤ) =>
        inversePhysicalMode (b q.2) q.2 q.1)
      ((Limit.physProdMeasure d).prod Measure.count) := by
  have hmeas : Measurable (fun q :
      ((Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) × (Fin d → ℤ) =>
      inversePhysicalMode (b q.2) q.2 q.1) :=
    measurable_from_prod_countable_left fun k => by
      have hfourier : Continuous (𝓕 (b k)) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          continuous_inner (hint k)
      have hinv : Continuous (inverseVelSlice (b k)) := by
        rw [show inverseVelSlice (b k) = fun v =>
            ((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
              𝓕 (b k) ((-(2 * Real.pi)⁻¹ : ℝ) • v) by
          funext v
          exact inverseVelSlice_eq_fourier (b k) v]
        fun_prop
      have hchar : Continuous (posChar k) := by
        unfold posChar
        fun_prop
      exact (hchar.comp continuous_fst).mul (hinv.comp continuous_snd) |>.measurable
  exact hmeas.aestronglyMeasurable

/-- The `L²` cost of adding one spatial character is exactly the square root of the physical
box mass `(2π)^d`. -/
theorem eLpNorm_inversePhysicalMode_eq (b : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : Fin d → ℤ) (hmeas : AEStronglyMeasurable (inverseVelSlice b)) :
    eLpNorm (inversePhysicalMode b k) 2 (Limit.physProdMeasure d) =
      (ENNReal.ofReal ((2 * Real.pi) ^ d)) ^ (1 / 2 : ℝ) *
        eLpNorm (inverseVelSlice b) 2 := by
  have hmode : AEStronglyMeasurable (inversePhysicalMode b k) (Limit.physProdMeasure d) := by
    rw [Limit.physProdMeasure_def]
    have hchar : AEStronglyMeasurable
        (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) => posChar k p.1)
        ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod volume) := by
      have hc : Continuous (posChar k) := by unfold posChar; fun_prop
      exact (hc.comp continuous_fst).aestronglyMeasurable
        (μ := (CylinderFourier.Internal.TorusBox.boxMeasure d).prod volume)
    have hinv : AEStronglyMeasurable
        (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) => inverseVelSlice b p.2)
        ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod volume) :=
      hmeas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact hchar.mul hinv
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmode,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas,
    Limit.physProdMeasure_def]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hprod := hmode.eNorm.pow_const (2 : ℕ)
  rw [Limit.physProdMeasure_def] at hprod
  have hfold := lintegral_prod
    (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
      ‖inversePhysicalMode b k p‖ₑ ^ (2 : ℕ)) hprod
  rw [hfold]
  have hpoint : ∀ x : Fin d → ℝ,
      (∫⁻ v : EuclideanSpace ℝ (Fin d),
          ‖inversePhysicalMode b k (x, v)‖ₑ ^ (2 : ℕ)) =
        ∫⁻ v : EuclideanSpace ℝ (Fin d), ‖inverseVelSlice b v‖ₑ ^ (2 : ℕ) := by
    intro x
    apply lintegral_congr
    intro v
    rw [inversePhysicalMode, enorm_mul]
    have hc : ‖posChar k x‖ₑ = 1 := by
      rw [← ofReal_norm_eq_enorm, norm_posChar]
      norm_num
    rw [hc, one_mul]
  simp_rw [hpoint]
  rw [MeasureTheory.lintegral_const,
    CylinderFourier.Internal.TorusBox.boxMeasure_univ,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  ac_rfl

end

end LandauDamping.IndepMV
