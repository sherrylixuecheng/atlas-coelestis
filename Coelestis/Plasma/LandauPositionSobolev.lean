import LandauDamping.Physical.PositionSup
import LandauDamping.Physical.ClassCoeffSize
import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.CoeffIntegral

/-!
# The position Sobolev slice estimate at the printed uniqueness order (PL-16)

On the periodic position box, `N > d/2` derivatives control the supremum over position
of the squared velocity `L²` norm. The position Fourier proof is applied fibrewise and
then integrated in velocity. Consequently it also applies to a velocity-weighted
derivative of a competitor when `K - 1 > d/2`.

Catalogue id: PL-16. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open CylinderFourier CoordSobolev LandauDamping.Limit MeasureTheory PeriodicBox
open CylinderFourier.Internal.TorusBox
open scoped ContDiff

/-- Parseval on one physical position cell with the mass-one torus coefficients. -/
theorem landauPosition_hasSum_sq_massOneCoeff {d : ℕ} {w : (Fin d → ℝ) → ℂ}
    (hw : Continuous w) (hp : PeriodicX2pi w) :
    HasSum (fun k => ‖massOneCoeff w k‖ ^ 2)
      (((2 * Real.pi) ^ d)⁻¹ * ∫ x, ‖w x‖ ^ 2 ∂boxMeasure d) := by
  obtain ⟨U, hUc, hU⟩ := exists_continuous_torusDescent hw hp
  let g : C(UnitAddTorus (Fin d), ℂ) := ⟨U, hUc⟩
  let gLp := g.toLp 2 volume ℂ
  have hgLp : (gLp : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] U :=
    g.coeFn_toLp (p := 2) volume
  have hcoeff (k : Fin d → ℤ) :
      UnitAddTorus.mFourierCoeff (gLp : UnitAddTorus (Fin d) → ℂ) k = massOneCoeff w k :=
    (CylinderFourier.mFourierCoeff_congr_ae hgLp k).trans
      (massOneCoeff_eq_mFourierCoeff w U hU k).symm
  have hintegral : (∫ t, ‖gLp t‖ ^ 2) =
      ((2 * Real.pi) ^ d)⁻¹ * ∫ x, ‖w x‖ ^ 2 ∂boxMeasure d := by
    calc
      (∫ t, ‖gLp t‖ ^ 2) = ∫ t, ‖U t‖ ^ 2 :=
        integral_congr_ae (hgLp.mono fun _ ht => congrArg (fun z : ℂ => ‖z‖ ^ 2) ht)
      _ = _ := by
        rw [integral_torus_eq_inv_boxVolume_smul_integral_box (d := d) (E := ℝ)]
        simp only [smul_eq_mul, hU]
  rw [← hintegral]
  exact (UnitAddTorus.hasSum_sq_mFourierCoeff gLp).congr_fun
    (fun k => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hcoeff k).symm)

private theorem massOneCoeff_iterated_position {d : ℕ} (j : Fin d) (N : ℕ)
    {w : (Fin d → ℝ) → ℂ} (hw : ContDiff ℝ ((N : ℕ) : WithTop ℕ∞) w)
    (hp : PeriodicX2pi w) (k : Fin d → ℤ) :
    massOneCoeff ((coordDerivX j)^[N] w) k =
      (Complex.I * ((k j : ℝ) : ℂ)) ^ N * massOneCoeff w k := by
  simp only [massOneCoeff_eq_nu_mul_boxCoeff, boxCoeff_iterate_coordDerivX_exactOrder j N hw hp k]
  ring

private noncomputable def landauSliceConst (d N : ℕ) : ℝ :=
  (∑' k : Fin d → ℤ, ((latticeBracket k ^ N)⁻¹ : ℝ) ^ 2) *
    (((1 + 2 * d : ℕ) : ℝ) ^ N * ((2 * Real.pi) ^ d)⁻¹)

private theorem position_sq_le {d N : ℕ} (hN : d < 2 * N)
    {w : (Fin d → ℝ) → ℂ} (hw : ContDiff ℝ ((N : ℕ) : WithTop ℕ∞) w)
    (hp : PeriodicX2pi w) (x : Fin d → ℝ) :
    ‖w x‖ ^ 2 ≤ landauSliceConst d N *
      ((∫ y, ‖w y‖ ^ 2 ∂boxMeasure d) +
        ∑ j : Fin d, ∫ y, ‖(coordDerivX j)^[N] w y‖ ^ 2 ∂boxMeasure d) := by
  let a (k : Fin d → ℤ) : ℝ := (latticeBracket k ^ N)⁻¹
  let b (k : Fin d → ℤ) : ℝ := latticeBracket k ^ N * ‖massOneCoeff w k‖
  let C : ℝ := ((1 + 2 * d : ℕ) : ℝ) ^ N
  let J : ℝ := ((2 * Real.pi) ^ d)⁻¹
  let DW (j : Fin d) := (coordDerivX j)^[N] w
  have hNpos : 0 < N := by omega
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ha (k : Fin d → ℤ) : 0 ≤ a k :=
    inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (one_le_latticeBracket k)) N)
  have hb (k : Fin d → ℤ) : 0 ≤ b k :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_latticeBracket k)) N) (norm_nonneg _)
  have hA : Summable (fun k => a k ^ 2) :=
    (summable_latticeBracket_npow_inv N hN).congr fun k => by
      dsimp only [a]
      rw [inv_pow, ← pow_mul, mul_comm N]
  have hsW := landauPosition_hasSum_sq_massOneCoeff hw.continuous hp
  have hsD (j : Fin d) : HasSum (fun k => ‖massOneCoeff (DW j) k‖ ^ 2)
      (J * ∫ y, ‖DW j y‖ ^ 2 ∂boxMeasure d) := by
    have hC0 : Continuous (DW j) :=
      (contDiff_iterate_coordDerivX_natOrder j N 0 (by simpa using hw)).continuous
    have hPer : PeriodicX2pi (DW j) := periodicX2pi_iterate_coordDerivX_exactOrder j N hw hp
    exact landauPosition_hasSum_sq_massOneCoeff hC0 hPer
  have hD (j : Fin d) (k : Fin d → ℤ) :
      ‖massOneCoeff (DW j) k‖ ^ 2 = (k j : ℝ) ^ (2 * N) * ‖massOneCoeff w k‖ ^ 2 := by
    rw [show DW j = (coordDerivX j)^[N] w from rfl, massOneCoeff_iterated_position j N hw hp,
      norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, ← pow_mul, mul_comm N 2, pow_mul, sq_abs, ← pow_mul]
  let main (k : Fin d → ℤ) : ℝ :=
    C * (‖massOneCoeff w k‖ ^ 2 + ∑ j : Fin d, ‖massOneCoeff (DW j) k‖ ^ 2)
  have hdom (k : Fin d → ℤ) : b k ^ 2 ≤ main k := by
    have hZ : ∑ i : Fin d, ((0 : EuclideanSpace ℝ (Fin d)) i) ^ (2 * N) = 0 := by
      simp [zero_pow (by omega : 2 * N ≠ 0)]
    have hlat := latticeBracket_pow_le_sum_coord_pow N k
    rw [hZ, add_zero] at hlat
    have hmul := mul_le_mul_of_nonneg_right hlat (sq_nonneg ‖massOneCoeff w k‖)
    calc
      b k ^ 2 = latticeBracket k ^ (2 * N) * ‖massOneCoeff w k‖ ^ 2 := by
        dsimp only [b]
        rw [mul_pow, ← pow_mul, mul_comm N]
      _ ≤ C * ((1 + ∑ i : Fin d, (k i : ℝ) ^ (2 * N)) * ‖massOneCoeff w k‖ ^ 2) := by
        simpa only [C, mul_assoc] using hmul
      _ = main k := by
        simp_rw [main, hD, ← Finset.sum_mul]
        ring
  have hsumD : HasSum (fun k => ∑ j : Fin d, ‖massOneCoeff (DW j) k‖ ^ 2)
      (∑ j : Fin d, J * ∫ y, ‖DW j y‖ ^ 2 ∂boxMeasure d) :=
    hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => hsD j
  have hsumMain : HasSum main
      (C * (J * (∫ y, ‖w y‖ ^ 2 ∂boxMeasure d) +
        ∑ j : Fin d, J * ∫ y, ‖DW j y‖ ^ 2 ∂boxMeasure d)) :=
    (hsW.add hsumD).mul_left C
  have hB : Summable (fun k => b k ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hdom hsumMain.summable
  have htwo : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hCS := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg htwo ha hb
    (by simpa only [Real.rpow_two] using hA) (by simpa only [Real.rpow_two] using hB)
  have hCancel (k : Fin d → ℤ) : a k * b k = ‖massOneCoeff w k‖ := by
    dsimp only [a, b]
    rw [← mul_assoc, inv_mul_cancel₀
      (pow_pos (zero_lt_one.trans_le (one_le_latticeBracket k)) _).ne', one_mul]
  simp only [hCancel, Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  have hboxSum : Summable fun k => ‖boxCoeff w k‖ := by
    refine (hCS.1.mul_left ‖((PeriodicSynthesis.fourierModeNormalization d : ℝ) : ℂ)⁻¹‖).congr
      fun k => ?_
    rw [boxCoeff_eq_nu_inv_mul_massOneCoeff, norm_mul]
  have hSeries := hasSum_massOneCoeff_latticeChar hw.continuous hp hboxSum x
  have hterm (k : Fin d → ℤ) : ‖massOneCoeff w k * latticeChar k x‖ = ‖massOneCoeff w k‖ := by
    simp [norm_latticeChar]
  have hwLe : ‖w x‖ ≤ Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2) := by
    rw [← hSeries.tsum_eq]
    exact (norm_tsum_le_tsum_norm (hCS.1.congr fun k => (hterm k).symm)).trans
      (by simpa only [hterm] using hCS.2)
  have hAle : 0 ≤ ∑' k, a k ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hBle : 0 ≤ ∑' k, b k ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  calc
    ‖w x‖ ^ 2 ≤ (Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hwLe 2
    _ = (∑' k, a k ^ 2) * ∑' k, b k ^ 2 := by rw [mul_pow, Real.sq_sqrt hAle, Real.sq_sqrt hBle]
    _ ≤ (∑' k, a k ^ 2) * ∑' k, main k :=
      mul_le_mul_of_nonneg_left (hB.tsum_le_tsum hdom hsumMain.summable) hAle
    _ = _ := by rw [hsumMain.tsum_eq, ← Finset.mul_sum]; dsimp only [landauSliceConst, a, C, J, DW]; ring

set_option maxHeartbeats 600000 in
/-- On the periodic box, square-integrable pure position derivatives at order `N > d/2`
control every position slice in velocity `L²`. -/
theorem landauPosition_velocitySlice_le {d N : ℕ} (hN : d < 2 * N) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ},
        Continuous (Function.uncurry u) →
        (∀ v, ContDiff ℝ ((N : ℕ) : WithTop ℕ∞) (fun x => u x v)) →
        (∀ v, PeriodicX2pi (fun x => u x v)) →
        Integrable (fun p => ‖u p.1 p.2‖ ^ 2) ((boxMeasure d).prod volume) →
        (∀ j : Fin d, Integrable (fun p => ‖iteratedPositionDeriv j N u p.1 p.2‖ ^ 2)
          ((boxMeasure d).prod volume)) →
        ∀ x, Integrable (fun v => ‖u x v‖ ^ 2) volume ∧
          (∫ v, ‖u x v‖ ^ 2) ≤ C *
            ((∫ p, ‖u p.1 p.2‖ ^ 2 ∂((boxMeasure d).prod volume)) +
              ∑ j : Fin d, ∫ p, ‖iteratedPositionDeriv j N u p.1 p.2‖ ^ 2
                ∂((boxMeasure d).prod volume)) := by
  let C := landauSliceConst d N
  have hC : 0 ≤ C := by
    dsimp only [C, landauSliceConst]
    exact mul_nonneg (tsum_nonneg fun _ => sq_nonneg _) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro u hu hDiff hPer huSq hDerivSq x
  let W (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
    C * ((∫ y, ‖u y v‖ ^ 2 ∂boxMeasure d) +
      ∑ j : Fin d, ∫ y, ‖iteratedPositionDeriv j N u y v‖ ^ 2 ∂boxMeasure d)
  have hD (j : Fin d) : Integrable (fun v => ∫ y, ‖iteratedPositionDeriv j N u y v‖ ^ 2
      ∂boxMeasure d) volume := (hDerivSq j).integral_prod_right
  have hSumD : Integrable (fun v => ∑ j : Fin d,
      ∫ y, ‖iteratedPositionDeriv j N u y v‖ ^ 2 ∂boxMeasure d) volume :=
    integrable_finsetSum _ fun j _ => hD j
  have hW : Integrable W volume :=
    (huSq.integral_prod_right.add
      hSumD).const_mul C
  have hpoint (v : EuclideanSpace ℝ (Fin d)) : ‖u x v‖ ^ 2 ≤ W v :=
    position_sq_le hN (hDiff v) (hPer v) x
  have hMeas : AEStronglyMeasurable (fun v => ‖u x v‖ ^ 2) volume :=
    ((hu.comp (Continuous.prodMk_right x)).norm.pow 2).aestronglyMeasurable
  have hSlice : Integrable (fun v => ‖u x v‖ ^ 2) volume := by
    apply Integrable.mono' hW hMeas
    exact ae_of_all _ fun v => by
      change ‖‖u x v‖ ^ 2‖ ≤ W v
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpoint v
  refine ⟨hSlice, (integral_mono hSlice hW hpoint).trans_eq ?_⟩
  dsimp only [W]
  rw [integral_const_mul, integral_add huSq.integral_prod_right
    hSumD, integral_finsetSum _ (fun j _ => hD j),
    ← integral_prod_symm _ huSq]
  congr 2
  exact Finset.sum_congr rfl fun j _ => (integral_prod_symm _ (hDerivSq j)).symm

end Coelestis.Plasma
