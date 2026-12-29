import Coelestis.Plasma.LandauUnitEnergyBridge
import Coelestis.Plasma.LandauVelocityDerivativeSlice
import Coelestis.Plasma.LandauPhysicalEnergyZero
import Mathlib.Algebra.Order.Chebyshev

/-!
# Uniform velocity derivative control on the unit cell (PL-16)

The velocity derivative of the carried real distribution is controlled
by the weighted physical velocity-coordinate slices. The velocity change
of variables contributes its Jacobian and the chain rule contributes one
dilation factor per derivative.

Catalogue id: PL-16. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory CylinderFourier LandauDamping.IndepMV LandauDamping.Limit
open CylinderFourier.Internal.TorusBox
open scoped ENNReal

/-- The weighted velocity-derivative slice has a uniform bound over a finite
comparison horizon at the printed spatial competitor order. -/
theorem landauUnitVelocityDeriv_slice_le {d K L : ℕ} {T : ℝ} {n0 : ℂ}
    {W : (Fin d → ℤ) → ℂ} (hK : d / 2 + 2 ≤ K)
    {u : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {rhoHat : ℝ → (Fin d → ℤ) → ℂ} {Ehat : ℝ → (Fin d → ℤ) → Fin d → ℂ}
    (hu : IsPhysicalCompetitor W T K L n0 u rhoHat Ehat) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Set.Icc 0 T, ∀ x,
      Integrable (fun v => (landauUnitVelocityWeight (2 * Real.pi) L v *
        ‖fderiv ℝ (fun v' => landauUnitDensity u t (x, v')) v‖) ^ 2) volume ∧
      (∫ v, (landauUnitVelocityWeight (2 * Real.pi) L v *
        ‖fderiv ℝ (fun v' => landauUnitDensity u t (x, v')) v‖) ^ 2) ≤ D := by
  classical
  let N := d / 2 + 1
  have hN : d < 2 * N := by dsimp only [N]; omega
  have hNK : N + 1 ≤ K := by dsimp only [N]; omega
  obtain ⟨C, hC, hSlice⟩ := landauWeightedVelocityDeriv_slice_le (L := L) hN hNK
  obtain ⟨hPer, _, _, hClass, _⟩ := hu
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.image_of_continuousOn hClass.norm_continuous).bddAbove
  let M' := max 0 M
  have hM' : 0 ≤ M' := le_max_left _ _
  let r : ℝ := 2 * Real.pi
  let J : ℝ := (r ^ d)⁻¹
  have hr : 0 < r := Real.two_pi_pos
  have hJ : 0 < J := inv_pos.mpr (pow_pos hr _)
  refine ⟨(d : ℝ) * (d : ℝ) * (r ^ 2 * (J * (C * M' ^ 2))), by positivity, ?_⟩
  intro t ht x
  have hut := hClass.1 t ht
  have hNorm : physicalHkEllNorm K L (u t) ≤ M' :=
    (hM ⟨t, ht, rfl⟩).trans (le_max_right _ _)
  have hNormNonneg : 0 ≤ physicalHkEllNorm K L (u t) := by
    unfold physicalHkEllNorm
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  let X := Fin d → ℝ
  let V := EuclideanSpace ℝ (Fin d)
  let A : X →L[ℝ] V :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  let S : X →L[ℝ] X × V := (0 : X →L[ℝ] X).prod (r • A)
  let P (v : X) : X × V := (r • x, WithLp.toLp 2 (r • v))
  let Vs (v : X) : V := WithLp.toLp 2 (r • v)
  let G (v : X) := fderiv ℝ (fun v' => landauUnitDensity u t (x, v')) v
  let H (i : Fin d) (v : V) := ‖landauWeightedVelocityDeriv L i (u t) (r • x) v‖ ^ 2
  have hAffine : P = fun z => S z + (r • x, 0) := by
    funext z
    change (r • x, A (r • z)) = (0 + r • x, r • A z + 0)
    rw [map_smul, zero_add, add_zero]
  have hP (v : X) : HasFDerivAt P S v := by
    rw [hAffine]
    exact S.hasFDerivAt.add_const _
  have hPC : ContDiff ℝ 1 P := by
    rw [hAffine]
    exact S.contDiff.add contDiff_const
  have hK1 : 1 ≤ K := by omega
  have hutC : ContDiff ℝ 1 (Function.uncurry (u t)) :=
    hut.1.of_le (by exact_mod_cast hK1)
  have hUV : ContDiff ℝ 1 (fun v => landauUnitDensity u t (x, v)) :=
    Complex.reCLM.contDiff.comp (hutC.comp hPC)
  have hGC : Continuous G := hUV.continuous_fderiv one_ne_zero
  have hComponent (v : X) (i : Fin d) :
      G v (Pi.single i 1) =
        r * (fderiv ℝ (Function.uncurry (u t)) (P v) (0, EuclideanSpace.single i 1)).re := by
    have hD := ((hutC.differentiable one_ne_zero) (P v)).hasFDerivAt.comp v (hP v)
    have hRe := Complex.reCLM.hasFDerivAt.comp v hD
    change fderiv ℝ (Complex.reCLM ∘ Function.uncurry (u t) ∘ P) v _ = _
    rw [hRe.fderiv]
    change (fderiv ℝ (Function.uncurry (u t)) (P v) (S (Pi.single i 1))).re = _
    have hS : S (Pi.single i 1) = r • ((0 : X), EuclideanSpace.single i 1) := by
      change ((0 : X), r • A (Pi.single i 1)) =
        (r • (0 : X), r • EuclideanSpace.single i 1)
      rw [smul_zero]
      rfl
    rw [hS, map_smul]
    simp
  let omega := landauUnitVelocityWeight (d := d) r L
  have hOmega (v : X) : omega v = velocityBracket (Vs v) ^ L :=
    landauUnitVelocityWeight_eq_bracket v
  have hOmegaNonneg (v : X) : 0 ≤ omega v := by
    rw [hOmega]
    exact pow_nonneg (velocityBracket_pos _).le _
  have hOmegaC : Continuous omega := by
    unfold omega landauUnitVelocityWeight
    fun_prop
  have hOp (v : X) : ‖G v‖ ≤ ∑ i : Fin d, ‖G v (Pi.single i 1)‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    intro a
    have hExpand : a = ∑ i : Fin d, a i • Pi.single i (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      ‖G v a‖ = ‖∑ i : Fin d, a i • G v (Pi.single i 1)‖ := by
        conv_lhs => rw [hExpand]
        rw [map_sum]
        simp only [map_smul]
      _ ≤ ∑ i : Fin d, ‖a i • G v (Pi.single i 1)‖ := norm_sum_le _ _
      _ ≤ _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm a i) (norm_nonneg _)
  have hCompLe (v : X) (i : Fin d) :
      omega v * ‖G v (Pi.single i 1)‖ ≤
        r * ‖landauWeightedVelocityDeriv L i (u t) (r • x) (Vs v)‖ := by
    rw [hComponent, norm_mul, Real.norm_of_nonneg hr.le, landauWeightedVelocityDeriv,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (velocityBracket_pos _).le _)]
    rw [← hOmega, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (hOmegaNonneg v)) hr.le
  have hPoint (v : X) : (omega v * ‖G v‖) ^ 2 ≤ (d : ℝ) * ∑ i, r ^ 2 * H i (Vs v) := by
    have hLe : omega v * ‖G v‖ ≤
        ∑ i : Fin d, r * ‖landauWeightedVelocityDeriv L i (u t) (r • x) (Vs v)‖ := by
      exact (mul_le_mul_of_nonneg_left (hOp v) (hOmegaNonneg v)).trans
        (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hCompLe v i)
    refine (pow_le_pow_left₀ (by positivity [hOmegaNonneg v]) hLe 2).trans ?_
    simpa only [Finset.card_univ, Fintype.card_fin, H, mul_pow] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : Fin d => r * ‖landauWeightedVelocityDeriv L i (u t) (r • x) (Vs v)‖))
  have hScale : Continuous (fun v : X => r • v) :=
    ((continuous_const : Continuous fun _ : X => r).smul continuous_id)
  have hVs : Measurable Vs :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hScale).measurable
  have hMap : Measure.map Vs volume = ENNReal.ofReal J • volume :=
    (landauPhysicalPhase_map_marginals d).2
  have hTerm (i : Fin d) : Integrable (fun v => r ^ 2 * H i (Vs v)) volume ∧
      (∫ v, r ^ 2 * H i (Vs v)) ≤ r ^ 2 * (J * (C * M' ^ 2)) := by
    obtain ⟨hI, hBound⟩ :=
      hSlice hut (fun v => landauPeriodicX2pi_of_update (hPer t v)) i (r • x)
    have hIS : Integrable (H i) (Measure.map Vs volume) := by
      rw [hMap]
      exact hI.smul_measure ENNReal.ofReal_ne_top
    refine ⟨(hIS.comp_aemeasurable hVs.aemeasurable).const_mul _, ?_⟩
    rw [integral_const_mul, ← integral_map hVs.aemeasurable hIS.aestronglyMeasurable,
      hMap, integral_smul_measure, ENNReal.toReal_ofReal hJ.le, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hBound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNormNonneg hNorm 2) hC))
      hJ.le) (sq_nonneg _)
  have hMajor : Integrable (fun v => (d : ℝ) * ∑ i, r ^ 2 * H i (Vs v)) volume :=
    (integrable_finsetSum _ fun i _ => (hTerm i).1).const_mul _
  have hMinor : Integrable (fun v => (omega v * ‖G v‖) ^ 2) volume :=
    hMajor.mono' ((hOmegaC.mul hGC.norm).pow 2).aestronglyMeasurable
      (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPoint v)
  refine ⟨hMinor, (integral_mono hMinor hMajor hPoint).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hTerm i).1)]
  calc
    _ ≤ (d : ℝ) * ∑ _ : Fin d, r ^ 2 * (J * (C * M' ^ 2)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hTerm i).2) (Nat.cast_nonneg d)
    _ = _ := by simp [mul_assoc]

end Coelestis.Plasma
