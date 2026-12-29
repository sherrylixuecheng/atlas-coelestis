import Coelestis.SoftMatter.MaierSaupeEigenPairIdentity

/-!
# PS-14 · No three distinct self-consistent eigenvalues in the Maier–Saupe model

Start with the supplied self-consistency equations in the eigenframe and
the rotational moment identity already proved for each unequal eigenvalue
pair. Three distinct eigenvalues would make the (0,1) and (0,2) weighted
pair moments equal. A quarter turn in the (1,2) plane exchanges those
coordinate squares. The difference of the two Boltzmann weights has
the sign of the corresponding exponent difference. Symmetrizing the
pair moment difference therefore gives a strictly signed integral for
a measure with positive mass where x₀ is nonzero and x₁² ≠ x₂².

This is a conditional axial-symmetry result for the positive-coupling
eigenframe problem, in the setting of Fatkullin–Slastikov (2005),
DOI 10.1088/0951-7715/18/6/008. Reduction to the eigenframe and verification
of the measure hypotheses for the standard surface probability are separate.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.SoftMatter

private theorem maier_saupe_quarter_turn_coords (x : EuclideanSpace ℝ (Fin 3)) :
    let y := maierSaupePlaneRotation 1 2 (Real.pi / 2) x
    y 0 = x 0 ∧ y 1 = -x 2 ∧ y 2 = x 1 := by
  norm_num [maierSaupePlaneRotation, PiLp.toLp_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Across a quarter turn the weight difference has the sign of the
quadratic exponent difference. -/
theorem maier_saupe_quarter_turn_weight_order
    (α : ℝ) (hα : 0 < α) (lam : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    let Δ := (lam 1 - lam 2) * (x 1 ^ 2 - x 2 ^ 2)
    let y := maierSaupePlaneRotation 1 2 (Real.pi / 2) x
    let dW := maierSaupeEigenWeight α lam x - maierSaupeEigenWeight α lam y
    0 ≤ Δ * dW ∧ (Δ ≠ 0 → 0 < Δ * dW) := by
  intro Δ y dW
  let E := fun z : EuclideanSpace ℝ (Fin 3) => α * ∑ k, lam k * z k ^ 2
  obtain ⟨h0, h1, h2⟩ := maier_saupe_quarter_turn_coords x
  have hDiff : E x - E y = α * Δ := by
    dsimp only [E, Δ]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2]
    ring
  have hStrict : Δ ≠ 0 → 0 < Δ * dW := by
    intro hne
    rcases lt_or_gt_of_ne hne with hNeg | hPos
    · have hE : E x < E y := by linarith [mul_neg_of_pos_of_neg hα hNeg]
      exact mul_pos_of_neg_of_neg hNeg (sub_neg.mpr (Real.exp_lt_exp.mpr hE))
    · have hE : E y < E x := by linarith [mul_pos hα hPos]
      exact mul_pos hPos (sub_pos.mpr (Real.exp_lt_exp.mpr hE))
  refine ⟨?_, hStrict⟩
  by_cases h : Δ = 0
  · rw [h, zero_mul]
  · exact (hStrict h).le

/-- Nondegenerate rotation-invariant eigenframe self-consistency excludes
three pairwise distinct eigenvalues at every positive coupling. -/
theorem maier_saupe_eigen_uniaxial_of_nondegenerate
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) [IsFiniteMeasure μ]
    (hsph : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (α : ℝ) (hα : 0 < α) (lam : Fin 3 → ℝ)
    (hrot : ∀ i j : Fin 3, lam i ≠ lam j → ∀ t : ℝ,
      μ.map (maierSaupePlaneRotation i j t) = μ)
    (hself : ∀ k : Fin 3, ∫ x, x k ^ 2 * maierSaupeEigenWeight α lam x ∂μ =
      lam k * ∫ x, maierSaupeEigenWeight α lam x ∂μ)
    (hND : 0 < μ {x | x 0 ≠ 0 ∧ x 1 ^ 2 ≠ x 2 ^ 2}) :
    lam 0 = lam 1 ∨ lam 0 = lam 2 ∨ lam 1 = lam 2 := by
  by_contra! hDistinct
  obtain ⟨h01, h02, h12⟩ := hDistinct
  let W := maierSaupeEigenWeight α lam
  let R := maierSaupePlaneRotation 1 2 (Real.pi / 2)
  let P := fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 * ((lam 1 - lam 2) * (x 1 ^ 2 - x 2 ^ 2))
  let F := fun x => P x * W x
  let Fswap := fun x => P x * W (R x)
  let K := fun x => P x * (W x - W (R x))
  have hCoord (k : Fin 3) : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => x k) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k
  have hW : Continuous W := by
    unfold W maierSaupeEigenWeight
    simp only [Fin.sum_univ_three]
    have h0 := hCoord 0
    have h1 := hCoord 1
    have h2 := hCoord 2
    fun_prop
  have hR : Continuous R := by
    unfold R maierSaupePlaneRotation
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    split_ifs
    · exact (continuous_const.mul (hCoord 1)).sub (continuous_const.mul (hCoord 2))
    · exact (continuous_const.mul (hCoord 1)).add (continuous_const.mul (hCoord 2))
    · exact hCoord i
  have hP : Continuous P := by
    unfold P
    exact ((hCoord 0).pow 2).mul
      (continuous_const.mul (((hCoord 1).pow 2).sub ((hCoord 2).pow 2)))
  have hInt {L : EuclideanSpace ℝ (Fin 3) → ℝ} (hL : Continuous L) : Integrable L μ := by
    have hSphere : ∀ᵐ x ∂μ, x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      hsph.mono (fun x hx => by simpa [Metric.mem_sphere, dist_zero_right] using hx)
    have hOn : IntegrableOn L (Metric.sphere 0 1) μ :=
      hL.continuousOn.integrableOn_compact (isCompact_sphere _ _)
    simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hSphere] using hOn
  have hPairInt (i j : Fin 3) : Integrable (fun x => x i ^ 2 * x j ^ 2 * W x) μ :=
    hInt ((((hCoord i).pow 2).mul ((hCoord j).pow 2)).mul hW)
  have hF := hInt (hP.mul hW)
  have hFS := hInt (hP.mul (hW.comp hR))
  have hK := hInt (hP.mul (hW.sub (hW.comp hR)))
  have hEq01 := Or.resolve_left
    (mul_eq_zero.mp
      (maierSaupe_eigen_pair_identity μ hsph 0 1 (by decide) (hrot 0 1 h01) α lam hself))
    (sub_ne_zero.mpr h01)
  have hEq02 := Or.resolve_left
    (mul_eq_zero.mp
      (maierSaupe_eigen_pair_identity μ hsph 0 2 (by decide) (hrot 0 2 h02) α lam hself))
    (sub_ne_zero.mpr h02)
  change (∫ x, W x ∂μ) - 2 * α * (∫ x, x 0 ^ 2 * x 1 ^ 2 * W x ∂μ) = 0 at hEq01
  change (∫ x, W x ∂μ) - 2 * α * (∫ x, x 0 ^ 2 * x 2 ^ 2 * W x ∂μ) = 0 at hEq02
  have hZeroMoments :
      2 * α * ((∫ x, x 0 ^ 2 * x 1 ^ 2 * W x ∂μ) - ∫ x, x 0 ^ 2 * x 2 ^ 2 * W x ∂μ) = 0 := by
    linear_combination hEq02 - hEq01
  have hFzero : (∫ x, F x ∂μ) = 0 := by
    have hExpand (x : EuclideanSpace ℝ (Fin 3)) : F x =
        (lam 1 - lam 2) * (x 0 ^ 2 * x 1 ^ 2 * W x - x 0 ^ 2 * x 2 ^ 2 * W x) := by
      dsimp only [F, P]
      ring
    simp_rw [hExpand]
    rw [integral_const_mul, integral_sub (hPairInt 0 1) (hPairInt 0 2)]
    rw [(mul_eq_zero.mp hZeroMoments).resolve_left (by positivity : 2 * α ≠ 0), mul_zero]
  have hFlip (x : EuclideanSpace ℝ (Fin 3)) : F (R x) = -Fswap x := by
    obtain ⟨h0, h1, h2⟩ := maier_saupe_quarter_turn_coords x
    change R x 0 = x 0 at h0
    change R x 1 = -x 2 at h1
    change R x 2 = x 1 at h2
    dsimp only [F, Fswap, P]
    rw [h0, h1, h2]
    ring
  have hMap := integral_map (μ := μ) hR.measurable.aemeasurable (f := F)
    (hP.mul hW).aestronglyMeasurable
  rw [show μ.map R = μ from hrot 1 2 h12 (Real.pi / 2)] at hMap
  simp_rw [hFlip, integral_neg] at hMap
  have hZero : (∫ x, K x ∂μ) = 0 := by
    have hFK : K = fun x => F x - Fswap x := by funext x; exact mul_sub _ _ _
    calc
      (∫ x, K x ∂μ) = ∫ x, F x - Fswap x ∂μ :=
        congrArg (fun g : EuclideanSpace ℝ (Fin 3) → ℝ => ∫ x, g x ∂μ) hFK
      _ = (∫ x, F x ∂μ) - ∫ x, Fswap x ∂μ := integral_sub (f := F) (g := Fswap) hF hFS
      _ = 0 := by linarith only [hFzero, hMap]
  have hNonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ K x := by
    have h := (maier_saupe_quarter_turn_weight_order α hα lam x).1
    unfold K P
    rw [mul_assoc]
    exact mul_nonneg (sq_nonneg _) h
  have hSupport : {x : EuclideanSpace ℝ (Fin 3) | x 0 ≠ 0 ∧ x 1 ^ 2 ≠ x 2 ^ 2} ⊆
      Function.support K := by
    intro x hx
    have h := (maier_saupe_quarter_turn_weight_order α hα lam x).2
      (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr hx.2))
    apply ne_of_gt
    unfold K P
    rw [mul_assoc]
    exact mul_pos (sq_pos_of_ne_zero hx.1) h
  exact (ne_of_gt ((integral_pos_iff_support_of_nonneg hNonneg hK).mpr
    (hND.trans_le (measure_mono hSupport)))) hZero

end Coelestis.SoftMatter
