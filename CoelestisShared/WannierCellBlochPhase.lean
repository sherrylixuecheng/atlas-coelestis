import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Module

/-!
# Shared Bloch phase on a compact cell

The continuous multiplier, complex Bloch phase and reciprocal translation
have a single L² realization for both theorem trees.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex MeasureTheory Set
open scoped Classical InnerProduct

namespace Coelestis.SolidElectronic

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

private theorem cell_memLp (μ : Measure K) (a : C(K, ℂ)) (f : Lp ℂ 2 μ) :
    MemLp (fun x => a x * f x) 2 μ :=
  (Lp.memLp f).of_le_mul (a.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _))

private noncomputable def cellMul (μ : Measure K) (a : C(K, ℂ)) (f : Lp ℂ 2 μ) :
    Lp ℂ 2 μ := (cell_memLp μ a f).toLp _

private theorem cellMul_ae (μ : Measure K) (a : C(K, ℂ)) (f : Lp ℂ 2 μ) :
    cellMul μ a f =ᵐ[μ] fun x => a x * f x :=
  MemLp.coeFn_toLp _

private theorem cellMul_norm (μ : Measure K) (a : C(K, ℂ)) (f : Lp ℂ 2 μ) :
    ‖cellMul μ a f‖ ≤ ‖a‖ * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [cellMul_ae μ a f] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _)

private noncomputable def cellMulOperator (μ : Measure K) (a : C(K, ℂ)) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := cellMul μ a
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [cellMul_ae μ a (f + g), cellMul_ae μ a f, cellMul_ae μ a g,
          Lp.coeFn_add f g, Lp.coeFn_add (cellMul μ a f) (cellMul μ a g)]
          with x hfg hf hg hsum hsum'
        simp only [hfg, hf, hg, hsum, hsum', Pi.add_apply, mul_add]
      map_smul' := fun t f => by
        change cellMul μ a (t • f) = t • cellMul μ a f
        apply Lp.ext
        filter_upwards [cellMul_ae μ a (t • f), cellMul_ae μ a f,
          Lp.coeFn_smul t f, Lp.coeFn_smul t (cellMul μ a f)] with x htf hf hs hs'
        simp only [htf, hf, hs, hs', Pi.smul_apply, smul_eq_mul]
        ring }
    ‖a‖ (cellMul_norm μ a)

/-- Multiplication by continuous scalar functions is bounded and
complex-linear in the multiplier on a compact cell. -/
noncomputable def wannierCellMultiplier (μ : Measure K) :
    C(K, ℂ) →L[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  LinearMap.mkContinuous
    { toFun := cellMulOperator μ
      map_add' := fun a b => by
        apply ContinuousLinearMap.ext
        intro f
        change cellMul μ (a + b) f = cellMul μ a f + cellMul μ b f
        apply Lp.ext
        filter_upwards [cellMul_ae μ (a + b) f, cellMul_ae μ a f, cellMul_ae μ b f,
          Lp.coeFn_add (cellMul μ a f) (cellMul μ b f)] with x hab ha hb hs
        simp only [hab, hs, ha, hb, Pi.add_apply, ContinuousMap.add_apply, add_mul]
      map_smul' := fun t a => by
        apply ContinuousLinearMap.ext
        intro f
        change cellMul μ (t • a) f = t • cellMul μ a f
        apply Lp.ext
        filter_upwards [cellMul_ae μ (t • a) f, cellMul_ae μ a f,
          Lp.coeFn_smul t (cellMul μ a f)] with x hta ha hs
        simp only [hta, hs, ha, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc] }
    1 (fun a => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (cellMul_norm μ a))

private lemma multiplier_one (μ : Measure K) : wannierCellMultiplier μ 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  change cellMul μ 1 f =ᵐ[μ] f
  filter_upwards [cellMul_ae μ 1 f] with x hx
  simpa only [ContinuousMap.one_apply, one_mul] using hx

private lemma multiplier_mul (μ : Measure K) (a b : C(K, ℂ)) :
    wannierCellMultiplier μ (a * b) = wannierCellMultiplier μ a * wannierCellMultiplier μ b := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  change cellMul μ (a * b) f =ᵐ[μ] cellMul μ a (cellMul μ b f)
  filter_upwards [cellMul_ae μ (a * b) f, cellMul_ae μ a (cellMul μ b f),
    cellMul_ae μ b f] with x hab ha hb
  simp only [hab, ha, hb, ContinuousMap.mul_apply, mul_assoc]

private lemma multiplier_star (μ : Measure K) (a : C(K, ℂ)) :
    star (wannierCellMultiplier μ a) = wannierCellMultiplier μ (star a) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ f (cellMul μ a g) = inner ℂ (cellMul μ (star a) f) g
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cellMul_ae μ a g, cellMul_ae μ (star a) f] with x hg hf
  rw [hg, hf, ContinuousMap.star_apply]
  change inner ℂ (f x) (a x • g x) = inner ℂ (star (a x) • f x) (g x)
  rw [inner_smul_right, inner_smul_left]
  change a x * _ = star (star (a x)) * _
  rw [star_star]

/-- The complex-linear extension of the real cell-coordinate pairing
with momentum, multiplied by the imaginary unit. -/
noncomputable def wannierCellPhaseGenerator (q : Fin 3 → C(K, ℝ)) :
    (Fin 3 → ℂ) →L[ℂ] C(K, ℂ) :=
  ∑ k, (ContinuousLinearMap.proj k).smulRight
    ⟨fun x => I * (q k x : ℂ), continuous_const.mul (continuous_ofReal.comp (q k).continuous)⟩

private lemma cell_generator_apply (q : Fin 3 → C(K, ℝ)) (z : Fin 3 → ℂ) (x : K) :
    wannierCellPhaseGenerator q z x = ∑ k, z k * (I * (q k x : ℂ)) := by
  simp only [wannierCellPhaseGenerator, ContinuousLinearMap.sum_apply,
    ContinuousMap.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]

/-- The complex-momentum Bloch phase acting by multiplication in L². -/
noncomputable def wannierCellBlochPhase (μ : Measure K) (q : Fin 3 → C(K, ℝ))
    (z : Fin 3 → ℂ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  wannierCellMultiplier μ (NormedSpace.exp (wannierCellPhaseGenerator q z))

private lemma phase_add (μ : Measure K) (q : Fin 3 → C(K, ℝ)) (z w : Fin 3 → ℂ) :
    wannierCellBlochPhase μ q (z + w) = wannierCellBlochPhase μ q z * wannierCellBlochPhase μ q w := by
  unfold wannierCellBlochPhase
  rw [map_add, NormedSpace.exp_add_of_commute (Commute.all _ _), multiplier_mul]

private lemma phase_zero (μ : Measure K) (q : Fin 3 → C(K, ℝ)) :
    wannierCellBlochPhase μ q 0 = 1 := by
  rw [wannierCellBlochPhase, map_zero, NormedSpace.exp_zero, multiplier_one]

private noncomputable def phaseUnit (μ : Measure K) (q : Fin 3 → C(K, ℝ)) (z : Fin 3 → ℂ) :
    (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)ˣ :=
  { val := wannierCellBlochPhase μ q z
    inv := wannierCellBlochPhase μ q (-z)
    val_inv := by rw [← phase_add, add_neg_cancel, phase_zero]
    inv_val := by rw [← phase_add, neg_add_cancel, phase_zero] }

/-- The reciprocal-coordinate translation acts by the inverse phase
at a shift of 2π in the chosen momentum coordinate. -/
noncomputable def wannierCellBlochTranslation (μ : Measure K) (q : Fin 3 → C(K, ℝ))
    (k : Fin 3) : Lp ℂ 2 μ ≃L[ℂ] Lp ℂ 2 μ :=
  ContinuousLinearEquiv.ofUnit (phaseUnit μ q (-Pi.single k (2 * (Real.pi : ℂ))))

lemma WannierCellPhase.isUnit (μ : Measure K) (q : Fin 3 → C(K, ℝ)) (z : Fin 3 → ℂ) :
    IsUnit (wannierCellBlochPhase μ q z) :=
  (phaseUnit μ q z).isUnit

lemma WannierCellPhase.ae (μ : Measure K) (q : Fin 3 → C(K, ℝ))
    (z : Fin 3 → ℂ) (f : Lp ℂ 2 μ) :
    wannierCellBlochPhase μ q z f =ᵐ[μ] fun x =>
      Complex.exp (∑ k, z k * (I * (q k x : ℂ))) * f x := by
  filter_upwards [cellMul_ae μ (NormedSpace.exp (wannierCellPhaseGenerator q z)) f]
    with x hx
  change cellMul μ _ f x = _
  have he := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ (X := K) x)
    (continuous_eval_const x) (wannierCellPhaseGenerator q z)
  change NormedSpace.exp (wannierCellPhaseGenerator q z) x =
    NormedSpace.exp (wannierCellPhaseGenerator q z x) at he
  rw [hx, he, cell_generator_apply, ← Complex.exp_eq_exp_ℂ]

lemma WannierCellPhase.trivializes (μ : Measure K) (q : Fin 3 → C(K, ℝ))
    (z : Fin 3 → ℂ) (k : Fin 3) :
    wannierCellBlochPhase μ q (Function.update z k (z k + 2 * Real.pi)) *
      (wannierCellBlochTranslation μ q k).toContinuousLinearMap = wannierCellBlochPhase μ q z := by
  change wannierCellBlochPhase μ q (Function.update z k (z k + 2 * Real.pi)) *
    wannierCellBlochPhase μ q (-Pi.single k (2 * (Real.pi : ℂ))) = _
  rw [← phase_add, show Function.update z k (z k + 2 * Real.pi) =
      z + Pi.single k (2 * (Real.pi : ℂ)) from ?_, add_neg_cancel_right]
  ext j
  by_cases hj : j = k
  · subst j
    simp
  · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]

lemma WannierCellPhase.unitary (μ : Measure K) (q : Fin 3 → C(K, ℝ))
    (x : Fin 3 → ℝ) :
    let z : Fin 3 → ℂ := fun k => x k
    star (wannierCellBlochPhase μ q z) = Ring.inverse (wannierCellBlochPhase μ q z) := by
  let z : Fin 3 → ℂ := fun k => x k
  have hG : star (wannierCellPhaseGenerator q z) = -wannierCellPhaseGenerator q z := by
    ext y
    simp only [ContinuousMap.star_apply, ContinuousMap.neg_apply, cell_generator_apply]
    rw [star_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp [z, Complex.star_def, map_mul, mul_neg]
  change star (wannierCellMultiplier μ (NormedSpace.exp (wannierCellPhaseGenerator q z))) = _
  rw [multiplier_star, NormedSpace.star_exp, hG, ← map_neg]
  change wannierCellBlochPhase μ q (-z) = Ring.inverse (wannierCellBlochPhase μ q z)
  exact (Ring.inverse_unit (phaseUnit μ q z)).symm

end Coelestis.SolidElectronic
