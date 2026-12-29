import Coelestis.MaterialsResponse.BlochWallCoercivity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PDE.Analysis.MeasureTheory.LpNorm
import PDE.Spaces.Sobolev.Variational.Spaces.H1

/-!
# MR-22 · Native whole-space Sobolev coercivity of a Bloch wall

For a real whole-space H¹ variation orthogonal in L² to the actual
translation derivative, the Bloch-wall square has lower bound κ²
times the squared L² norm. The derivative is the order-one weak
coordinate of the native Sobolev graph space. The scalar pullback
from Euclidean dimension one is measure preserving. Compact smooth
approximations are corrected by a fixed test function to preserve
orthogonality while taking the graph-norm limit.
-/

set_option autoImplicit false
open Function Filter MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped Topology InnerProductSpace ENNReal

namespace Coelestis.MaterialsResponse

private noncomputable abbrev LineL2 := Lp ℝ (2 : ℝ≥0∞) (volume : Measure ℝ)

private noncomputable def wallAxis :=
  (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm

private lemma wallAxis_measurePreserving :
    MeasurePreserving wallAxis volume (domainMeasure 1 Set.univ) := by
  have hfun : wallAxis =
      WithLp.toLp 2 ∘ ⇑(MeasurableEquiv.funUnique (Fin 1) ℝ).symm := by
    ext t
    simp [wallAxis, PiLp.equivOfUnique_symm_apply]
  rw [hfun]
  simpa only [domainMeasure, Measure.restrict_univ] using
    (PiLp.volume_preserving_toLp (Fin 1)).comp
      ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

private noncomputable def wallPullback :
    DerivLp 1 2 Set.univ →L[ℝ] LineL2 :=
  (Lp.compMeasurePreservingₗᵢ ℝ wallAxis wallAxis_measurePreserving).toContinuousLinearMap

private lemma wallPullback_ae (u : DerivLp 1 2 Set.univ) :
    (wallPullback u : ℝ → ℝ) =ᵐ[volume] fun x => u (wallAxis x) :=
  Lp.coeFn_compMeasurePreserving u wallAxis_measurePreserving

private noncomputable def wallBase (u : H1Space 1) : LineL2 :=
  wallPullback (wkpBaseCoordinateCLM u)

private noncomputable def wallDerivative (u : H1Space 1) : LineL2 :=
  wallPullback (wkpCoordinateCLM (singleDerivIndex (n := 1) 0) u)

private lemma continuous_wallBase : Continuous wallBase :=
  wallPullback.continuous.comp wkpBaseCoordinateCLM.continuous

private lemma continuous_wallDerivative : Continuous wallDerivative :=
  wallPullback.continuous.comp (wkpCoordinateCLM (singleDerivIndex (n := 1) 0)).continuous

private lemma native_test_coordinates (f : ℝ^1 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) :
    let U : H1Space 1 := mkWkpSpaceOnOfContDiff (f := f) hf hs
    ((wallBase U : ℝ → ℝ) =ᵐ[volume] f ∘ wallAxis) ∧
      ((wallDerivative U : ℝ → ℝ) =ᵐ[volume] deriv (f ∘ wallAxis)) := by
  dsimp only
  let U : H1Space 1 := mkWkpSpaceOnOfContDiff (f := f) hf hs
  have hu : ((wkpBaseCoordinateCLM U : DerivLp 1 2 Set.univ) : ℝ^1 → ℝ)
      =ᵐ[domainMeasure 1 Set.univ] f := by
    simpa only [wkpBaseCoordinateCLM_apply, U, baseIndex_toList, PDE.iteratedPartialDeriv] using
      (mkWkpSpaceOnOfContDiff_apply_ae (n := 1) (k := 1) (p := (2 : ℝ≥0∞))
        (Ω := Set.univ) (f := f) hf hs (baseIndex 1 1))
  have hd : ((wkpCoordinateCLM (singleDerivIndex (n := 1) 0) U :
      DerivLp 1 2 Set.univ) : ℝ^1 → ℝ) =ᵐ[domainMeasure 1 Set.univ] fun x => (∂[0] f) x := by
    simpa only [wkpCoordinateCLM_apply, U, singleDerivIndex_toList, PDE.iteratedPartialDeriv] using
      (mkWkpSpaceOnOfContDiff_apply_ae (n := 1) (k := 1) (p := (2 : ℝ≥0∞))
        (Ω := Set.univ) (f := f) hf hs (singleDerivIndex (n := 1) 0))
  refine ⟨(wallPullback_ae _).trans (wallAxis_measurePreserving.quasiMeasurePreserving.ae_eq_comp hu),
    (wallPullback_ae _).trans ((wallAxis_measurePreserving.quasiMeasurePreserving.ae_eq_comp hd).trans ?_)⟩
  exact ae_of_all _ fun x => (PDE.deriv_comp_equivOfUnique_symm f x
    (hf.differentiable (by simp)).differentiableAt).symm

private lemma wallMode_data (α κ c : ℝ) (hα : 0 < α) (hκ : 0 < κ) :
    let θ := fun x : ℝ => 2 * Real.arctan (Real.exp (κ / α * (x - c)))
    MemLp (deriv θ) 2 (volume : Measure ℝ) ∧ Continuous (deriv θ) ∧
      (∀ x, 0 < deriv θ x) := by
  intro θ
  let s : ℝ := κ / α
  have hs : 0 < s := div_pos hκ hα
  let k (x : ℝ) := Real.sin (θ x)
  let b (x : ℝ) := -κ * Real.cos (θ x)
  let q (x : ℝ) := κ * s * k x ^ 2
  have hbase := blochWall_minimizer α κ hα hκ
  have hθ (x : ℝ) : HasDerivAt θ (s * k x) x := by
    have h := hbase.2.2.1 (x - c)
    have hshift : HasDerivAt (fun t : ℝ => t - c) 1 x := (hasDerivAt_id x).sub_const c
    change HasDerivAt (fun t : ℝ => 2 * Real.arctan (Real.exp (κ / α * (t - c))))
      (κ / α * Real.sin (2 * Real.arctan (Real.exp (κ / α * (x - c))))) x
    simpa only [Function.comp_def, mul_one] using h.comp x hshift
  have hv : deriv θ = fun x => s * k x := funext fun x => (hθ x).deriv
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr fun x => (hθ x).continuousAt
  have hkc : Continuous k := Real.continuous_sin.comp hθc
  have hkp (x : ℝ) : 0 < k x := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos (by norm_num) (Real.arctan_pos.mpr (Real.exp_pos _))
    · change 2 * Real.arctan (Real.exp (κ / α * (x - c))) < Real.pi
      linarith [Real.arctan_lt_pi_div_two (Real.exp (κ / α * (x - c)))]
  have hbd (x : ℝ) : HasDerivAt b (q x) x := by
    refine ((hθ x).cos.const_mul (-κ)).congr_deriv ?_
    dsimp only [q, k]
    ring
  have hshiftTop : Tendsto (fun x : ℝ => x - c) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right _ (-c) tendsto_id
  have hshiftBot : Tendsto (fun x : ℝ => x - c) atBot atBot := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atBot_add_const_right _ (-c) tendsto_id
  have hθtop : Tendsto θ atTop (𝓝 Real.pi) := hbase.2.1.comp hshiftTop
  have hθbot : Tendsto θ atBot (𝓝 0) := hbase.1.comp hshiftBot
  have htop : Tendsto b atTop (𝓝 κ) := by
    simpa only [b, Function.comp_apply, Real.cos_pi, mul_neg_one, neg_neg] using
      ((Real.continuous_cos.tendsto Real.pi).comp hθtop).const_mul (-κ)
  have hbot : Tendsto b atBot (𝓝 (-κ)) := by
    simpa only [b, Function.comp_apply, Real.cos_zero, mul_one] using
      ((Real.continuous_cos.tendsto 0).comp hθbot).const_mul (-κ)
  have hq0 (x : ℝ) : 0 ≤ q x := mul_nonneg (mul_nonneg hκ.le hs.le) (sq_nonneg _)
  have hqRight : IntegrableOn q (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hbd x) (fun x _ => hq0 x) htop
  have hqReflect : IntegrableOn (fun x => q (-x)) (Ioi (0 : ℝ)) := by
    apply integrableOn_Ioi_deriv_of_nonneg' (g := fun x => -b (-x)) (l := κ)
    · intro x _
      have hneg : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).fun_neg
      simpa only [Function.comp_def, mul_neg_one, neg_neg] using ((hbd (-x)).comp x hneg).fun_neg
    · exact fun x _ => hq0 (-x)
    · simpa only [Function.comp_def, neg_neg] using (hbot.comp tendsto_neg_atTop_atBot).neg
  have hqLeft : IntegrableOn q (Iic (0 : ℝ)) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    apply ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).1
    change IntegrableOn (fun x => q (-x)) ((fun x : ℝ => -x) ⁻¹' Iio 0)
    have hpre : (fun x : ℝ => -x) ⁻¹' Iio 0 = Ioi 0 := by
      ext x
      change -x < 0 ↔ 0 < x
      exact neg_lt_zero
    rwa [hpre]
  have hqInt : Integrable q := by
    simpa only [Iic_union_Ioi, integrableOn_univ] using hqLeft.union hqRight
  have hSq : Integrable (fun x => (s * k x) ^ 2) := by
    have hEq (x : ℝ) : (s * k x) ^ 2 = (s / κ) * q x := by
      dsimp only [q]
      field_simp [hκ.ne']
    exact (hqInt.const_mul (s / κ)).congr (ae_of_all _ fun x => (hEq x).symm)
  rw [hv]
  exact ⟨(memLp_two_iff_integrable_sq (continuous_const.mul hkc).aestronglyMeasurable).2 hSq,
    continuous_const.mul hkc, fun x => mul_pos hs (hkp x)⟩

private lemma lineLp_sq {F : LineL2} {f : ℝ → ℝ} (h : (F : ℝ → ℝ) =ᵐ[volume] f) :
    ‖F‖ ^ 2 = ∫ x, f x ^ 2 :=
  (Lp.norm_sq_eq_integral_sq F).trans
    (integral_congr_ae (h.mono fun x hx => congrArg (· ^ 2) hx))

private lemma lineLp_inner {F G : LineL2} {f g : ℝ → ℝ}
    (hf : (F : ℝ → ℝ) =ᵐ[volume] f) (hg : (G : ℝ → ℝ) =ᵐ[volume] g) :
    ⟪F, G⟫_ℝ = ∫ x, f x * g x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x hfx hgx
  rw [hfx, hgx]
  exact mul_comm _ _

private lemma lineLp_bounded_product_mem (b : ℝ → ℝ) (M : ℝ)
    (hb : Continuous b) (hM : ∀ x, |b x| ≤ M) (F : LineL2) :
    MemLp (fun x => b x * F x) 2 (volume : Measure ℝ) := by
  refine (Lp.memLp F).of_le_mul (c := M)
    (hb.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F)) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (b x)]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

private noncomputable def lineLp_bounded_product_linear
    (b : ℝ → ℝ) (M : ℝ) (hb : Continuous b) (hM : ∀ x, |b x| ≤ M) :
    LineL2 →ₗ[ℝ] LineL2 where
  toFun F := (lineLp_bounded_product_mem b M hb hM F).toLp _
  map_add' F G := by
    apply Lp.ext
    filter_upwards [(lineLp_bounded_product_mem b M hb hM (F + G)).coeFn_toLp,
      (lineLp_bounded_product_mem b M hb hM F).coeFn_toLp,
      (lineLp_bounded_product_mem b M hb hM G).coeFn_toLp,
      Lp.coeFn_add F G,
      Lp.coeFn_add ((lineLp_bounded_product_mem b M hb hM F).toLp _)
        ((lineLp_bounded_product_mem b M hb hM G).toLp _)] with x hFG hF hG hadd hsum
    change ((lineLp_bounded_product_mem b M hb hM (F + G)).toLp _) x =
      (((lineLp_bounded_product_mem b M hb hM F).toLp _) +
        ((lineLp_bounded_product_mem b M hb hM G).toLp _)) x
    rw [hFG, hsum, hadd]
    simp only [Pi.add_apply]
    rw [hF, hG, mul_add]
  map_smul' r F := by
    apply Lp.ext
    filter_upwards [(lineLp_bounded_product_mem b M hb hM (r • F)).coeFn_toLp,
      (lineLp_bounded_product_mem b M hb hM F).coeFn_toLp,
      Lp.coeFn_smul r F,
      Lp.coeFn_smul r ((lineLp_bounded_product_mem b M hb hM F).toLp _)] with x hrF hF h₁ h₂
    change ((lineLp_bounded_product_mem b M hb hM (r • F)).toLp _) x =
      (r • ((lineLp_bounded_product_mem b M hb hM F).toLp _)) x
    rw [hrF, h₂, h₁]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hF]
    ring

private noncomputable def lineLp_bounded_product
    (b : ℝ → ℝ) (M : ℝ) (hb : Continuous b) (hM : ∀ x, |b x| ≤ M) :
    LineL2 →L[ℝ] LineL2 :=
  (lineLp_bounded_product_linear b M hb hM).mkContinuous M fun F => by
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    let Mb := lineLp_bounded_product_linear b M hb hM
    have hA : (Mb F : ℝ → ℝ) =ᵐ[volume] fun x => b x * F x :=
      (lineLp_bounded_product_mem b M hb hM F).coeFn_toLp
    have hB : Integrable (fun x => (b x * F x) ^ 2) :=
      (memLp_two_iff_integrable_sq
        (hb.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F))).1
          (lineLp_bounded_product_mem b M hb hM F)
    have hF : Integrable (fun x => F x ^ 2) :=
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)
    change ‖Mb F‖ ≤ M * ‖F‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))).mp
    rw [lineLp_sq hA, mul_pow, Lp.norm_sq_eq_integral_sq, ← integral_const_mul]
    refine integral_mono_ae hB (hF.const_mul _) (ae_of_all _ fun x => ?_)
    change (b x * F x) ^ 2 ≤ M ^ 2 * (F x) ^ 2
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM0).mpr (hM x)

private lemma lineLp_square_form_ae (b : ℝ → ℝ) (α M : ℝ)
    (hb : Continuous b) (hM : ∀ x, |b x| ≤ M) (F D : LineL2)
    {f d : ℝ → ℝ} (hf : (F : ℝ → ℝ) =ᵐ[volume] f) (hd : (D : ℝ → ℝ) =ᵐ[volume] d) :
    ((α • D + lineLp_bounded_product b M hb hM F : LineL2) : ℝ → ℝ) =ᵐ[volume]
      fun x => α * d x + b x * f x := by
  have hB : (lineLp_bounded_product b M hb hM F : ℝ → ℝ)
      =ᵐ[volume] fun x => b x * F x := (lineLp_bounded_product_mem b M hb hM F).coeFn_toLp
  filter_upwards [hf, hd, hB, Lp.coeFn_smul α D,
    Lp.coeFn_add (α • D) (lineLp_bounded_product b M hb hM F)] with x hx hx' hbx hsc had
  rw [had]
  simp only [Pi.add_apply]
  rw [hsc, hbx]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hx, hx']

private noncomputable def modeBump : ContDiffBump (0 : ℝ) :=
  { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

private lemma compact_continuous_mem_lineLp {f : ℝ → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) : MemLp f 2 (volume : Measure ℝ) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
    ((hf.pow 2).integrable_of_hasCompactSupport (by
      simp only [pow_two]
      change HasCompactSupport (f * f)
      exact hs.mul_right (f' := f)))

private lemma compact_coercivity_lineLp
    (θ : ℝ → ℝ) (α κ c : ℝ) (hα : 0 < α) (hκ : 0 < κ)
    (hθ : θ = fun x => 2 * Real.arctan (Real.exp (κ / α * (x - c))))
    (b : ℝ → ℝ) (hbEq : b = fun x => -κ * Real.cos (θ x))
    (hb : Continuous b) (hM : ∀ x, |b x| ≤ κ)
    (T F D : LineL2) (f d : ℝ → ℝ) (hT : (T : ℝ → ℝ) =ᵐ[volume] deriv θ)
    (hf : (F : ℝ → ℝ) =ᵐ[volume] f) (hd : (D : ℝ → ℝ) =ᵐ[volume] d)
    (hder : ∀ x, HasDerivAt f (d x) x) (hdc : Continuous d) (hs : HasCompactSupport f)
    (horth : ⟪F, T⟫_ℝ = 0) :
    κ ^ 2 * ‖F‖ ^ 2 ≤ ‖α • D + lineLp_bounded_product b κ hb hM F‖ ^ 2 := by
  rw [lineLp_inner hf hT] at horth
  rw [lineLp_sq hf, lineLp_sq (lineLp_square_form_ae b α κ hb hM F D hf hd)]
  simpa only [hbEq, neg_mul, ← sub_eq_add_neg] using
    blochWall_coercive_orthogonal_compact θ f d α κ c hα hκ hθ hder hdc hs horth

private def OrthogonalCompactApprox (θ η d : ℝ → ℝ) (α κ : ℝ) : Prop :=
  let A := fun (f v : ℝ → ℝ) (x : ℝ) => α * v x - κ * Real.cos (θ x) * f x
  MemLp (A η d) 2 (volume : Measure ℝ) ∧
    ∃ f v : ℕ → ℝ → ℝ,
      (∀ n, HasCompactSupport (f n) ∧ Continuous (v n) ∧
        (∀ x, HasDerivAt (f n) (v n x) x) ∧
        (∫ x, f n x * deriv θ x) = 0) ∧
      Tendsto (fun n => ∫ x, f n x ^ 2) atTop (𝓝 (∫ x, η x ^ 2)) ∧
      Tendsto (fun n => ∫ x, (A (f n) (v n) x - A η d x) ^ 2) atTop (𝓝 0)

private lemma orthogonal_lineLp_gap_and_approx
    (θ : ℝ → ℝ) (α κ c : ℝ) (hα : 0 < α) (hκ : 0 < κ)
    (hθ : θ = fun x => 2 * Real.arctan (Real.exp (κ / α * (x - c))))
    (b : ℝ → ℝ) (hbEq : b = fun x => -κ * Real.cos (θ x))
    (hb : Continuous b) (hM : ∀ x, |b x| ≤ κ)
    (T F D : LineL2) (hT : (T : ℝ → ℝ) =ᵐ[volume] deriv θ)
    (hTc : Continuous (deriv θ)) (hTp : ∀ x, 0 < deriv θ x)
    (Fₙ Dₙ : ℕ → LineL2) (fₙ dₙ : ℕ → ℝ → ℝ)
    (hf : ∀ n, (Fₙ n : ℝ → ℝ) =ᵐ[volume] fₙ n)
    (hd : ∀ n, (Dₙ n : ℝ → ℝ) =ᵐ[volume] dₙ n)
    (hder : ∀ n x, HasDerivAt (fₙ n) (dₙ n x) x)
    (hdc : ∀ n, Continuous (dₙ n)) (hcs : ∀ n, HasCompactSupport (fₙ n))
    (hFlim : Tendsto Fₙ atTop (𝓝 F)) (hDlim : Tendsto Dₙ atTop (𝓝 D))
    (hOrth : ⟪F, T⟫_ℝ = 0)
    (η d : ℝ → ℝ) (hBase : (F : ℝ → ℝ) =ᵐ[volume] η)
    (hDeriv : (D : ℝ → ℝ) =ᵐ[volume] d) :
    (κ ^ 2 * ‖F‖ ^ 2 ≤ ‖α • D + lineLp_bounded_product b κ hb hM F‖ ^ 2) ∧
      OrthogonalCompactApprox θ η d α κ := by
  let ζ : ℝ → ℝ := modeBump
  let ζ' := deriv ζ
  have hζsmooth : ContDiff ℝ 1 ζ := modeBump.contDiff
  have hζc : Continuous ζ := hζsmooth.continuous
  have hζcs : HasCompactSupport ζ := modeBump.hasCompactSupport
  have hζ'c : Continuous ζ' := hζsmooth.continuous_deriv_one
  have hζ'cs : HasCompactSupport ζ' := hζcs.deriv
  have hζD (x : ℝ) : HasDerivAt ζ (ζ' x) x :=
    (hζsmooth.differentiable one_ne_zero x).hasDerivAt
  let Z : LineL2 := (compact_continuous_mem_lineLp hζc hζcs).toLp ζ
  let Z' : LineL2 := (compact_continuous_mem_lineLp hζ'c hζ'cs).toLp ζ'
  have hZ : (Z : ℝ → ℝ) =ᵐ[volume] ζ := MemLp.coeFn_toLp _
  have hZ' : (Z' : ℝ → ℝ) =ᵐ[volume] ζ' := MemLp.coeFn_toLp _
  have hOverlap : 0 < ⟪Z, T⟫_ℝ := by
    rw [lineLp_inner hZ hT]
    have hc : Continuous (fun x => ζ x * deriv θ x) := hζc.mul hTc
    have hs : HasCompactSupport (fun x => ζ x * deriv θ x) := hζcs.mul_right
    have hval : ζ 0 = 1 := modeBump.one_of_mem_closedBall (Metric.mem_closedBall_self
      modeBump.rIn_pos.le)
    exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs
      (fun x => mul_nonneg (modeBump.nonneg' x) (hTp x).le)
      (show ζ 0 * deriv θ 0 ≠ 0 from by rw [hval, one_mul]; exact (hTp 0).ne')
  let δ (n : ℕ) := ⟪Fₙ n, T⟫_ℝ / ⟪Z, T⟫_ℝ
  let G (n : ℕ) := Fₙ n - δ n • Z
  let W (n : ℕ) := Dₙ n - δ n • Z'
  let g (n : ℕ) (x : ℝ) := fₙ n x - δ n * ζ x
  let w (n : ℕ) (x : ℝ) := dₙ n x - δ n * ζ' x
  have hG (n : ℕ) : (G n : ℝ → ℝ) =ᵐ[volume] g n := by
    refine (Lp.coeFn_sub (Fₙ n) (δ n • Z)).trans ?_
    filter_upwards [hf n, hZ, Lp.coeFn_smul (δ n) Z] with x hfx hzx hsx
    change Fₙ n x - (δ n • Z) x = fₙ n x - δ n * ζ x
    rw [hfx, hsx, Pi.smul_apply, hzx, smul_eq_mul]
  have hW (n : ℕ) : (W n : ℝ → ℝ) =ᵐ[volume] w n := by
    refine (Lp.coeFn_sub (Dₙ n) (δ n • Z')).trans ?_
    filter_upwards [hd n, hZ', Lp.coeFn_smul (δ n) Z'] with x hdx hzx hsx
    change Dₙ n x - (δ n • Z') x = dₙ n x - δ n * ζ' x
    rw [hdx, hsx, Pi.smul_apply, hzx, smul_eq_mul]
  have hGorth (n : ℕ) : ⟪G n, T⟫_ℝ = 0 := by
    dsimp only [G, δ]
    rw [inner_sub_left, real_inner_smul_left]
    field_simp [hOverlap.ne']
    simp
  have hgder (n : ℕ) (x : ℝ) : HasDerivAt (g n) (w n x) x :=
    (hder n x).sub ((hζD x).const_mul (δ n))
  have hwc (n : ℕ) : Continuous (w n) := (hdc n).sub (hζ'c.const_mul _)
  have hgcs (n : ℕ) : HasCompactSupport (g n) := by
    change HasCompactSupport (fₙ n - (fun _ => δ n) * ζ)
    exact (hcs n).sub (hζcs.mul_left (f := fun _ => δ n))
  have hgap (n : ℕ) :
      κ ^ 2 * ‖G n‖ ^ 2 ≤ ‖α • W n + lineLp_bounded_product b κ hb hM (G n)‖ ^ 2 :=
    compact_coercivity_lineLp θ α κ c hα hκ hθ b hbEq hb hM T (G n) (W n)
      (g n) (w n) hT (hG n) (hW n) (hgder n) (hwc n) (hgcs n) (hGorth n)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h : Tendsto (fun n => ⟪Fₙ n, T⟫_ℝ) atTop (𝓝 ⟪F, T⟫_ℝ) :=
      hFlim.inner (tendsto_const_nhds (x := T))
    simpa only [δ, hOrth, zero_div] using h.div_const ⟪Z, T⟫_ℝ
  have hGlim : Tendsto G atTop (𝓝 F) := by
    simpa only [G, zero_smul, sub_zero] using hFlim.sub (hδ.smul_const Z)
  have hWlim : Tendsto W atTop (𝓝 D) := by
    simpa only [W, zero_smul, sub_zero] using hDlim.sub (hδ.smul_const Z')
  have hAlim : Tendsto (fun n => α • W n + lineLp_bounded_product b κ hb hM (G n))
      atTop (𝓝 (α • D + lineLp_bounded_product b κ hb hM F)) :=
    (hWlim.const_smul α).add (((lineLp_bounded_product b κ hb hM).continuous.tendsto F).comp hGlim)
  refine ⟨le_of_tendsto_of_tendsto (hGlim.norm.pow 2 |>.const_mul _) (hAlim.norm.pow 2)
    (Eventually.of_forall hgap), ?_⟩
  let A (f v : ℝ → ℝ) (x : ℝ) := α * v x - κ * Real.cos (θ x) * f x
  let P (n : ℕ) := α • W n + lineLp_bounded_product b κ hb hM (G n)
  let P₀ := α • D + lineLp_bounded_product b κ hb hM F
  change Tendsto P atTop (𝓝 P₀) at hAlim
  have hsign (f v : ℝ → ℝ) : (fun x => α * v x + b x * f x) = A f v := by
    funext x
    change α * v x + b x * f x = α * v x - κ * Real.cos (θ x) * f x
    rw [hbEq]
    ring
  have hP (n : ℕ) : (P n : ℝ → ℝ) =ᵐ[volume] A (g n) (w n) := by
    rw [← hsign (g n) (w n)]
    exact lineLp_square_form_ae b α κ hb hM (G n) (W n) (hG n) (hW n)
  have hP₀ : (P₀ : ℝ → ℝ) =ᵐ[volume] A η d := by
    rw [← hsign η d]
    exact lineLp_square_form_ae b α κ hb hM F D hBase hDeriv
  have hMem : MemLp (A η d) 2 (volume : Measure ℝ) :=
    (memLp_congr_ae hP₀).mp (Lp.memLp P₀)
  refine ⟨hMem, g, w, ?_, ?_, ?_⟩
  · intro n
    exact ⟨hgcs n, hwc n, hgder n, (lineLp_inner (hG n) hT).symm.trans (hGorth n)⟩
  · have hMass := hGlim.norm.pow 2
    rw [lineLp_sq hBase] at hMass
    exact hMass.congr fun n => lineLp_sq (hG n)
  · have hDiff : Tendsto (fun n => ‖P n - P₀‖ ^ 2) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (hAlim.sub (tendsto_const_nhds (x := P₀))).norm.pow 2
    refine hDiff.congr fun n => ?_
    exact lineLp_sq ((Lp.coeFn_sub (P n) P₀).trans ((hP n).sub hP₀))

private lemma wall_native_gap_and_approx (U : H1Space 1) (α κ c : ℝ)
    (hα : 0 < α) (hκ : 0 < κ) :
    let axis := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
    let η := fun x : ℝ => (wkpBaseCoordinateCLM U) (axis x)
    let d := fun x : ℝ => (wkpCoordinateCLM (singleDerivIndex (n := 1) 0) U) (axis x)
    let θ := fun x : ℝ => 2 * Real.arctan (Real.exp (κ / α * (x - c)))
    (∫ x, η x * deriv θ x = 0) →
      (κ ^ 2 * (∫ x, η x ^ 2) ≤ ∫ x, (α * d x - κ * Real.cos (θ x) * η x) ^ 2) ∧
      OrthogonalCompactApprox θ η d α κ := by
  intro axis η d θ hOrth
  let b (x : ℝ) := -κ * Real.cos (θ x)
  let F := wallBase U
  let D := wallDerivative U
  obtain ⟨hTmem, hTc, hTp⟩ := wallMode_data α κ c hα hκ
  let T : LineL2 := hTmem.toLp (deriv θ)
  have hT : (T : ℝ → ℝ) =ᵐ[volume] deriv θ := MemLp.coeFn_toLp hTmem
  have hBase : (F : ℝ → ℝ) =ᵐ[volume] η := wallPullback_ae _
  have hDeriv : (D : ℝ → ℝ) =ᵐ[volume] d := wallPullback_ae _
  have hOrthLp : ⟪F, T⟫_ℝ = 0 := (lineLp_inner hBase hT).trans hOrth
  have hθc : Continuous θ := by
    dsimp only [θ]
    fun_prop
  have hb : Continuous b := (Real.continuous_cos.comp hθc).const_mul _
  have hM (x : ℝ) : |b x| ≤ κ := by
    dsimp only [b]
    rw [abs_mul, abs_neg, abs_of_pos hκ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (θ x)) hκ.le
  obtain ⟨φ, hsmooth, hcs, hlim⟩ :=
    globalApproximation_WkpSpace (n := 1) (p := (2 : ℝ≥0∞))
      (Approximation.standardMollifier 1) (by norm_num) 1 U
  let Uₙ (n : ℕ) : H1Space 1 := mkWkpSpaceOnOfContDiff (f := φ n) (hsmooth n) (hcs n)
  let fₙ (n : ℕ) := φ n ∘ wallAxis
  let dₙ (n : ℕ) := deriv (fₙ n)
  have hULim : Tendsto Uₙ atTop (𝓝 U) := (tendsto_iff_norm_sub_tendsto_zero).2 hlim
  have hFₙlim : Tendsto (fun n => wallBase (Uₙ n)) atTop (𝓝 F) :=
    (continuous_wallBase.tendsto U).comp hULim
  have hDₙlim : Tendsto (fun n => wallDerivative (Uₙ n)) atTop (𝓝 D) :=
    (continuous_wallDerivative.tendsto U).comp hULim
  have hcoord (n : ℕ) :
      ((wallBase (Uₙ n) : ℝ → ℝ) =ᵐ[volume] fₙ n) ∧
        ((wallDerivative (Uₙ n) : ℝ → ℝ) =ᵐ[volume] dₙ n) :=
    native_test_coordinates (φ n) (hsmooth n) (hcs n)
  have hfₙ (n : ℕ) : ContDiff ℝ 1 (fₙ n) :=
    ((hsmooth n).of_le (by simp)).comp wallAxis.contDiff
  have hdₙ (n : ℕ) (x : ℝ) : HasDerivAt (fₙ n) (dₙ n x) x :=
    ((hfₙ n).differentiable one_ne_zero x).hasDerivAt
  have hdc (n : ℕ) : Continuous (dₙ n) := (hfₙ n).continuous_deriv_one
  have hfcs (n : ℕ) : HasCompactSupport (fₙ n) :=
    (hcs n).comp_homeomorph wallAxis.toHomeomorph
  obtain ⟨hgap, hApprox⟩ := orthogonal_lineLp_gap_and_approx θ α κ c hα hκ rfl b rfl hb hM
    T F D hT hTc hTp (fun n => wallBase (Uₙ n)) (fun n => wallDerivative (Uₙ n)) fₙ dₙ
    (fun n => (hcoord n).1) (fun n => (hcoord n).2) hdₙ hdc hfcs hFₙlim hDₙlim hOrthLp
    η d hBase hDeriv
  refine ⟨?_, hApprox⟩
  rw [lineLp_sq hBase, lineLp_sq (lineLp_square_form_ae b α κ hb hM F D hBase hDeriv)] at hgap
  simpa only [b, neg_mul, ← sub_eq_add_neg] using hgap

/-- The actual weak derivative on global real H¹ obeys Bloch-wall coercivity modulo translation. -/
theorem blochWall_coercive_orthogonal_H1 (U : H1Space 1) (α κ c : ℝ)
    (hα : 0 < α) (hκ : 0 < κ) :
    let axis := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
    let η := fun x : ℝ => (wkpBaseCoordinateCLM U) (axis x)
    let d := fun x : ℝ => (wkpCoordinateCLM (singleDerivIndex (n := 1) 0) U) (axis x)
    let θ := fun x : ℝ => 2 * Real.arctan (Real.exp (κ / α * (x - c)))
    (∫ x, η x * deriv θ x = 0) →
      κ ^ 2 * (∫ x, η x ^ 2) ≤ ∫ x, (α * d x - κ * Real.cos (θ x) * η x) ^ 2 := by
  intro axis η d θ hOrth
  exact (wall_native_gap_and_approx U α κ c hα hκ hOrth).1

/-- Compact C¹ approximants preserve exact wall orthogonality and converge in the quadratic form. -/
theorem blochWall_H1_orthogonal_compact_approx (U : H1Space 1) (α κ c : ℝ)
    (hα : 0 < α) (hκ : 0 < κ) :
    let axis := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
    let η := fun x : ℝ => (wkpBaseCoordinateCLM U) (axis x)
    let d := fun x : ℝ => (wkpCoordinateCLM (singleDerivIndex (n := 1) 0) U) (axis x)
    let θ := fun x : ℝ => 2 * Real.arctan (Real.exp (κ / α * (x - c)))
    let A := fun (f v : ℝ → ℝ) (x : ℝ) => α * v x - κ * Real.cos (θ x) * f x
    (∫ x, η x * deriv θ x = 0) →
      MemLp (A η d) 2 (volume : Measure ℝ) ∧
        ∃ f v : ℕ → ℝ → ℝ,
          (∀ n, HasCompactSupport (f n) ∧ Continuous (v n) ∧
            (∀ x, HasDerivAt (f n) (v n x) x) ∧
            (∫ x, f n x * deriv θ x) = 0) ∧
          Tendsto (fun n => ∫ x, f n x ^ 2) atTop (𝓝 (∫ x, η x ^ 2)) ∧
          Tendsto (fun n => ∫ x, (A (f n) (v n) x - A η d x) ^ 2) atTop (𝓝 0) := by
  intro axis η d θ A hOrth
  exact (wall_native_gap_and_approx U α κ c hα hκ hOrth).2

end Coelestis.MaterialsResponse
