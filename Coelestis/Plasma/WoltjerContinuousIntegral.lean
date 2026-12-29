import Coelestis.Plasma.WoltjerIntegralOperator
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# PL-12 · Compactness of a continuous integral kernel

On a finite measure supported almost everywhere on a compact set, a
continuous kernel on the square of the set is uniformly approximated
by interpolating finitely many of its output rows. The approximating
operators have finite-dimensional ranges and the uniform errors
control their operator norms by the Schur bound.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Coelestis.Plasma

private theorem continuous_row_integrable {X E : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) [IsFiniteMeasure μ] {S : Set X}
    (hSupport : ∀ᵐ x ∂μ, x ∈ S)
    {K : X × X → E →L[ℝ] E} (hK : Continuous K) (B : ℝ)
    (hBound : ∀ p ∈ S ×ˢ S, ‖K p‖ ≤ B)
    (f : Lp E 2 μ) {x : X} (hx : x ∈ S) : Integrable (fun y => K (x, y) (f y)) μ := by
  refine (((Lp.memLp f).integrable (by norm_num)).norm.const_mul B).mono' ?_ ?_
  · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      (hK.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.aestronglyMeasurable
      (Lp.aestronglyMeasurable f)
  · filter_upwards [hSupport] with y hy
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hBound (x, y) ⟨hx, hy⟩) (norm_nonneg _))

/-- A continuous integral realization on a compactly supported finite measure
is compact on vector-valued (L^2) when the value space is finite-dimensional. -/
theorem woltjer_continuous_integral_operator_compact {X E : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (μ : Measure X) [IsFiniteMeasure μ] (S : Set X) (hS : IsCompact S)
    (hSupport : ∀ᵐ x ∂μ, x ∈ S)
    (K : X × X → E →L[ℝ] E) (hK : Continuous K)
    (T : Lp E 2 μ →L[ℝ] Lp E 2 μ)
    (hRealizes : ∀ f : Lp E 2 μ, (T f : X → E) =ᵐ[μ]
      fun x => ∫ y, K (x, y) (f y) ∂μ) :
    IsCompactOperator T := by
  classical
  let compactOperators : Set (Lp E 2 μ →L[ℝ] Lp E 2 μ) := {A | IsCompactOperator A}
  have hClosed : IsClosed compactOperators := isClosed_setOfPred_isCompactOperator
  apply hClosed.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  let mass := μ.real univ
  have hMass : 0 ≤ mass := ENNReal.toReal_nonneg
  let δ := ε / (mass + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  let M := (δ * mass).toNNReal
  have hM : (M : ℝ) = δ * mass := Real.coe_toNNReal _ (mul_nonneg hδ.le hMass)
  have hMlt : (M : ℝ) < ε := by
    rw [hM]
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨η, hη, hUniform⟩ := Metric.uniformContinuousOn_iff.mp
    ((hS.prod hS).uniformContinuousOn_of_continuous hK.continuousOn) δ hδ
  obtain ⟨s, hsS, hsFin, hCover⟩ := hS.finite_cover_balls hη
  let I := ↥s
  letI : Fintype I := hsFin.fintype
  let raw (i : I) (x : X) := max 0 (η - dist x (i : X))
  let denom (x : X) := ∑ i, raw i x
  let weight (i : I) (x : X) := raw i x / denom x
  have hRaw (i : I) (x : X) : 0 ≤ raw i x := le_max_left _ _
  have hDenom (x : X) : 0 ≤ denom x := Finset.sum_nonneg fun i _ => hRaw i x
  have hRawLe (i : I) (x : X) : raw i x ≤ denom x :=
    Finset.single_le_sum (fun j _ => hRaw j x) (Finset.mem_univ i)
  have hWeight (i : I) (x : X) : 0 ≤ weight i x := div_nonneg (hRaw i x) (hDenom x)
  have hWeightLe (i : I) (x : X) : weight i x ≤ 1 := by
    rcases eq_or_lt_of_le (hDenom x) with h0 | hpos
    · simp [weight, ← h0]
    · exact (div_le_one hpos).mpr (hRawLe i x)
  have hRawCont (i : I) : Continuous (raw i) :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hWeightMeas (i : I) : Measurable (weight i) :=
    (hRawCont i).measurable.div
      (continuous_finsetSum _ (fun j _ => hRawCont j)).measurable
  have hSum (x : X) (hx : x ∈ S) : ∑ i, weight i x = 1 := by
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hCover hx)
    let i : I := ⟨a, ha⟩
    have hPos : 0 < raw i x := lt_of_lt_of_le
      (sub_pos.mpr (mem_ball.mp hxa)) (le_max_right _ _)
    have hDenomPos := hPos.trans_le (hRawLe i x)
    simp only [weight]
    rw [← Finset.sum_div]
    exact div_self hDenomPos.ne'
  let P (p : X × X) := ∑ i : I, weight i p.1 • K ((i : X), p.2)
  have hP : StronglyMeasurable P := by
    apply Finset.stronglyMeasurable_fun_sum
    intro i _
    exact ((hWeightMeas i).comp measurable_fst).stronglyMeasurable.smul
      (hK.comp (continuous_const.prodMk continuous_snd)).stronglyMeasurable
  have hApprox (x y : X) (hx : x ∈ S) (hy : y ∈ S) : ‖K (x, y) - P (x, y)‖ ≤ δ := by
    have hWeighted (i : I) :
        ‖weight i x • (K (x, y) - K ((i : X), y))‖ ≤ weight i x * δ := by
      rw [norm_smul, Real.norm_of_nonneg (hWeight i x)]
      by_cases hClose : dist x (i : X) < η
      · apply mul_le_mul_of_nonneg_left _ (hWeight i x)
        have hd := hUniform (x, y) ⟨hx, hy⟩ ((i : X), y) ⟨hsS i.property, hy⟩
          (by simpa only [dist_prod_same_right] using hClose)
        exact le_of_lt (by simpa only [dist_eq_norm] using hd)
      · have hZero : weight i x = 0 := by
          simp [weight, raw, max_eq_left (sub_nonpos.mpr (not_lt.mp hClose))]
        simp [hZero]
    have hSplit : K (x, y) - P (x, y) =
        ∑ i : I, weight i x • (K (x, y) - K ((i : X), y)) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hSum x hx, one_smul, P]
    rw [hSplit]
    calc
      _ ≤ ∑ i : I, ‖weight i x • (K (x, y) - K ((i : X), y))‖ := norm_sum_le _ _
      _ ≤ ∑ i : I, weight i x * δ := Finset.sum_le_sum fun i _ => hWeighted i
      _ = δ := by rw [← Finset.sum_mul, hSum x hx, one_mul]
  let error := (S ×ˢ S).indicator (K - P)
  have hError : StronglyMeasurable error :=
    (hK.stronglyMeasurable.sub hP).indicator (hS.isClosed.measurableSet.prod hS.isClosed.measurableSet)
  have hErrorNorm (p : X × X) (v : E) : ‖error p v‖ₑ ≤ ENNReal.ofReal δ * ‖v‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hδ.le]
    apply ENNReal.ofReal_le_ofReal
    by_cases hp : p ∈ S ×ˢ S
    · rw [show error p = K p - P p by simp [error, hp]]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hApprox p.1 p.2 hp.1 hp.2) (norm_nonneg _))
    · simp [error, hp, mul_nonneg hδ.le (norm_nonneg _)]
  have hConst : (∫⁻ _ : X, ENNReal.ofReal δ ∂μ) ≤ (M : ℝ≥0∞) := by
    rw [lintegral_const, ← ENNReal.ofReal_coe_nnreal, hM, ENNReal.ofReal_mul hδ.le]
    simp [mass, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ univ)]
  obtain ⟨D, hD, hAction⟩ := woltjer_schur_integral_operator μ error hError
    (fun _ => ENNReal.ofReal δ) measurable_const M hErrorNorm
    (Eventually.of_forall fun _ => hConst) (Eventually.of_forall fun _ => hConst)
  refine ⟨T - D, ?_, by simpa only [dist_eq_norm, sub_sub_cancel] using hD.trans_lt hMlt⟩
  let F (v : I → E) (x : X) := ∑ i : I, weight i x • v i
  have hMem (v : I → E) : MemLp (F v) 2 μ := by
    have hFMeas : StronglyMeasurable (F v) :=
      Finset.stronglyMeasurable_fun_sum _ fun i _ =>
        (hWeightMeas i).stronglyMeasurable.smul stronglyMeasurable_const
    refine MemLp.of_bound hFMeas.aestronglyMeasurable (∑ i, ‖v i‖)
      (Eventually.of_forall fun x => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_smul, Real.norm_of_nonneg (hWeight i x)]
      exact (mul_le_mul_of_nonneg_right (hWeightLe i x) (norm_nonneg _)).trans_eq (one_mul _))
  let J (v : I → E) := (hMem v).toLp (F v)
  have hJ (v : I → E) : (J v : X → E) =ᵐ[μ] F v := (hMem v).coeFn_toLp
  let Jₗ : (I → E) →ₗ[ℝ] Lp E 2 μ := {
    toFun := J
    map_add' := fun u v => Lp.ext (by
      filter_upwards [hJ (u + v), hJ u, hJ v, Lp.coeFn_add (J u) (J v)] with x huv hu hv hAdd
      rw [huv, hAdd, Pi.add_apply, hu, hv]
      simp only [F, Pi.add_apply, smul_add, Finset.sum_add_distrib])
    map_smul' := fun c v => Lp.ext (by
      change (J (c • v) : X → E) =ᵐ[μ] (c • J v : Lp E 2 μ)
      filter_upwards [hJ (c • v), hJ v, Lp.coeFn_smul c (J v)] with x hcv hv hSmul
      rw [hcv, hSmul, Pi.smul_apply, hv]
      simp only [F, Pi.smul_apply, Finset.smul_sum, smul_comm (weight _ _) c]) }
  obtain ⟨B, hBound⟩ := (hS.prod hS).exists_bound_of_continuousOn hK.continuousOn
  have hRow (f : Lp E 2 μ) {x : X} (hx : x ∈ S) : Integrable (fun y => K (x, y) (f y)) μ :=
    continuous_row_integrable μ hSupport hK B hBound f hx
  have hRange (f : Lp E 2 μ) : (T - D) f ∈ Jₗ.range := by
    let v (i : I) := ∫ y, K ((i : X), y) (f y) ∂μ
    refine ⟨v, Lp.ext ?_⟩
    filter_upwards [hJ v, hRealizes f, (hAction f).1, (hAction f).2,
      Lp.coeFn_sub (T f) (D f), hSupport] with x hv ht hDi hd hSub hx
    change J v x = (T f - D f : Lp E 2 μ) x
    rw [hv, hSub, Pi.sub_apply, ht, hd, ← integral_sub (hRow f hx) hDi]
    calc
      F v x = ∫ y, ∑ i : I, weight i x • K ((i : X), y) (f y) ∂μ := by
        calc
          F v x = ∑ i : I, ∫ y, weight i x • K ((i : X), y) (f y) ∂μ := by
            simp only [F, v, integral_smul]
          _ = _ := (integral_finsetSum Finset.univ
            (fun i _ => (hRow f (hsS i.property)).smul (weight i x))).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hSupport] with y hy
        simp [error, hx, hy, P, ContinuousLinearMap.sum_apply]
  letI : LocallyCompactSpace Jₗ.range := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ _
  let R := (T - D).codRestrict Jₗ.range hRange
  exact (isCompactOperator_of_locallyCompactSpace_dom R).clm_comp Jₗ.range.subtypeL

/-- A continuous reciprocal kernel on a compactly supported finite measure
gives a symmetric (L^2) realization. -/
theorem woltjer_continuous_integral_operator_symmetric {X E : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsFiniteMeasure μ] (S : Set X) (hS : IsCompact S)
    (hSupport : ∀ᵐ x ∂μ, x ∈ S)
    (K : X × X → E →L[ℝ] E) (hK : Continuous K)
    (hRecip : ∀ x y u v, ⟪K (x, y) u, v⟫ = ⟪u, K (y, x) v⟫)
    (T : Lp E 2 μ →L[ℝ] Lp E 2 μ)
    (hRealizes : ∀ f : Lp E 2 μ, (T f : X → E) =ᵐ[μ]
      fun x => ∫ y, K (x, y) (f y) ∂μ) :
    ∀ f g, ⟪T f, g⟫ = ⟪f, T g⟫ := by
  intro f g
  obtain ⟨B, hBound⟩ := (hS.prod hS).exists_bound_of_continuousOn hK.continuousOn
  let G (p : X × X) := ⟪K p (f p.2), g p.1⟫
  have hEval : AEStronglyMeasurable (fun p : X × X => K p (f p.2)) (μ.prod μ) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      hK.stronglyMeasurable.aestronglyMeasurable (Lp.aestronglyMeasurable f).comp_snd
  have hProd : Integrable G (μ.prod μ) := by
    have hF := ((Lp.memLp f).integrable (by norm_num)).norm
    have hG := ((Lp.memLp g).integrable (by norm_num)).norm
    refine ((hG.mul_prod hF).const_mul B).mono' (hEval.inner (Lp.aestronglyMeasurable g).comp_fst) ?_
    have hSupp := (Measure.ae_prod_mem_iff_ae_ae_mem
      (hS.isClosed.measurableSet.prod hS.isClosed.measurableSet)).2
      (hSupport.mono fun x hx => hSupport.mono fun y hy => mem_prod.mpr ⟨hx, hy⟩)
    filter_upwards [hSupp] with p hp
    calc
      ‖G p‖ ≤ ‖K p (f p.2)‖ * ‖g p.1‖ := norm_inner_le_norm _ _
      _ ≤ (B * ‖f p.2‖) * ‖g p.1‖ := by
        exact mul_le_mul_of_nonneg_right
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hBound p hp) (norm_nonneg _))) (norm_nonneg _)
      _ = B * (‖g p.1‖ * ‖f p.2‖) := by ring
  calc
    ⟪T f, g⟫ = ∫ x, ∫ y, G (x, y) ∂μ ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hRealizes f, hSupport] with x hx hxs
      rw [hx, real_inner_comm, ← integral_inner (continuous_row_integrable μ hSupport hK B hBound f hxs)]
      exact integral_congr_ae (Eventually.of_forall fun y => real_inner_comm _ _)
    _ = ∫ y, ∫ x, G (x, y) ∂μ ∂μ := integral_integral_swap hProd
    _ = ⟪f, T g⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hRealizes g, hSupport] with y hy hys
      rw [hy, ← integral_inner (continuous_row_integrable μ hSupport hK B hBound g hys)]
      exact integral_congr_ae (Eventually.of_forall fun x => hRecip x y (f y) (g x))

end Coelestis.Plasma
