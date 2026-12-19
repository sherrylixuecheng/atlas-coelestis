import Coelestis.Nonequilibrium.CramerSecantTilt
import Coelestis.Nonequilibrium.CramerTiltedMeasure

/-!
# NE-18 · Unnormalized product truncation of the i.i.d. sample

Keep only paths with every observation in the same bounded window.
Pulling the window indicators back to the sample space identifies their
product with the indicator of the joint restriction. Independence then
factors the restricted generating function. The restricted sum is bounded,
and the resulting event in the original law contains its restricted version.
-/

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace Coelestis.Nonequilibrium

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (Y : Ω → ℝ) (hy : Measurable Y) (same : ∀ i, IdentDistrib (X i) Y μ μ)

include hx hi hy same

/-- Joint truncation, not clipping. -/
theorem cramer_restricted_product (N n : ℕ) (t : ℝ) :
    mgf (fun ω => ∑ i : Fin n, X i ω)
      (μ.restrict {ω | ∀ i : Fin n, |X i ω| ≤ N}) t =
      (mgf Y (μ.restrict {ω | |Y ω| ≤ N}) t) ^ n := by
  let B : Set ℝ := {x | |x| ≤ N}
  let A := ⋂ i : Fin n, X i ⁻¹' B
  let g := B.indicator (fun x => Real.exp (t * x))
  have hB : MeasurableSet B := measurableSet_le measurable_id.abs measurable_const
  have hA : MeasurableSet A :=
    MeasurableSet.iInter fun i => hx i hB
  have hg : Measurable g := ((measurable_const.mul measurable_id).exp).indicator hB
  have hrestrict : {ω | ∀ i : Fin n, |X i ω| ≤ N} = A := by
    ext ω
    simp only [A, B, mem_ofPred_eq, mem_iInter, mem_preimage]
  have hindicator (ω : Ω) :
      (∏ i : Fin n, g (X i ω)) =
        A.indicator (fun z => Real.exp (t * ∑ i : Fin n, X i z)) ω := by
    have hpreimage (i : Fin n) :
        g (X i ω) = (X i ⁻¹' B).indicator (fun z => Real.exp (t * X i z)) ω :=
      (indicator_comp_right (X i)).symm
    simp_rw [hpreimage]
    rw [prod_indicator_apply]
    simp [A, Finset.prod_fn, Finset.mul_sum, Real.exp_sum]
  have hsingle (i : Fin n) :
      (∫ ω, g (X i ω) ∂μ) = mgf Y (μ.restrict {ω | |Y ω| ≤ N}) t := by
    calc
      _ = ∫ ω, g (Y ω) ∂μ := ((same i).comp hg).integral_eq
      _ = ∫ ω, (Y ⁻¹' B).indicator (fun z => Real.exp (t * Y z)) ω ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ω => (indicator_comp_right Y).symm)
      _ = _ := integral_indicator (hy hB)
  let iFin : Fin n → ℕ := Fin.val
  have hIndep := hi.precomp (g := iFin) Fin.val_injective
  rw [hrestrict]
  calc
    _ = ∫ ω, A.indicator (fun z => Real.exp (t * ∑ i : Fin n, X i z)) ω ∂μ :=
      (integral_indicator hA).symm
    _ = ∫ ω, ∏ i : Fin n, g (X i ω) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω => (hindicator ω).symm)
    _ = ∏ i : Fin n, ∫ ω, g (X i ω) ∂μ :=
      hIndep.integral_fun_prod_comp (f := fun _ => g)
        (fun i => (hx i).aemeasurable) (fun _ => hg.aestronglyMeasurable)
    _ = _ := by simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The variance correction and the tilt cost are for one fixed
truncation, while the event probability is for the original sample. -/
theorem cramer_restricted_lower (N : ℕ) (hz : μ.restrict {ω | |Y ω| ≤ N} ≠ 0)
    (t δ : ℝ) (hd : 0 < δ) (n : ℕ) (hn : 0 < n) :
    let L := cgf Y (μ.restrict {ω | |Y ω| ≤ N})
    1 - iteratedDeriv 2 L t / ((n : ℝ) * δ^2) ≤
      Real.exp ((n : ℝ) * (t * deriv L t - L t + |t| * δ)) *
        μ.real {ω | |(∑ i : Fin n, X i ω) / (n : ℝ) - deriv L t| < δ} := by
  let S := fun ω => ∑ i : Fin n, X i ω
  let ν := μ.restrict {ω | |Y ω| ≤ N}
  let A := {ω | ∀ i : Fin n, |X i ω| ≤ N}
  let ρ := μ.restrict A
  have hA : MeasurableSet A := by
    have hset : A = ⋂ i : Fin n, {ω | |X i ω| ≤ N} := by
      ext ω
      simp only [A, mem_ofPred_eq, mem_iInter]
    rw [hset]
    exact MeasurableSet.iInter fun i => measurableSet_le (hx i).abs measurable_const
  have hS : Measurable S := Finset.measurable_sum _ fun i _ => hx i
  have hBound : ∀ᵐ ω ∂ρ, |S ω| ≤ (n : ℝ) * N := by
    filter_upwards [ae_restrict_mem hA] with ω hω
    calc
      _ ≤ ∑ i : Fin n, |X i ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (N : ℝ) := Finset.sum_le_sum fun i _ => hω i
      _ = _ := by simp [nsmul_eq_mul]
  have hDomain (u : ℝ) : u ∈ integrableExpSet S ρ := by
    refine Integrable.of_mem_Icc 0 (Real.exp (|u| * ((n : ℝ) * N)))
      ((measurable_const.mul hS).exp.aemeasurable) ?_
    filter_upwards [hBound] with ω hω
    refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
    calc
      _ ≤ |u * S ω| := le_abs_self _
      _ = |u| * |S ω| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hω (abs_nonneg _)
  have hmgf (u : ℝ) : mgf S ρ u = (mgf Y ν u)^n :=
    cramer_restricted_product μ X hx hi Y hy same N n u
  have hmass : 0 < mgf S ρ 0 := by
    rw [hmgf]
    exact pow_pos (mgf_pos' hz (cramer_window_integrable μ Y hy N 0)) _
  let : NeZero ρ := ⟨fun h => by simp [h, mgf] at hmass⟩
  have ht : t ∈ interior (integrableExpSet S ρ) := by
    have hfull : integrableExpSet S ρ = univ := Set.eq_univ_of_forall hDomain
    rw [hfull, interior_univ]
    exact mem_univ t
  have hcg : cgf S ρ = fun u => (n : ℝ) * cgf Y ν u := by
    funext u
    calc
      _ = Real.log ((mgf Y ν u)^n) := congrArg Real.log (hmgf u)
      _ = _ := Real.log_pow _ _
  have hb := cramer_sum_tilt_window ρ S hS t δ ht hd n hn
    (deriv (cgf Y ν) t) (iteratedDeriv 2 (cgf Y ν) t) (cgf Y ν t)
    (by rw [hcg, deriv_const_mul_field])
    (by rw [hcg, iteratedDeriv_const_mul_field]) (congrFun hcg t)
  let W := {ω | |S ω / (n : ℝ) - deriv (cgf Y ν) t| < δ}
  have hW : ρ.real W ≤ μ.real W := by
    change (μ.restrict A).real W ≤ μ.real W
    rw [measureReal_restrict_apply' hA]
    exact measureReal_mono inter_subset_left
  exact hb.trans (mul_le_mul_of_nonneg_left hW (Real.exp_pos _).le)

end Coelestis.Nonequilibrium
