import Coelestis.CriticalPhenomena.PlanarXYGinibre

/-!
# CP-22 · Monotonicity under finite ferromagnetic bond additions

Put the weak system on u+v and the strong system on u−v. After the
Haar change of variables the replicated interaction splits into cosine
and sine kernels with coefficients J+K and K−J. Both are nonnegative.
The probe difference is twice a rank-one sine kernel. This gives the
comparison directly, without interchanging differentiation and integration.
-/

set_option autoImplicit false
open MeasureTheory
namespace Coelestis.CriticalPhenomena.Ginibre

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]

/-- Comparison of normalized expectations. The probe need not occur in the energy. -/
theorem xy_bond_comparison (half : ∀ x : G, ∃ u, u + u = x) {ι : Type*} [Fintype ι]
    (c s : ι → G → ℝ) (hc : ∀ i, Continuous (c i)) (hs : ∀ i, Continuous (s i))
    (hplus : ∀ i u v, c i (u+v) = c i u * c i v - s i u * s i v)
    (hminus : ∀ i u v, c i (u-v) = c i u * c i v + s i u * s i v)
    (a b : G → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ u v, a (u-v) - a (u+v) = 2 * (b u * b v))
    (J K : ι → ℝ) (hJ : ∀ i, 0 ≤ J i) (hK : ∀ i, J i ≤ K i) :
    let W := fun (L : ι → ℝ) (x : G) => Real.exp (∑ i, L i * c i x)
    (∫ x, a x * W J x ∂μ) / (∫ x, W J x ∂μ) ≤
      (∫ x, a x * W K x ∂μ) / (∫ x, W K x ∂μ) := by
  let W := fun (L : ι → ℝ) (x : G) => Real.exp (∑ i, L i * c i x)
  have hw (L) : Continuous (W L) := by unfold W; fun_prop
  have hz (L) : 0 < ∫ x, W L x ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero (hw L)
      ((hw L).integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun _ => (Real.exp_pos _).le) (show W L 0 ≠ 0 from (Real.exp_pos _).ne')
  let f := fun z : G × G => W J z.1 * (a z.2 * W K z.2)
  let g := fun z : G × G => (a z.1 * W J z.1) * W K z.2
  have hf : Continuous f := ((hw J).comp continuous_fst).mul ((ha.mul (hw K)).comp continuous_snd)
  have hg : Continuous g := ((ha.mul (hw J)).comp continuous_fst).mul ((hw K).comp continuous_snd)
  let P := fun i : ι ⊕ ι => Sum.elim c s i
  let L : ι ⊕ ι → ℝ := Sum.elim (fun i => J i + K i) (fun i => K i - J i)
  have hP : ∀ i, Continuous (P i) := by
    rintro (i|i)
    · exact hc i
    · exact hs i
  have hL : ∀ i, 0 ≤ L i := by
    rintro (i|i)
    · exact add_nonneg (hJ i) ((hJ i).trans (hK i))
    · exact sub_nonneg.mpr (hK i)
  have hwprod (u v : G) : W J (u+v) * W K (u-v) =
      Real.exp (∑ i, L i * (P i u * P i v)) := by
    unfold W
    rw [← Real.exp_add, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hplus, hminus]
    simp only [L, P, Sum.elim_inl, Sum.elim_inr]
    ring
  have hfg : 0 ≤ ∫ z, f z - g z ∂μ.prod μ := by
    rw [← xy_sum_diff μ half (fun z => f z - g z) (hf.sub hg)]
    have he (z : G × G) :
        f (z.1 + z.2, z.1 - z.2) - g (z.1 + z.2, z.1 - z.2) =
        2 * (Real.exp (∑ i, L i * (P i z.1 * P i z.2)) * (b z.1 * b z.2)) := by
      rw [← hwprod]
      dsimp only [f, g]
      linear_combination W J (z.1+z.2) * W K (z.1-z.2) * hab z.1 z.2
    simp_rw [he]
    rw [integral_const_mul]
    exact mul_nonneg (by norm_num) (xy_exp_kernel μ P hP L hL b hb)
  rw [integral_sub (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _))] at hfg
  unfold f g at hfg
  rw [integral_prod_mul (W J) (fun x => a x * W K x),
    integral_prod_mul (fun x => a x * W J x) (W K), sub_nonneg, mul_comm (∫ x, W J x ∂μ)] at hfg
  exact (div_le_div_iff₀ (hz J) (hz K)).mpr hfg

end Coelestis.CriticalPhenomena.Ginibre
