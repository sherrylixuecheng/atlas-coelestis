import Mathlib
import CoelestisStatements.AdvancedQuantum.WaveOperatorRange

/-!
# QA-15 · Reverse scattering convergence from square-integrable smoothness

A weak Duhamel difference factors into two interaction-weighted
orbits. Square integrability of the first orbit is uniform per unit
norm of the test vector. Square integrability of the second gives a
vanishing late-time tail. By Hölder duality the comparison orbit
converges in norm, even when its velocity is not norm-integrable.
On a dense set of scattering states this implies the range criterion
for the supplied forward wave operator. The weak Duhamel identity and
smoothness estimates are hypotheses, with no assertion here that a
specific short-range Schrödinger potential satisfies them.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology ENNReal

namespace Coelestis.AdvancedQuantum

/-- The late norm variation of a comparison orbit is bounded by the L²
tail of one factor when the other satisfies a uniform L² estimate. -/
theorem reverseCook_cauchy_of_smoothness {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : ℝ → E) (F : E → ℝ → H) (G : ℝ → H)
    (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ v, MemLp (F v) 2 (volume.restrict (Ioi 0)))
    (hG : MemLp G 2 (volume.restrict (Ioi 0)))
    (hBound : ∀ v, Real.sqrt (∫ t in Ioi (0 : ℝ), ‖F v t‖ ^ 2) ≤ C * ‖v‖)
    (hDuhamel : ∀ v s t, 0 < s → s ≤ t →
      ⟪v, u t - u s⟫_ℂ = ∫ r in Ioc s t, ⟪F v r, G r⟫_ℂ) :
    CauchySeq u := by
  have hGsq : IntegrableOn (fun t => ‖G t‖ ^ 2) (Ioi (0 : ℝ)) :=
    hG.norm.integrable_sq
  have hTail : Tendsto (fun n : ℕ => ∫ t in Ici (n : ℝ), ‖G t‖ ^ 2) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_antitone (f := fun t => ‖G t‖ ^ 2)
      (s := fun n : ℕ => Ici (n : ℝ)) (fun _ => measurableSet_Ici)
      (fun _ _ hmn => Ici_subset_Ici.2 (Nat.cast_le.mpr hmn))
      (show ∃ n : ℕ, IntegrableOn (fun t => ‖G t‖ ^ 2) (Ici (n : ℝ)) from
        ⟨1, hGsq.mono_set (Ici_subset_Ioi.2 (show (0 : ℝ) < (1 : ℕ) by norm_num))⟩)
    have hempty : ⋂ n : ℕ, Ici (n : ℝ) = ∅ := by
      apply eq_empty_of_forall_notMem fun x => ?_
      simpa only [mem_iInter, mem_Ici, not_forall, not_le] using exists_nat_gt x
    simpa only [hempty, Measure.restrict_empty, integral_zero_measure] using h
  have hSmall : Tendsto (fun n : ℕ => C * Real.sqrt (∫ t in Ici (n : ℝ), ‖G t‖ ^ 2))
      atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hTail).const_mul C
  apply Metric.cauchySeq_iff'.2
  intro ε hε
  have hN : ∀ᶠ n : ℕ in atTop, C * Real.sqrt (∫ t in Ici (n : ℝ), ‖G t‖ ^ 2) < ε :=
    (tendsto_order.1 hSmall).2 _ hε
  obtain ⟨N, hNs, hNpos⟩ := (hN.and (Ioi_mem_atTop (0 : ℕ))).exists
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hNpos
  refine ⟨(N : ℝ), fun t ht => ?_⟩
  let v := u t - u N
  let s := Ioc (N : ℝ) t
  have hs : s ⊆ Ici (N : ℝ) := fun _ hx => hx.1.le
  have hs0 : s ⊆ Ioi (0 : ℝ) := fun _ hx => hNreal.trans hx.1
  have hFs := (hF v).mono_measure (Measure.restrict_mono hs0 le_rfl)
  have hGs := hG.mono_measure (Measure.restrict_mono hs0 le_rfl)
  have hHolder : (∫ r in s, ‖F v r‖ * ‖G r‖) ≤
      Real.sqrt (∫ r in s, ‖F v r‖ ^ 2) * Real.sqrt (∫ r in s, ‖G r‖ ^ 2) := by
    have h := integral_mul_norm_le_Lp_mul_Lq
      (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
      (show MemLp (F v) (ENNReal.ofReal 2) (volume.restrict s) by simpa using hFs)
      (show MemLp G (ENNReal.ofReal 2) (volume.restrict s) by simpa using hGs)
    simpa [Real.sqrt_eq_rpow, Real.rpow_two] using h
  have hFcap : Real.sqrt (∫ r in s, ‖F v r‖ ^ 2) ≤ C * ‖v‖ := by
    apply le_trans (Real.sqrt_le_sqrt ?_) (hBound v)
    exact setIntegral_mono_set (hF v).norm.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hs0)
  have hGcap : Real.sqrt (∫ r in s, ‖G r‖ ^ 2) ≤
      Real.sqrt (∫ r in Ici (N : ℝ), ‖G r‖ ^ 2) := by
    apply Real.sqrt_le_sqrt
    exact setIntegral_mono_set (hGsq.mono_set (Ici_subset_Ioi.2 hNreal))
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hs)
  have hPair : ‖v‖ ^ 2 ≤ ‖v‖ * (C * Real.sqrt (∫ r in Ici (N : ℝ), ‖G r‖ ^ 2)) := by
    have hP : ‖v‖ ^ 2 = ‖∫ r in s, ⟪F v r, G r⟫_ℂ‖ := by
      rw [← hDuhamel v (N : ℝ) t hNreal ht, inner_self_eq_norm_sq_to_K]
      simp
    rw [hP]
    have hProd : Integrable (fun r => ‖F v r‖ * ‖G r‖) (volume.restrict s) :=
      hFs.norm.integrable_mul hGs.norm
    have hInnerBound (r : ℝ) : ‖⟪F v r, G r⟫_ℂ‖ ≤ ‖F v r‖ * ‖G r‖ :=
      norm_inner_le_norm (𝕜 := ℂ) (F v r) (G r)
    have hInnerMeas : AEStronglyMeasurable (fun r => ⟪F v r, G r⟫_ℂ) (volume.restrict s) :=
      hFs.aestronglyMeasurable.inner hGs.aestronglyMeasurable
    have hPairInt : Integrable (fun r => ‖⟪F v r, G r⟫_ℂ‖) (volume.restrict s) :=
      (hProd.mono' hInnerMeas (Eventually.of_forall hInnerBound)).norm
    calc
      _ ≤ ∫ r in s, ‖⟪F v r, G r⟫_ℂ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ r in s, ‖F v r‖ * ‖G r‖ :=
        integral_mono hPairInt hProd hInnerBound
      _ ≤ (C * ‖v‖) * Real.sqrt (∫ r in Ici (N : ℝ), ‖G r‖ ^ 2) :=
        hHolder.trans (mul_le_mul hFcap hGcap (Real.sqrt_nonneg _) (mul_nonneg hC (norm_nonneg _)))
      _ = _ := by ring
  rw [dist_eq_norm]
  change ‖v‖ < ε
  by_cases hz : ‖v‖ = 0
  · simpa [hz] using hε
  · exact ((le_of_mul_le_mul_left (by simpa only [pow_two] using hPair)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)))).trans_lt hNs

/-- A Kato-type smoothness criterion for completeness on a sector. -/
theorem reverseCook_complete_of_smoothness {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : ℝ → E ≃ₗᵢ[ℂ] E) (W : E →ₗᵢ[ℂ] E)
    (hForward : ∀ x, Tendsto (fun t => A t x) atTop (𝓝 (W x)))
    {D S : Set E} (hRange : Set.range W ⊆ S) (hDense : S ⊆ closure D)
    (F : E → ℝ → H) (G : E → ℝ → H)
    (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ v, MemLp (F v) 2 (volume.restrict (Ioi 0)))
    (hG : ∀ y ∈ D, MemLp (G y) 2 (volume.restrict (Ioi 0)))
    (hBound : ∀ v, Real.sqrt (∫ t in Ioi (0 : ℝ), ‖F v t‖ ^ 2) ≤ C * ‖v‖)
    (hDuhamel : ∀ y ∈ D, ∀ v s t, 0 < s → s ≤ t →
      ⟪v, (A t).symm y - (A s).symm y⟫_ℂ = ∫ r in Ioc s t, ⟪F v r, G y r⟫_ℂ) :
    Set.range W = S := by
  apply waveOperator_range_eq_of_dense_reverse_cauchy A W hForward hRange hDense
  intro y hy
  exact reverseCook_cauchy_of_smoothness _ F (G y) C hC hF (hG y hy) hBound (hDuhamel y hy)

end Coelestis.AdvancedQuantum
