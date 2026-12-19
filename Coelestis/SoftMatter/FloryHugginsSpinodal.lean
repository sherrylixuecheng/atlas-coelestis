import ComparatorChallenges.FloryHugginsSpinodal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# PS-03 · Multicomponent Flory–Huggins spinodal stability

For a finite mixture with positive degrees of polymerisation, symmetric
interactions with zero diagonal, and a composition in the open simplex,
stationarity and a positive definite tangential Hessian imply a strict local
minimum with a single Euclidean radius. Compactness of the unit tangent
directions gives a neighbourhood with positive tangential curvature, and the
one-dimensional restrictions along segments then give strict increase in
free energy away from the stationary point.
-/

namespace Coelestis.SoftMatter

open ComparatorChallenges.FloryHugginsSpinodal Filter Set
open scoped Topology

private abbrev Composition (n : ℕ) := Fin n → ℝ

private noncomputable def segment {n : ℕ} (φ v : Composition n) (t : ℝ) : Composition n :=
  fun i => φ i + t * v i

private noncomputable def curvature {n : ℕ} (N : Composition n) (χ : Fin n → Fin n → ℝ)
    (x v : Composition n) : ℝ :=
  ∑ i, v i * ∑ j, hessian n N χ x i j * v j

private theorem segment_deriv {n : ℕ} (φ v : Composition n) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun s => segment φ v s i) (v i) t := by
  simpa [segment] using ((hasDerivAt_id' t).mul_const (v i)).const_add (φ i)

private theorem freeEnergy_segment_deriv {n : ℕ} (N : Composition n)
    (χ : Fin n → Fin n → ℝ) (φ v : Composition n) (t : ℝ)
    (hsymm : ∀ i j, χ i j = χ j i) (hpos : ∀ i, 0 < segment φ v t i) :
    HasDerivAt (fun s => freeEnergy n N χ (segment φ v s))
      (∑ i, v i * gradient n N χ (segment φ v t) i) t := by
  have hEntropy (i : Fin n) :
      HasDerivAt (fun s => segment φ v s i * Real.log (segment φ v s i) / N i)
        (v i * ((Real.log (segment φ v t i) + 1) / N i)) t := by
    have hi := segment_deriv φ v t i
    refine ((hi.mul (hi.log (hpos i).ne')).div_const (N i)).congr_deriv ?_
    have hcancel : segment φ v t i * (v i / segment φ v t i) = v i := by
      field_simp [(hpos i).ne']
    rw [hcancel]
    ring
  have hContacts (i j : Fin n) :
      HasDerivAt (fun s => χ i j * segment φ v s i * segment φ v s j)
        (χ i j * v i * segment φ v t j + χ i j * segment φ v t i * v j) t :=
    ((segment_deriv φ v t i).const_mul (χ i j)).mul (segment_deriv φ v t j)
  refine ((HasDerivAt.fun_sum (fun i _ => hEntropy i)).add
    ((HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum
      (fun j _ => hContacts i j))).const_mul (1 / 2))).congr_deriv ?_
  have hSwap :
      (∑ i, ∑ j, χ i j * segment φ v t i * v j) =
        ∑ i, ∑ j, χ i j * v i * segment φ v t j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm j i]
    ring
  simp only [gradient, mul_add, Finset.sum_add_distrib]
  rw [hSwap]
  congr 1
  have hReorder : (∑ i, v i * ∑ j, χ i j * segment φ v t j) =
      ∑ i, ∑ j, χ i j * v i * segment φ v t j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hReorder]
  ring

private theorem gradient_segment_deriv {n : ℕ} (N : Composition n)
    (χ : Fin n → Fin n → ℝ) (φ v : Composition n) (t : ℝ)
    (hpos : ∀ i, 0 < segment φ v t i) :
    HasDerivAt (fun s => ∑ i, v i * gradient n N χ (segment φ v s) i)
      (curvature N χ (segment φ v t) v) t := by
  unfold curvature
  refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_
  have hi := (((segment_deriv φ v t i).log (hpos i).ne').add_const 1).div_const (N i)
  have hj (j : Fin n) := (segment_deriv φ v t j).const_mul (χ i j)
  refine ((hi.add (HasDerivAt.fun_sum fun j _ => hj j)).const_mul (v i)).congr_deriv ?_
  congr 1
  simp only [hessian, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private theorem tangent_curvature_near {n : ℕ} (N : Composition n)
    (χ : Fin n → Fin n → ℝ) (φ : Composition n) (hN : ∀ i, 0 < N i)
    (hφ : ∀ i, 0 < φ i)
    (hquad : ∀ v : Composition n, v ≠ 0 → (∑ i, v i = 0) → 0 < curvature N χ φ v) :
    ∀ᶠ x in 𝓝 φ, ∀ v : Composition n, v ≠ 0 → (∑ i, v i = 0) →
      0 < curvature N χ x v := by
  let K : Set (Composition n) := Metric.sphere 0 1 ∩ {v | ∑ i, v i = 0}
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have hlocal : ∀ᶠ x in 𝓝 φ, ∀ w ∈ K, 0 < curvature N χ x w := by
    refine hK.eventually_forall_of_forall_eventually fun w hw => ?_
    have hxf (i : Fin n) :
        ContinuousAt (fun z : Composition n × Composition n => z.1 i) (φ, w) :=
      ((continuous_apply i).comp continuous_fst).continuousAt
    have hwf (i : Fin n) :
        ContinuousAt (fun z : Composition n × Composition n => z.2 i) (φ, w) :=
      ((continuous_apply i).comp continuous_snd).continuousAt
    have hhess (i j : Fin n) :
        ContinuousAt (fun z : Composition n × Composition n =>
          hessian n N χ z.1 i j) (φ, w) := by
      unfold hessian
      by_cases hij : i = j
      · simp only [ite_eq_left hij]
        have hConst (a : ℝ) :
            ContinuousAt (fun _ : Composition n × Composition n => a) (φ, w) :=
          continuousAt_const
        have hProduct : ContinuousAt
            (fun z : Composition n × Composition n => N i * z.1 i) (φ, w) :=
          (hConst (N i)).mul (hxf i)
        have hProductNe : N i * φ i ≠ 0 := mul_ne_zero (hN i).ne' (hφ i).ne'
        have hQuotient : ContinuousAt
            (fun z : Composition n × Composition n => 1 / (N i * z.1 i)) (φ, w) :=
          (hConst 1).div hProduct hProductNe
        exact hQuotient.add (hConst (χ i j))
      · simp only [ite_eq_right hij, zero_add]
        exact continuousAt_const
    have hcont : ContinuousAt (fun z : Composition n × Composition n =>
        curvature N χ z.1 z.2) (φ, w) := by
      unfold curvature
      refine tendsto_finsetSum _ fun i _ => (hwf i).mul ?_
      exact tendsto_finsetSum _ fun j _ => (hhess i j).mul (hwf j)
    have hwne : w ≠ 0 := by
      intro heq
      have hs := hw.1
      simp [heq] at hs
    exact hcont.eventually (lt_mem_nhds (hquad w hwne hw.2))
  filter_upwards [hlocal] with x hx v hv hsum
  let c : ℝ := ‖v‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hw : c • v ∈ K := by
    constructor
    · simp [norm_smul, c, hv]
    · change ∑ i, c * v i = 0
      rw [← Finset.mul_sum, hsum, mul_zero]
  have hScale : curvature N χ x (c • v) = c ^ 2 * curvature N χ x v := by
    unfold curvature
    simp only [Pi.smul_apply, smul_eq_mul]
    conv_lhs =>
      congr
      · skip
      · ext i
        rhs
        congr
        · skip
        · ext j
          rw [mul_left_comm]
    simp only [← Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  exact pos_of_mul_pos_right (hScale ▸ hx (c • v) hw) (sq_nonneg c)

/-- Sufficient spinodal stability criterion for an interior composition. -/
theorem floryHugginsSpinodal : ComparatorChallenges.FloryHugginsSpinodal.SpinodalCriterion := by
  intro n N χ φ hass hstat hquad
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (tangent_curvature_near N χ φ hass.degreeOfPolymerisation_pos
      hass.composition_mem_simplex.1 hquad)
  refine ⟨hass.composition_mem_simplex, ε, hε, ?_⟩
  intro ψ hψ hψsum hne hdist
  let v : Composition n := ψ - φ
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have hvsum : ∑ i, v i = 0 := by
    simp [v, Finset.sum_sub_distrib, hψsum, hass.composition_mem_simplex.2]
  have hl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin n) :
      segment φ v t i = (1 - t) * φ i + t * ψ i := by
    simp only [segment, v, Pi.sub_apply]
    ring
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin n) :
      0 < segment φ v t i := by
    rw [hl t ht]
    by_cases ht0 : t = 0
    · simpa [ht0] using hass.composition_mem_simplex.1 i
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2)
          (hass.composition_mem_simplex.1 i).le) (mul_pos (ht.1.lt_of_ne' ht0) (hψ i))
  have hclose (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : dist (segment φ v t) φ < ε := by
    rw [dist_pi_lt_iff hε]
    intro i
    have hi : (v i) ^ 2 ≤ ∑ j, (v j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    have ha : |v i| < ε := by
      have habs := sq_abs (v i)
      change ∑ j, (v j) ^ 2 < ε ^ 2 at hdist
      nlinarith [abs_nonneg (v i)]
    rw [Real.dist_eq]
    simp only [segment, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt ha
  let F : ℝ → ℝ := fun t => freeEnergy n N χ (segment φ v t)
  let G : ℝ → ℝ := fun t => ∑ i, v i * gradient n N χ (segment φ v t) i
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt F (G t) t :=
    freeEnergy_segment_deriv N χ φ v t hass.interaction_symm (hpos t ht)
  have hG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt G (curvature N χ (segment φ v t) v) t :=
    gradient_segment_deriv N χ φ v t (hpos t ht)
  have hGmono : StrictMonoOn G (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hG t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hG t ht').deriv]
    exact hball (hclose t ht') v hv hvsum
  have hLeft : segment φ v 0 = φ := by
    funext i
    simp [segment]
  have hRight : segment φ v 1 = ψ := by
    funext i
    simp [segment, v]
  have hGzero : G 0 = 0 := by
    simpa [G, hLeft] using hstat v hvsum
  have hFmono : StrictMonoOn F (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hF t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(hF t (interior_subset ht)).deriv, ← hGzero]
    have htpos : 0 < t := by
      rw [interior_Icc] at ht
      exact ht.1
    exact hGmono (by simp) (interior_subset ht) htpos
  simpa [F, hLeft, hRight] using hFmono (show (0 : ℝ) ∈ Icc 0 1 by simp)
    (show (1 : ℝ) ∈ Icc 0 1 by simp) zero_lt_one

end Coelestis.SoftMatter
