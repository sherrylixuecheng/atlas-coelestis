import Coelestis.QuantumDynamics.MagnusAntipodalLength
import Mathlib.Analysis.ODE.Gronwall

/-!
# QD-11 · Exclusion of the negative real ray

A nonzero vector trajectory with relative speed bounded by b cannot end
on the negative real ray through its initial value when the integral of
b is less than π. Backward Grönwall excludes zero crossings. Differentiating
the normalized trajectory removes the radial component and gives the sharp
speed bound. Applied to a solution acting on an eigenvector, this is the
spectral exclusion step for the Magnus logarithm.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped InnerProductSpace
namespace Coelestis.QuantumDynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem magnus_trajectory_nonzero (f df : ℝ → E) (b : ℝ → ℝ) (T : ℝ)
    (hD : ∀ t ∈ Icc 0 T, HasDerivAt f (df t) t) (hb : ContinuousOn b (Icc 0 T))
    (hB : ∀ t ∈ Icc 0 T, ‖df t‖ ≤ b t * ‖f t‖) (h0 : f 0 ≠ 0) :
    ∀ t ∈ Icc 0 T, f t ≠ 0 := by
  have hfc : ContinuousOn f (Icc 0 T) := fun t ht =>
    (hD t ht).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ : BddAbove (b '' Icc 0 T) := isCompact_Icc.bddAbove_image hb
  intro t ht hz
  have hmem {s : ℝ} (hs : s ∈ Icc 0 t) : t - s ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr hs.2, (sub_le_self _ hs.1).trans ht.2⟩
  let g := fun s => f (t - s)
  let dg := fun s => -df (t - s)
  have hg (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt g (dg s) s := by
    exact ((hD (t - s) (hmem hs)).scomp s ((hasDerivAt_id' s).const_sub t)).congr_deriv (by simp [dg])
  have hGc : ContinuousOn g (Icc 0 t) := fun s hs =>
    (hg s hs).continuousAt.continuousWithinAt
  have hGd (s : ℝ) (hs : s ∈ Ico 0 t) : HasDerivWithinAt g (dg s) (Ici s) s :=
    (hg s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt
  have hG0 : g 0 = 0 := by simpa [g] using hz
  have hGB (s : ℝ) (hs : s ∈ Ico 0 t) : ‖dg s‖ ≤ K * ‖g s‖ := by
    have hs' := hmem ⟨hs.1, hs.2.le⟩
    simpa [g, dg] using (hB _ hs').trans
      (mul_le_mul_of_nonneg_right (hK ⟨t - s, hs', rfl⟩) (norm_nonneg (f (t - s))))
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hGc hGd hG0 hGB
    t ⟨ht.1, le_rfl⟩
  exact h0 (by simpa [g] using h)

/-- The integral-relative-speed bound rules out any negative real
multiplier between the endpoints of a nonzero trajectory. -/
theorem magnus_no_negative_ray (f df : ℝ → E) (b : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hD : ∀ t ∈ Icc 0 T, HasDerivAt f (df t) t)
    (hC : ContinuousOn df (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hB : ∀ t ∈ Icc 0 T, ‖df t‖ ≤ b t * ‖f t‖) (h0 : f 0 ≠ 0)
    (hπ : (∫ t in 0..T, b t) < Real.pi) :
    ∀ r : ℝ, r < 0 → f T ≠ r • f 0 := by
  intro r hNeg he
  have hn := magnus_trajectory_nonzero f df b T hD hb hB h0
  let q (t : ℝ) := ‖f t‖⁻¹ • f t
  let a (t : ℝ) := ⟪q t, df t⟫_ℝ
  let dq (t : ℝ) := ‖f t‖⁻¹ • (df t - a t • q t)
  have hpos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < ‖f t‖ := norm_pos_iff.mpr (hn t ht)
  have hUnit (t : ℝ) (ht : t ∈ Icc 0 T) : ‖q t‖ = 1 := by
    dsimp only [q]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos t ht)),
      inv_mul_cancel₀ (hpos t ht).ne']
  have hQ (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt q (dq t) t := by
    have hp := (hpos t ht).ne'
    have hs := (hD t ht).norm_sq.sqrt (pow_ne_zero 2 hp)
    have hN : HasDerivAt (fun s => ‖f s‖) (a t) t := by
      have hc : (2 * ⟪f t, df t⟫_ℝ) / (2 * ‖f t‖) = a t := by
        dsimp only [a, q]
        rw [real_inner_smul_left]
        field_simp [hp] <;> ring
      rw [← hc]
      simpa only [Real.sqrt_sq (norm_nonneg _)] using hs
    have h := (hN.inv hp).smul (hD t ht)
    have hd : dq t = ‖f t‖⁻¹ • df t + (-a t / ‖f t‖ ^ 2) • f t := by
      dsimp only [dq, q]
      rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2
      field_simp [hp] <;> ring
    exact h.congr_deriv hd.symm
  have hTangent (t : ℝ) (ht : t ∈ Icc 0 T) : ⟪q t, dq t⟫_ℝ = 0 := by
    dsimp only [dq]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hUnit t ht]
    simp [a]
  have hSpeed (t : ℝ) (ht : t ∈ Icc 0 T) : ‖dq t‖ ≤ b t := by
    have hsq : ‖df t - a t • q t‖ ^ 2 = ‖df t‖ ^ 2 - a t ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm (q t) (df t),
        hUnit t ht, mul_one, Real.norm_eq_abs, sq_abs]
      dsimp only [a]
      ring
    have hproj : ‖df t - a t • q t‖ ≤ ‖df t‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [hsq]
      exact sub_le_self _ (sq_nonneg _)
    dsimp only [dq]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos t ht))]
    exact (mul_le_mul_of_nonneg_left hproj (inv_nonneg.mpr (norm_nonneg _))).trans
      (by rw [mul_comm, ← div_eq_mul_inv]; exact (div_le_iff₀ (hpos t ht)).mpr (hB t ht))
  have hFc : ContinuousOn f (Icc 0 T) := fun t ht =>
    (hD t ht).continuousAt.continuousWithinAt
  have hQc : ContinuousOn q (Icc 0 T) := fun t ht =>
    (hQ t ht).continuousAt.continuousWithinAt
  have hAc : ContinuousOn a (Icc 0 T) := hQc.inner hC
  have hDqc : ContinuousOn dq (Icc 0 T) :=
    (hFc.norm.inv₀ fun t ht => (hpos t ht).ne').smul (hC.sub (hAc.smul hQc))
  have hOpp : q T = -q 0 := by
    have hnNeg : ‖f T‖ = (-r) * ‖f 0‖ := by
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_neg hNeg]
    dsimp only [q]
    rw [hnNeg, he, smul_smul, ← neg_smul]
    congr 1
    field_simp [ne_of_lt hNeg, (norm_pos_iff.mpr h0).ne']
  have hlen := magnus_antipodal_path_length q dq T hT hQ hUnit hTangent hDqc hOpp
  have hI := intervalIntegral.integral_mono_on (μ := volume) hT (hDqc.norm.intervalIntegrable_of_Icc hT)
    (hb.intervalIntegrable_of_Icc hT) hSpeed
  exact hπ.not_ge (hlen.trans hI)

/-- A differentiable linear propagator starting at the identity has no
nonpositive real eigenvalue while the integrated operator norm is below π. -/
theorem magnus_linear_evolution_no_nonpositive_eigenvalue
    (A P : ℝ → E →L[ℝ] E) (T : ℝ) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P ((A t).comp (P t)) t)
    (hId : P 0 = ContinuousLinearMap.id ℝ E)
    (hπ : (∫ t in 0..T, ‖A t‖) < Real.pi)
    (x : E) (hx : x ≠ 0) (r : ℝ) (hNeg : r ≤ 0) :
    P T x ≠ r • x := by
  let f (t : ℝ) := P t x
  let df (t : ℝ) := A t (P t x)
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt f (df t) t :=
    (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt t (hP t ht)
  have hf (t : ℝ) (ht : t ∈ Icc 0 T) : ‖df t‖ ≤ ‖A t‖ * ‖f t‖ :=
    (A t).le_opNorm (P t x)
  have hc : ContinuousOn P (Icc 0 T) := fun t ht =>
    (hP t ht).continuousAt.continuousWithinAt
  have hdc : ContinuousOn df (Icc 0 T) := hA.clm_apply (hc.clm_apply continuousOn_const)
  have hInitial : f 0 = x := by simp [f, hId]
  have h0 : f 0 ≠ 0 := hInitial ▸ hx
  rcases lt_or_eq_of_le hNeg with hNeg' | hNeg'
  · simpa only [hInitial] using
      magnus_no_negative_ray f df (fun t => ‖A t‖) T hT hd hdc hA.norm hf h0 hπ r hNeg'
  · subst r
    rw [zero_smul]
    exact magnus_trajectory_nonzero f df (fun t => ‖A t‖) T hd hA.norm hf h0 T ⟨hT, le_rfl⟩

end Coelestis.QuantumDynamics
