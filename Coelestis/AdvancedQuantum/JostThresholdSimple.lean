import Coelestis.AdvancedQuantum.CompactSupportRegularSolution

/-!
# QA-07 · Simplicity of the threshold zero of the s-wave Jost function

For a potential continuous on the finite interval `[0, R]`, a zero of the
QA-43 Jost function at zero momentum is simple. The regular solution and
its radial derivative are even in momentum, so the derivative of the Jost
function at the threshold is `φ(0, R) i`. The radial ODE and the normalized
initial derivative forbid simultaneous vanishing of the value and slope
at the edge. This gives the local input at the origin for a Levinson contour.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Complex

namespace Coelestis.AdvancedQuantum

private lemma deriv_zero_of_even (f : ℂ → ℂ) (heven : ∀ k, f (-k) = f k) :
    deriv f 0 = 0 := by
  have h := deriv_comp_neg f 0
  rw [funext heven, neg_zero] at h
  linear_combination (1 / 2 : ℂ) * h

private lemma threshold_edge_value_ne_zero (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hSlope : regularSolutionDeriv R V 0 R = 0) :
    regularSolution R V 0 R ≠ 0 := by
  intro hValue
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  let W := clampedPotential R V
  let g := fun r => (regularSolution R V 0 r, regularSolutionDeriv R V 0 r)
  have hLip (t : ℝ) : LipschitzWith (max 1 (Real.toNNReal M)) (radialSystem W 0 t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hW : ‖W t‖ ≤ ↑(max 1 (Real.toNNReal M)) :=
      (hM _ (clampedPotential_arg_mem hR t)).trans
        ((Real.le_coe_toNNReal _).trans (by exact_mod_cast le_max_right (1 : NNReal) (Real.toNNReal M)))
    have hOne : (1 : ℝ) ≤ ↑(max 1 (Real.toNNReal M)) := by
      exact_mod_cast le_max_left (1 : NNReal) (Real.toNNReal M)
    rw [dist_eq_norm, dist_eq_norm, norm_prod_le_iff]
    change ‖x.2 - y.2‖ ≤ _ ∧ ‖(W t - 0) * x.1 - (W t - 0) * y.1‖ ≤ _
    rw [sub_zero, ← mul_sub, norm_mul]
    exact ⟨(norm_snd_le (x - y)).trans
      (le_mul_of_one_le_left (norm_nonneg _) hOne),
      mul_le_mul hW (norm_fst_le (x - y)) (norm_nonneg _) (by positivity)⟩
  have hg (t : ℝ) : HasDerivAt g (radialSystem W 0 t (g t)) t := by
    obtain ⟨hu, hdu⟩ := regularSolution_hasDerivAt R V hR hV 0 t
    simpa [g, W, radialSystem] using hu.prodMk hdu
  have hz (t : ℝ) : HasDerivAt (fun _ : ℝ => (0 : ℂ × ℂ))
      (radialSystem W 0 t 0) t := by
    have hZero : radialSystem W 0 t 0 = 0 := by
      ext <;> simp [radialSystem]
    rw [hZero]
    exact hasDerivAt_const t _
  have heq := ODE_solution_unique_univ (s := fun _ => univ) (t₀ := R)
    (fun t => (hLip t).lipschitzOnWith)
    (fun t => ⟨hg t, trivial⟩) (fun t => ⟨hz t, trivial⟩) (by simp [g, hValue, hSlope])
  have hOrigin := congrArg (fun f : ℝ → ℂ × ℂ => (f 0).2) heq
  simp [g, (regularSolution_zero R V 0).2] at hOrigin

/-- The zero-energy Jost zero is simple, with an explicit nonzero derivative. -/
theorem jostFunction_threshold_simple (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hZero : jostFunction R V 0 = 0) :
    HasDerivAt (jostFunction R V) (regularSolution R V 0 R * I) 0 ∧
      regularSolution R V 0 R * I ≠ 0 := by
  have hSlope : regularSolutionDeriv R V 0 R = 0 := by
    simpa [jostFunction] using hZero
  obtain ⟨hu, hs⟩ := regularSolution_differentiable R V hR hV R
  have hu0 : HasDerivAt (fun k => regularSolution R V k R) 0 0 := by
    convert (hu 0).hasDerivAt using 1
    exact (deriv_zero_of_even _ (fun k => (regularSolution_neg R V k R).1)).symm
  have hs0 : HasDerivAt (fun k => regularSolutionDeriv R V k R) 0 0 := by
    convert (hs 0).hasDerivAt using 1
    exact (deriv_zero_of_even _ (fun k => (regularSolution_neg R V k R).2)).symm
  have hk := (hasDerivAt_id (0 : ℂ)).const_mul I
  have he := (hk.mul_const (R : ℂ)).cexp
  constructor
  · change HasDerivAt (fun k : ℂ =>
        regularSolution R V k R * (I * k * exp (I * k * R)) -
          regularSolutionDeriv R V k R * exp (I * k * R))
        (regularSolution R V 0 R * I) 0
    simpa [Pi.mul_def, Pi.sub_def, hSlope] using (hu0.mul (hk.mul he)).sub (hs0.mul he)
  · exact mul_ne_zero (threshold_edge_value_ne_zero R V hR hV hSlope) I_ne_zero

end Coelestis.AdvancedQuantum
