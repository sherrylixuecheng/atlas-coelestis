import Coelestis.Microstructure.GrooveKernelProfile

/-!
# MK-22 · Nonhomogeneous half-line solution from a normalized kernel

Continuity and decay bound the similarity profile on the positive
half-line. The shrinking prefactor gives the initial condition uniformly
in the spatial coordinate. A single spatial derivative scaling formula
gives the root data, and the similarity reduction gives the evolution.
-/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
namespace Coelestis.Microstructure

noncomputable def grooveFromKernel (K : ℝ → ℝ) (B s t x : ℝ) : ℝ :=
  grooveScale B t * grooveProfile K s (x / grooveScale B t)

theorem groove_solution_from_kernel {K : ℝ → ℝ} (hc : ContDiff ℝ 2 K)
    (hi : Integrable K) (hm : Integrable (fun y => y * K y)) (hzero : deriv K 0 = 0)
    (hmass : grooveTail K 0 = 1/2)
    (hode : ∀ x, HasDerivAt (deriv (deriv K)) (x * K x / 4) x)
    (hdecay : Tendsto (deriv (deriv K)) atTop (𝓝 0)) {B : ℝ}
    (hB : 0 < B) (s : ℝ) : GrooveSolution B s (grooveFromKernel K B s) := by
  let F := grooveProfile K s
  let L := grooveScale B
  obtain ⟨hF, hSlope, hFlux, hReduced⟩ := groove_profile_ode hc hi hm hzero hmass hode hdecay s
  have hfar : Tendsto F atTop (𝓝 0) := groove_profile_decay hi hm s
  have hpos (t : ℝ) (ht : 0 < t) : 0 < L t :=
    Real.rpow_pos_of_pos (mul_pos hB ht) _
  have hL0 : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous L :=
      (continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr (by norm_num))
    have hzeroL : L 0 = 0 := by simp [L, grooveScale, Real.zero_rpow]
    simpa only [hzeroL] using
      (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hNormFar : Tendsto (fun y => ‖F y‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero] using
      (continuous_norm.tendsto (0 : ℝ)).comp hfar
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (hNormFar.eventually_lt tendsto_const_nhds (zero_lt_one : (0 : ℝ) < 1))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have hBound (y : ℝ) (hy : 0 ≤ y) : ‖F y‖ ≤ max C 1 := by
    rcases le_total y R with h | h
    · exact (hC y ⟨hy, h⟩).trans (le_max_left _ _)
    · exact (hR y h).le.trans (le_max_right _ _)
  have hspatial (t x : ℝ) (n : ℕ) (hn : (n : WithTop ℕ∞) ≤ 4) :
      iteratedDeriv n (grooveFromKernel K B s t) x =
        L t * ((L t)⁻¹ ^ n * iteratedDeriv n F (x / L t)) := by
    change iteratedDeriv n (fun y => L t * F (y / L t)) x = _
    simp_rw [div_eq_inv_mul]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul (hF.of_le hn)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    show ContDiff ℝ 4 (fun x => L t * F (x / L t))
    exact contDiff_const.mul (hF.comp (contDiff_id.div_const _))
  · intro x hx
    have hmajor : Tendsto (fun t => L t * max C 1) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using hL0.mul_const (max C 1)
    refine squeeze_zero_norm' ?_ hmajor
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hlt := hpos t ht
    change ‖L t * F (x / L t)‖ ≤ L t * max C 1
    rw [norm_mul, Real.norm_of_nonneg hlt.le]
    exact mul_le_mul_of_nonneg_left (hBound _ (div_nonneg hx hlt.le)) hlt.le
  · intro t ht
    have hCoord : Tendsto (fun x : ℝ => x / L t) atTop atTop :=
      tendsto_id.atTop_div_const (hpos t ht)
    change Tendsto (fun x => L t * F (x / L t)) atTop (𝓝 0)
    simpa only [Function.comp_def, mul_zero] using (hfar.comp hCoord).const_mul (L t)
  · intro t ht
    constructor
    · rw [← iteratedDeriv_one, hspatial t 0 1 (by norm_num), iteratedDeriv_one, zero_div, hSlope,
        pow_one, ← mul_assoc, mul_inv_cancel₀ (hpos t ht).ne', one_mul]
    · rw [hspatial t 0 3 (by norm_num), zero_div, hFlux, mul_zero, mul_zero]
  · intro t ht x hx
    have hscale := (hasDerivAt_const_mul B (x := t)).rpow_const (p := (1 / 4 : ℝ))
      (Or.inl (mul_pos hB ht).ne')
    have hCoord := (hasDerivAt_const t x).div hscale (hpos t ht).ne'
    have hAt : DifferentiableAt ℝ F (x / L t) := hF.differentiable (by norm_num) _
    have hChain := hscale.mul (hAt.hasDerivAt.comp t hCoord)
    have hPDE := (surface_diffusion_groove_similarity F B t x hB ht hF).mpr (hReduced _)
    exact hChain.congr_deriv (hChain.deriv.symm.trans hPDE)

end Coelestis.Microstructure
