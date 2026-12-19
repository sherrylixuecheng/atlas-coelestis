import Mathlib

/-!
# QF-09 · Strong continuity from diagonal Wightman coefficients

For the unitary covariance action, continuity at the identity of the
diagonal vacuum Gram coefficients on a dense cyclic domain suffices
for strong continuity on the reconstructed Hilbert space. Norm preservation
first upgrades the diagonal coefficient to a norm limit on the domain.
Uniform isometry bounds then extend the limit to every vector, and the group
law gives continuity at arbitrary group elements. The joint translation
spectrum condition remains separate.
-/

set_option autoImplicit false

open Filter
open scoped InnerProductSpace Topology

namespace Coelestis.QuantumFieldTheory

/-- Continuous diagonal coefficients on a dense family yield a strongly continuous action. -/
theorem wightman_strong_continuity
    {G A H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (j : A → H) (hj : DenseRange j)
    (hCoeff : ∀ a, ContinuousAt (fun g => ⟪U g (j a), j a⟫_ℂ) 1) :
    ∀ v : H, Continuous (fun g => U g v) := by
  have hone (v : H) : U 1 v = v := by rw [map_one] <;> rfl
  have hDense (a : A) : ContinuousAt (fun g => U g (j a)) 1 := by
    let w := j a
    have hreal : Tendsto (fun g => (⟪U g w, w⟫_ℂ).re) (𝓝 1) (𝓝 (‖w‖ ^ 2)) := by
      have h := Complex.continuous_re.continuousAt.tendsto.comp (hCoeff a).tendsto
      simpa [Function.comp_def, w, hone, inner_self_eq_norm_sq_to_K, pow_two, Complex.mul_re] using h
    have hsq : Tendsto (fun g => ‖U g w - w‖ ^ 2) (𝓝 1) (𝓝 0) := by
      have he : ∀ g, ‖U g w - w‖ ^ 2 = ‖w‖ ^ 2 - 2 * (⟪U g w, w⟫_ℂ).re + ‖w‖ ^ 2 := by
        intro g
        simpa only [(U g).norm_map, RCLike.re_to_complex] using (norm_sub_sq (𝕜 := ℂ) (U g w) w)
      have hterm : Tendsto (fun g => ‖w‖ ^ 2 - 2 * (⟪U g w, w⟫_ℂ).re + ‖w‖ ^ 2)
          (𝓝 1) (𝓝 (‖w‖ ^ 2 - 2 * ‖w‖ ^ 2 + ‖w‖ ^ 2)) :=
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul hreal)).add tendsto_const_nhds
      rw [show ‖w‖ ^ 2 - 2 * ‖w‖ ^ 2 + ‖w‖ ^ 2 = 0 by ring] at hterm
      simpa only [he] using hterm
    have hnorm : Tendsto (fun g => ‖U g w - w‖) (𝓝 1) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs,
        abs_of_nonneg (norm_nonneg _)] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
    simpa only [ContinuousAt, w, hone] using tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  have hAtOne (v : H) : ContinuousAt (fun g => U g v) 1 := by
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨a, ha⟩ := hj.exists_dist_lt v (show 0 < ε / 3 by positivity)
    filter_upwards [Metric.continuousAt_iff'.mp (hDense a) (ε / 3) (by positivity)]
      with g hg
    rw [hone] at hg ⊢
    have hdist := dist_triangle4 (U g v) (U g (j a)) (j a) v
    rw [(U g).dist_map, dist_comm (j a) v] at hdist
    linarith
  intro v
  refine continuous_iff_continuousAt.mpr fun g => ?_
  have hshift : ContinuousAt (fun s => g⁻¹ * s) g := (continuous_const.mul continuous_id).continuousAt
  have he : ContinuousAt (fun s => U s v) (g⁻¹ * g) := by
    rw [inv_mul_cancel]
    exact hAtOne v
  have h := (U g).continuous.continuousAt.comp (he.comp hshift)
  convert h using 1
  funext s
  change U s v = (U g * U (g⁻¹ * s)) v
  rw [← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]

end Coelestis.QuantumFieldTheory
