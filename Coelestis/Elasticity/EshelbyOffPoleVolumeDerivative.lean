import LiebThirring.Analysis.FundamentalSolutionIntegrability
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# EA-14 · Differentiation of the off-pole part of a volume potential

For a compact source region separated from the evaluation point, a
continuous off-pole scalar kernel and its continuous directional
derivative can be integrated before or after differentiation. Compactness
gives a uniform bound on the derivative for nearby field points. This
is the exterior part of a centered-ball decomposition in the
equal-modulus ellipsoidal inclusion of Eshelby (1957),
DOI 10.1098/rspa.1957.0133. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Metric Set
open scoped Topology

namespace Coelestis.Elasticity

/-- Differentiate a directional kernel integral over a compact set avoiding the pole. -/
theorem eshelby_off_pole_volume_hasDerivAt (K : Set Position) (hK : IsCompact K)
    (f g : Position → ℝ) (hf : ContinuousOn f ({0}ᶜ : Set Position))
    (hg : ContinuousOn g ({0}ᶜ : Set Position)) (x v : Position) (hx : x ∉ K)
    (hD : ∀ z : Position, z ≠ 0 → HasDerivAt (fun t : ℝ => f (z + t • v)) (g z) 0) :
    HasDerivAt (fun t : ℝ => ∫ y in K, f (x + t • v - y)) (∫ y in K, g (x - y)) 0 := by
  let μ : Measure Position := volume.restrict K
  let F (t : ℝ) (y : Position) := f (x + t • v - y)
  let G (t : ℝ) (y : Position) := g (x + t • v - y)
  let A (t : ℝ) := x + t • v
  have hA : Continuous A := by unfold A; fun_prop
  have hNear : A ⁻¹' Kᶜ ∈ 𝓝 (0 : ℝ) :=
    hA.continuousAt.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds (by simpa [A] using hx))
  obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.mp hNear
  let S : Set ℝ := ball 0 (ε / 2)
  let T : Set ℝ := closedBall 0 (ε / 2)
  have hST : S ⊆ T := ball_subset_closedBall
  have hTK : T ⊆ A ⁻¹' Kᶜ :=
    (closedBall_subset_ball (by linarith)).trans hεK
  have hNZ (t : ℝ) (ht : t ∈ T) (y : Position) (hy : y ∈ K) : A t - y ≠ 0 := by
    intro h
    exact hTK ht ((sub_eq_zero.mp h).symm ▸ hy)
  have hF (t : ℝ) (ht : t ∈ T) : ContinuousOn (F t) K :=
    hf.comp (continuous_const.sub continuous_id).continuousOn fun y hy => hNZ t ht y hy
  have hG (t : ℝ) (ht : t ∈ T) : ContinuousOn (G t) K :=
    hg.comp (continuous_const.sub continuous_id).continuousOn fun y hy => hNZ t ht y hy
  have hGT : ContinuousOn (Function.uncurry G) (T ×ˢ K) :=
    hg.comp ((hA.comp continuous_fst).sub continuous_snd).continuousOn
      fun p hp => hNZ p.1 hp.1 p.2 hp.2
  have hTC : IsCompact T := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := (hTC.prod hK).exists_bound_of_continuousOn hGT
  have h0S : 0 ∈ S := mem_ball_self (by positivity)
  have h0T : 0 ∈ T := hST h0S
  have hCond (y : Position) (hy : y ∈ K) (t : ℝ) (ht : t ∈ S) :
      HasDerivAt (fun s => F s y) (G t y) t := by
    have h := hD (A t - y) (hNZ t (hST ht) y hy)
    have hT : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h' := h.comp_of_eq t hT (sub_self t).symm
    have hEq : ((fun s : ℝ => f (A t - y + s • v)) ∘ fun s => s - t) = fun s => F s y := by
      funext s
      change f (x + t • v - y + (s - t) • v) = f (x + s • v - y)
      rw [sub_smul]
      congr 1
      abel
    simpa only [hEq, mul_one] using h'
  have hS : S ∈ 𝓝 (0 : ℝ) := ball_mem_nhds _ (by positivity)
  have hEvents : ∀ᶠ t : ℝ in 𝓝 0, t ∈ S := hS
  have hInt := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (bound := fun _ : Position => C)
    (F := F) (F' := G) hS
    (hEvents.mono fun t ht => (hF t (hST ht)).aestronglyMeasurable hK.measurableSet)
    ((hF 0 h0T).integrableOn_compact hK)
    ((hG 0 h0T).aestronglyMeasurable hK.measurableSet)
    (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Position)) hK.measurableSet] with y hy
      exact fun t ht => hC (t, y) ⟨hST ht, hy⟩)
    (integrableOn_const hK.measure_ne_top)
    (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Position)) hK.measurableSet] with y hy
      exact hCond y hy)).2
  simpa only [F, G, μ, zero_smul, add_zero] using hInt

end Coelestis.Elasticity
