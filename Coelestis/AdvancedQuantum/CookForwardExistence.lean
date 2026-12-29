import Mathlib
import Coelestis.AdvancedQuantum.ReverseCookL1Tail

/-!
# QA-15 · Cook's existence criterion and two-sided Cook completeness

Cook's method (Cook 1957) for the existence of a strong wave operator: a family of
complex-linear isometric equivalences `A t : E ≃ F` (for a Schrödinger pair,
`A t = e^{itH} e^{-itH₀}`) whose forward orbit `t ↦ A t x` has an integrable derivative
on `(1, ∞)` for every `x` in a dense set `D₀` has a strong limit at `+∞` for every
`x ∈ E`, and the limit map is a complex-linear isometry `W : E → F`.

The density step uses only that the `A t` are isometries (equicontinuity), so no
uniform bound or subspace structure of `D₀` is needed. Combining this existence step
with the reverse Cook criterion `reverseCook_complete_of_integrable_velocity` (QA-15
draft module `ReverseCookL1Tail`, built on QA-41.3) gives existence and range
completeness of the wave operator from Cook integrability in both time directions.
In that combined theorem the hypothesis `hForward` of the reverse criterion is no
longer assumed: it is derived from the forward Cook condition on a dense set.

Setting and assumptions: `E`, `F` complex normed spaces with real structures used
for time derivatives, both complete; the sector `S` must contain every forward limit
and be contained in the closure of the reverse Cook class `D`.

Not covered: verification of either Cook condition for a concrete short-range
Schrödinger pair (the free dispersive estimate for existence, the Enss/Mourre
propagation estimate for completeness), identification of `S` with the absolutely
continuous subspace, and exclusion of singular continuous spectrum.

Catalogue: QA-15 (supplement; proposed propositions in the backlog report).
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- Cook's criterion for one vector: an integrable forward velocity gives a strong limit. -/
theorem cook_forward_tendsto_of_integrable_velocity {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : ℝ → E ≃ₗᵢ[ℂ] F) (x : E) (velocity : ℝ → F)
    (hInt : IntegrableOn velocity (Ioi 1))
    (hDeriv : ∀ t > 1, HasDerivAt (fun s => A s x) (velocity t) t) :
    ∃ w, Tendsto (fun t => A t x) atTop (𝓝 w) :=
  ⟨_, tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 1)
    (fun t ht => hDeriv t (mem_Ioi.mp ht)) hInt⟩

/-- For isometric comparison dynamics, strong convergence on a dense set of vectors
extends to every vector of the reference space. -/
theorem comparison_tendsto_of_dense {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (A : ℝ → E ≃ₗᵢ[ℂ] F) {D₀ : Set E} (hDense : Dense D₀)
    (hLimit : ∀ d ∈ D₀, ∃ w, Tendsto (fun t => A t d) atTop (𝓝 w)) (x : E) :
    ∃ w, Tendsto (fun t => A t x) atTop (𝓝 w) := by
  have hCauchy : CauchySeq (fun t => A t x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨d, hdBall, hd⟩ := Metric.dense_iff.mp hDense x (ε / 3) (by positivity)
    have hxd : dist x d < ε / 3 := by
      rw [dist_comm]; exact Metric.mem_ball.mp hdBall
    obtain ⟨w, hw⟩ := hLimit d hd
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hw.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 : dist (A m x) (A m d) = dist x d := (A m).isometry.dist_eq x d
    have h2 : dist (A n d) (A n x) = dist d x := (A n).isometry.dist_eq d x
    have h3 := hN m hm n hn
    rw [dist_comm d x] at h2
    calc dist (A m x) (A n x)
        ≤ dist (A m x) (A m d) + dist (A m d) (A n d) + dist (A n d) (A n x) :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by rw [h1, h2]; linarith
      _ = ε := by ring
  exact cauchySeq_tendsto_of_complete hCauchy

/-- Cook's existence theorem: the forward Cook condition on a dense set gives a strong
wave operator, which is a complex-linear isometry. -/
theorem cook_waveOperator_exists {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : ℝ → E ≃ₗᵢ[ℂ] F) {D₀ : Set E} (hDense : Dense D₀)
    (hCook : ∀ x ∈ D₀, ∃ velocity : ℝ → F, IntegrableOn velocity (Ioi 1) ∧
      ∀ t > 1, HasDerivAt (fun s => A s x) (velocity t) t) :
    ∃ W : E →ₗᵢ[ℂ] F, ∀ x, Tendsto (fun t => A t x) atTop (𝓝 (W x)) := by
  have hLimit : ∀ x, ∃ w, Tendsto (fun t => A t x) atTop (𝓝 w) :=
    comparison_tendsto_of_dense A hDense fun d hd => by
      obtain ⟨v, hv, hdv⟩ := hCook d hd
      exact cook_forward_tendsto_of_integrable_velocity A d v hv hdv
  choose w hw using hLimit
  let L : E →ₗ[ℂ] F :=
    { toFun := w
      map_add' := fun x y =>
        tendsto_nhds_unique (hw (x + y)) (by simpa using (hw x).add (hw y))
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        exact tendsto_nhds_unique (hw (c • x)) (by simpa using (hw x).const_smul c) }
  refine ⟨{ toLinearMap := L, norm_map' := fun x => ?_ }, hw⟩
  have hNorm := (hw x).norm
  simp only [LinearIsometryEquiv.norm_map] at hNorm
  exact tendsto_nhds_unique hNorm tendsto_const_nhds

/-- Two-sided Cook theorem: forward Cook integrability on a dense set of incoming vectors
gives the wave operator, and reverse Cook integrability on a set whose closure contains
the sector `S` gives completeness `range W = S`, provided every forward limit lies in `S`. -/
theorem cook_asymptotic_complete_of_integrable_velocities {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : ℝ → E ≃ₗᵢ[ℂ] F) {D₀ : Set E} (hDense₀ : Dense D₀)
    (hForwardCook : ∀ x ∈ D₀, ∃ velocity : ℝ → F, IntegrableOn velocity (Ioi 1) ∧
      ∀ t > 1, HasDerivAt (fun s => A s x) (velocity t) t)
    {D S : Set F}
    (hSector : ∀ x w, Tendsto (fun t => A t x) atTop (𝓝 w) → w ∈ S)
    (hDense : S ⊆ closure D)
    (hReverseCook : ∀ y ∈ D, ∃ velocity : ℝ → E, IntegrableOn velocity (Ioi 1) ∧
      ∀ t > 1, HasDerivAt (fun s => (A s).symm y) (velocity t) t) :
    ∃ W : E →ₗᵢ[ℂ] F, (∀ x, Tendsto (fun t => A t x) atTop (𝓝 (W x))) ∧
      Set.range W = S := by
  obtain ⟨W, hW⟩ := cook_waveOperator_exists A hDense₀ hForwardCook
  refine ⟨W, hW, ?_⟩
  have hRange : Set.range W ⊆ S := by
    rintro _ ⟨x, rfl⟩
    exact hSector x (W x) (hW x)
  exact reverseCook_complete_of_integrable_velocity A W hW hRange hDense hReverseCook

end Coelestis.AdvancedQuantum
