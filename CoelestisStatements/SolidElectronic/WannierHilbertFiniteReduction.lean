import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# BS-15 · Fixed finite-dimensional reduction of Bloch projector families

Over a compact parameter space, finitely many sampled ranges of an
operator-norm continuous finite-rank projector family generate one
subspace that approximately contains every fiber. Orthogonal compression
to this subspace is uniformly bounded below on the fibers. A Neumann
inverse then gives an orthogonal projection onto the compressed fibers
and explicit mutually inverse maps on the ranges.

For the finite-rank Bloch bundle and its relation to Wannier localization
see Panati, https://arxiv.org/abs/math-ph/0601034, and Brouder et al.,
https://doi.org/10.1103/physrevlett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Metric Set Topology
open scoped Classical InnerProduct

namespace Coelestis.SolidElectronic

/-- A fixed finite-dimensional subspace uniformly approximates all the
ranges of a norm-continuous finite-rank projector family on a compact space. -/
theorem wannier_compact_family_finite_range_approximation
    {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : K → E →L[ℂ] E) (hP : Continuous P)
    (hIdem : ∀ k, P k * P k = P k)
    (hFinite : ∀ k, FiniteDimensional ℂ (P k).toLinearMap.range)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Submodule ℂ E, ∃ hW : FiniteDimensional ℂ W,
      letI := hW
      ∀ k v, v ∈ (P k).toLinearMap.range →
        ‖v - W.starProjection v‖ ≤ ε * ‖v‖ := by
  sorry

/-- Orthogonal compression to one fixed finite-dimensional space gives
a norm-continuous family of orthogonal projections, with uniformly
injective compression on the original fibers. The two maps restrict to
mutual inverses between the original and compressed ranges. -/
theorem wannier_compact_hilbert_projector_finite_reduction
    {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : K → E →L[ℂ] E) (hP : Continuous P)
    (hIdem : ∀ k, P k * P k = P k) (hHerm : ∀ k, IsSelfAdjoint (P k))
    (hFinite : ∀ k, FiniteDimensional ℂ (P k).toLinearMap.range) :
    ∃ W : Submodule ℂ E, ∃ hW : FiniteDimensional ℂ W,
      letI := hW
      ∃ (A : K → E →L[ℂ] W) (B : K → W →L[ℂ] E) (Q : K → W →L[ℂ] W),
        Continuous A ∧ Continuous B ∧ Continuous Q ∧
        (∀ k, A k = W.orthogonalProjectionOnto ∘L P k) ∧
        (∀ k, ‖P k * (1 - W.starProjection) * P k‖ < 1) ∧
        (∀ k, W.subtypeL ∘L Q k ∘L W.orthogonalProjectionOnto =
          W.starProjection * P k * Ring.inverse (1 - P k * (1 - W.starProjection) * P k) *
            P k * W.starProjection) ∧
        ∀ k, IsSelfAdjoint (Q k) ∧ Q k * Q k = Q k ∧
          B k ∘L A k = P k ∧ A k ∘L B k = Q k ∧
          ∀ v ∈ (P k).toLinearMap.range, (1 / 2 : ℝ) * ‖v‖ ≤ ‖A k v‖ := by
  sorry

/-- Operators factoring both projections restrict to mutually inverse
linear maps on their ranges. -/
theorem wannier_compressed_ranges_linear_equiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : E →L[ℂ] E) (Q : F →L[ℂ] F) (A : E →L[ℂ] F) (B : F →L[ℂ] E)
    (hP : P * P = P) (hQ : Q * Q = Q) (hBA : B ∘L A = P) (hAB : A ∘L B = Q) :
    Nonempty (P.toLinearMap.range ≃ₗ[ℂ] Q.toLinearMap.range) := by
  sorry

/-- Finite compression preserves the fiber rank. -/
theorem wannier_compressed_ranges_finrank_eq
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : E →L[ℂ] E) (Q : F →L[ℂ] F) (A : E →L[ℂ] F) (B : F →L[ℂ] E)
    (hP : P * P = P) (hQ : Q * Q = Q) (hBA : B ∘L A = P) (hAB : A ∘L B = Q) :
    Module.finrank ℂ P.toLinearMap.range = Module.finrank ℂ Q.toLinearMap.range := by
  sorry

/-- The finite-dimensional compression has an analytic extension on the
open set where its Neumann defect has norm strictly below one. -/
theorem wannier_hilbert_compression_analytic
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : X → E →L[ℂ] E) (s : Set X) (hs : IsOpen s) (hF : AnalyticOnNhd ℂ F s)
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] :
    let π := W.starProjection
    let D (z : X) := F z * (1 - π) * F z
    let t := s ∩ {z | ‖D z‖ < 1}
    IsOpen t ∧ AnalyticOnNhd ℂ
      (fun z => π * F z * Ring.inverse (1 - D z) * F z * π) t := by
  sorry

/-- An analytic Hilbert-space projector extension restricts to an
analytic finite-dimensional model of the same fibers on the compact
real parameter space. -/
theorem wannier_compact_hilbert_analytic_finite_model
    {K X E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (x : K → X) (hx : Continuous x) (s : Set X) (hs : IsOpen s)
    (F : X → E →L[ℂ] E) (hF : AnalyticOnNhd ℂ F s) (hReal : ∀ k, x k ∈ s)
    (hIdem : ∀ k, F (x k) * F (x k) = F (x k))
    (hHerm : ∀ k, IsSelfAdjoint (F (x k)))
    (hFinite : ∀ k, FiniteDimensional ℂ (F (x k)).toLinearMap.range) :
    ∃ W : Submodule ℂ E, ∃ hW : FiniteDimensional ℂ W,
      letI := hW
      ∃ (A : K → E →L[ℂ] W) (B : K → W →L[ℂ] E) (G : X → W →L[ℂ] W) (t : Set X),
        Continuous A ∧ Continuous B ∧ IsOpen t ∧ t ⊆ s ∧ (∀ k, x k ∈ t) ∧
        AnalyticOnNhd ℂ G t ∧ (∀ z w, F z = F w → G z = G w) ∧
        ∀ k, IsSelfAdjoint (G (x k)) ∧ G (x k) * G (x k) = G (x k) ∧
          B k ∘L A k = F (x k) ∧ A k ∘L B k = G (x k) ∧
          Module.finrank ℂ (G (x k)).toLinearMap.range =
            Module.finrank ℂ (F (x k)).toLinearMap.range := by
  sorry

/-- The continuous compression maps give a homeomorphism of the total
spaces of the ranges, over the unchanged parameter space. -/
theorem wannier_compressed_range_bundle_homeomorphism
    {K E F : Type*} [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : K → E →L[ℂ] E) (Q : K → F →L[ℂ] F)
    (A : K → E →L[ℂ] F) (B : K → F →L[ℂ] E)
    (hA : Continuous A) (hB : Continuous B)
    (hP : ∀ k, P k * P k = P k) (hQ : ∀ k, Q k * Q k = Q k)
    (hBA : ∀ k, B k ∘L A k = P k) (hAB : ∀ k, A k ∘L B k = Q k) :
    ∃ e : {kv : K × E // kv.2 ∈ (P kv.1).toLinearMap.range} ≃ₜ
        {kv : K × F // kv.2 ∈ (Q kv.1).toLinearMap.range},
      (∀ kv, (e kv).val = (kv.val.1, A kv.val.1 kv.val.2)) ∧
      (∀ kv, (e.symm kv).val = (kv.val.1, B kv.val.1 kv.val.2)) := by
  sorry

end Coelestis.SolidElectronic
