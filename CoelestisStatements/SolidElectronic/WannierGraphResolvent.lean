import CoelestisStatements.SolidElectronic.WannierHilbertLocalization
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# BS-15 · Resolvent continuation on a common graph domain

An unbounded fiber is represented by a bounded map from its graph
domain into the ambient Hilbert space. Local inversion uses a fixed
bounded inverse at a reference point. For a compact contour, the same
argument takes place in the Banach algebra of continuous operator
families on the circle.

For the gapped spectral projection in the analytic Bloch construction,
see Brouder et al., https://doi.org/10.1103/physrevlett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex MeasureTheory Metric Set Topology
open scoped Classical Interval InnerProduct

namespace Coelestis.SolidElectronic

/-- Bounded invertibility between the two Banach spaces of a graph-domain
operator. This does not assert that the fiber acts boundedly on the
ambient Hilbert space. -/
def WannierGraphInvertible {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (A : D →L[ℂ] E) : Prop :=
  ∃ B : E →L[ℂ] D, B ∘L A = 1 ∧ A ∘L B = 1

/-- Total inverse, used on the set of boundedly invertible graph maps. -/
noncomputable def wannierGraphInverse {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (A : D →L[ℂ] E) : E →L[ℂ] D :=
  if h : WannierGraphInvertible A then Classical.choose h else 0

/-- The graph-domain Riesz integral, valued in bounded endomorphisms of
the ambient space. -/
noncomputable def wannierGraphRiesz {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (J H : D →L[ℂ] E) (c : ℂ) (R : ℝ) : E →L[ℂ] E :=
  (2 * (Real.pi : ℂ) * I)⁻¹ • (∮ w in C(c, R), J ∘L wannierGraphInverse (w • J - H))

/-- The bounded inverse is analytic on the invertible graph maps. -/
theorem wannier_graph_inverse_analyticAt {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A₀ : D →L[ℂ] E) (h₀ : WannierGraphInvertible A₀) :
    AnalyticAt ℂ wannierGraphInverse A₀ := by
  sorry

/-- The analytic Riesz integral is defined on an open set of graph maps
whose resolvent sets contain the whole circle. -/
theorem wannier_graph_riesz_analytic {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (J : D →L[ℂ] E) (c : ℂ) {R : ℝ} (hR : 0 < R) :
    let S := {H : D →L[ℂ] E | ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H)}
    IsOpen S ∧ AnalyticOnNhd ℂ (fun H => wannierGraphRiesz J H c R) S := by
  sorry

/-- With a complete orthonormal eigenbasis in the common graph domain,
the Riesz integral is the orthogonal projection onto the eigenvectors
inside the circle. A finite enclosed set gives its fiber rank. -/
theorem wannier_graph_riesz_hilbert_eigencluster {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J H : D →L[ℂ] E) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hRes : ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H))
    (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ)
    (hJ : ∀ i, J (u i) = b i) (hEig : ∀ i, H (u i) = (eig i : ℂ) • b i)
    (C : Finset ι) (hC : ∀ i, i ∈ C ↔ (eig i : ℂ) ∈ ball c R) :
    let Q := wannierGraphRiesz J H c R
    Q * Q = Q ∧ IsSelfAdjoint Q ∧
      Q.toLinearMap.range = Submodule.span ℂ (range (fun i : C => b i)) ∧
      Module.finrank ℂ Q.toLinearMap.range = C.card := by
  sorry

/-- A periodic analytic family on a common graph domain has the
Hilbert-space localization criterion for a finite enclosed eigencluster,
provided the real fibers have a complete orthonormal eigenbasis. -/
theorem wannier_graph_hamiltonian_localization_criterion {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (J : D →L[ℂ] E) (H : (Fin 3 → ℂ) → D →L[ℂ] E)
    (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ H s)
    (hPer : ∀ z k, H (Function.update z k (z k + 2 * Real.pi)) = H z)
    (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hRes : ∀ (x : Fin 3 → ℝ), ∀ w ∈ sphere c R,
      WannierGraphInvertible (w • J - H (fun i => (x i : ℂ))))
    (b : (Fin 3 → ℝ) → HilbertBasis ι ℂ E) (u : (Fin 3 → ℝ) → ι → D)
    (eig : (Fin 3 → ℝ) → ι → ℝ)
    (hJ : ∀ x i, J (u x i) = b x i)
    (hEig : ∀ x i, H (fun k => (x k : ℂ)) (u x i) = (eig x i : ℂ) • b x i)
    (C : (Fin 3 → ℝ) → Finset ι)
    (hC : ∀ x i, i ∈ C x ↔ (eig x i : ℂ) ∈ ball c R)
    (hRank : ∀ x, (C x).card = r + 1) :
    let Q (z : Fin 3 → ℂ) := wannierGraphRiesz J (H z) c R
    let t := s ∩ {z | ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H z)}
    IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
    ∃ (W : Submodule ℂ E) (hW : FiniteDimensional ℂ W),
      letI := hW
      ∃ β : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W,
        (WannierThreeFaceFluxZero
          (fun p => wannierHilbertCompressedMatrix W β (Q (wannierGappedMomentum p))) ↔
          WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := by
  sorry

/-- A given analytic Bloch trivialization converts a covariant projector
to a strictly periodic one. If the trivialization is unitary on real
momenta, the transformed fibers are orthogonal and retain their rank. -/
theorem wannier_covariant_projector_localization_criterion {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (P U : (Fin 3 → ℂ) → E →L[ℂ] E)
    (τ : Fin 3 → (E →L[ℂ] E)ˣ)
    (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hP : AnalyticOnNhd ℂ P s) (hU : AnalyticOnNhd ℂ U s)
    (hUnit : ∀ z, IsUnit (U z))
    (hUnitary : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      star (U z) = Ring.inverse (U z))
    (hCov : ∀ z k,
      P (Function.update z k (z k + 2 * Real.pi)) =
        (τ k : E →L[ℂ] E) * P z * (↑((τ k)⁻¹) : E →L[ℂ] E))
    (hTriv : ∀ z k,
      U (Function.update z k (z k + 2 * Real.pi)) * (τ k : E →L[ℂ] E) = U z)
    (hFiber : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      P z * P z = P z ∧ IsSelfAdjoint (P z) ∧
        Module.finrank ℂ (P z).toLinearMap.range = r + 1) :
    let Q (z : Fin 3 → ℂ) := U z * P z * Ring.inverse (U z)
    (∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z) ∧
    ∃ (W : Submodule ℂ E) (hW : FiniteDimensional ℂ W),
      letI := hW
      ∃ β : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W,
        (WannierThreeFaceFluxZero
          (fun p => wannierHilbertCompressedMatrix W β (Q (wannierGappedMomentum p))) ↔
          WannierHilbertThreeDimensionalLocalization (r + 1) Q s) := by
  sorry

/-- The Riesz integral intertwines graph-domain and ambient changes of
coordinates. The total inverse convention also preserves this identity
where a graph map on the contour is singular. -/
theorem wannier_graph_riesz_covariance {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (J H H' : D →L[ℂ] E) (S : D ≃L[ℂ] D) (T : E ≃L[ℂ] E)
    (hJ : ∀ x, J (S x) = T (J x)) (hH : ∀ x, H' (S x) = T (H x))
    (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    wannierGraphRiesz J H' c R = T.arrowCongr T (wannierGraphRiesz J H c R) := sorry

/-- For a covariant analytic Hamiltonian on a common graph domain, a
given analytic Bloch trivialization that is unitary on real momentum
yields the compressed-flux criterion for localization of the enclosed
eigencluster in that periodic trivialization. -/
theorem wannier_covariant_graph_hamiltonian_localization_criterion {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (J : D →L[ℂ] E) (H : (Fin 3 → ℂ) → D →L[ℂ] E)
    (S : Fin 3 → D ≃L[ℂ] D) (T : Fin 3 → E ≃L[ℂ] E)
    (hInc : ∀ k x, J (S k x) = T k (J x))
    (hHCov : ∀ z k x,
      H (Function.update z k (z k + 2 * Real.pi)) (S k x) = T k (H z x))
    (U : (Fin 3 → ℂ) → E →L[ℂ] E)
    (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ H s) (hU : AnalyticOnNhd ℂ U s)
    (hUnit : ∀ z, IsUnit (U z))
    (hUnitary : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      star (U z) = Ring.inverse (U z))
    (hTriv : ∀ z k, U (Function.update z k (z k + 2 * Real.pi)) *
      (T k).toContinuousLinearMap = U z)
    (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hRes : ∀ (x : Fin 3 → ℝ), ∀ w ∈ sphere c R,
      WannierGraphInvertible (w • J - H (fun i => (x i : ℂ))))
    (b : (Fin 3 → ℝ) → HilbertBasis ι ℂ E) (u : (Fin 3 → ℝ) → ι → D)
    (eig : (Fin 3 → ℝ) → ι → ℝ)
    (hJ : ∀ x i, J (u x i) = b x i)
    (hEig : ∀ x i, H (fun k => (x k : ℂ)) (u x i) = (eig x i : ℂ) • b x i)
    (C : (Fin 3 → ℝ) → Finset ι)
    (hC : ∀ x i, i ∈ C x ↔ (eig x i : ℂ) ∈ ball c R)
    (hRank : ∀ x, (C x).card = r + 1) :
    let Q (z : Fin 3 → ℂ) := U z * wannierGraphRiesz J (H z) c R * Ring.inverse (U z)
    let t := s ∩ {z | ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H z)}
    IsOpen t ∧ (∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z) ∧
    ∃ (W : Submodule ℂ E) (hW : FiniteDimensional ℂ W),
      letI := hW
      ∃ β : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W,
        (WannierThreeFaceFluxZero
          (fun p => wannierHilbertCompressedMatrix W β (Q (wannierGappedMomentum p))) ↔
          WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := sorry

end Coelestis.SolidElectronic
