import CoelestisStatements.SolidElectronic.WannierIntrinsicLocalization
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected

/-!
# BS-15 · Local spectral contours and the periodic analytic projector

Local Riesz projections for the same real band agree on overlaps of balls
centered at real momenta. The identity theorem is applied on the complex line
from the real part of an overlap point to that point. The glued extension has
the required reciprocal periodicity.

Reference: Brouder, Panati, Calandra, Mourougane and Marzari,
*Exponential Localization of Wannier Functions in Insulators*, Phys. Rev. Lett.
98 (2007), 046402, p. 3, doi:10.1103/PhysRevLett.98.046402.
The real-sector uniqueness argument uses the identity theorem for analytic
functions. Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Metric Set Filter
open scoped Topology

/-- Real occupied projection defined by a finite selected set of orthonormal
eigenvectors. This definition uses only the real eigenspaces. -/
noncomputable def wannierRealOccupiedProjector {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis ι ℂ E) (C : Finset ι) : E →L[ℂ] E :=
  let W := Submodule.span ℂ (range (fun i : C => b i))
  letI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  W.starProjection

/-- Analytic extensions on real-centered balls glue uniquely on overlaps.
If the real family is reciprocal-periodic, the glued family can be chosen
periodic on all complex momenta and analytic on an open neighborhood of the
real slice. -/
theorem wannier_glue_periodic_analytic_real_balls {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (p : (Fin 3 → ℝ) → F) (a : Fin 3 → (Fin 3 → ℝ))
    (hPeriod : ∀ j, Function.Periodic p (a j))
    (hLocal : ∀ x : Fin 3 → ℝ, ∃ r : ℝ, 0 < r ∧ ∃ f : (Fin 3 → ℂ) → F,
      AnalyticOnNhd ℂ f (ball (fun i => (x i : ℂ)) r) ∧
      ∀ y : Fin 3 → ℝ, (fun i => (y i : ℂ)) ∈ ball (fun i => (x i : ℂ)) r →
        f (fun i => (y i : ℂ)) = p y) :
    ∃ (Q : (Fin 3 → ℂ) → F) (t : Set (Fin 3 → ℂ)), IsOpen t ∧
      (∀ x : Fin 3 → ℝ, (fun i => (x i : ℂ)) ∈ t) ∧
      AnalyticOnNhd ℂ Q t ∧
      (∀ j, Function.Periodic Q (fun i => (a j i : ℂ))) ∧
      (∀ x : Fin 3 → ℝ, Q (fun i => (x i : ℂ)) = p x) := by
  sorry

/-- Local graph-domain resolvent circles selecting one real spectral cluster
suffice for the intrinsic Wannier localization criterion. A fixed real energy
selection identifies the occupied cluster without matching eigenvector labels.
Graph covariance transports real eigenvalues and the local Riesz projector.
The Bloch trivialization then gives periodicity. Contour centers and radii
may vary. -/
theorem wannier_local_graph_contours_intrinsic_localization {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (J : D →L[ℂ] E) (H : (Fin 3 → ℂ) → D →L[ℂ] E)
    (U : (Fin 3 → ℂ) → E →L[ℂ] E)
    (S : Fin 3 → D ≃L[ℂ] D) (T : Fin 3 → E ≃L[ℂ] E)
    (hInc : ∀ j v, J (S j v) = T j (J v))
    (hCov : ∀ z j v,
      H (Function.update z j (z j + 2 * Real.pi)) (S j v) = T j (H z v))
    (hTriv : ∀ z j, U (Function.update z j (z j + 2 * Real.pi)) *
      (T j).toContinuousLinearMap = U z)
    (hH : ∀ z, AnalyticAt ℂ H z) (hU : ∀ z, AnalyticAt ℂ U z)
    (hUnit : ∀ z, IsUnit (U z))
    (hUnitary : ∀ x : Fin 3 → ℝ, let z := fun i => (x i : ℂ)
      star (U z) = Ring.inverse (U z))
    (b : (Fin 3 → ℝ) → HilbertBasis ι ℂ E) (u : (Fin 3 → ℝ) → ι → D)
    (eig : (Fin 3 → ℝ) → ι → ℝ) (C : (Fin 3 → ℝ) → Finset ι)
    (hJ : ∀ x i, J (u x i) = b x i)
    (hEig : ∀ x i, H (fun j => (x j : ℂ)) (u x i) = (eig x i : ℂ) • b x i)
    (hRank : ∀ x, (C x).card = r + 1)
    (occupiedEnergies : Set ℝ)
    (hSelect : ∀ x i, i ∈ C x ↔ eig x i ∈ occupiedEnergies)
    (hLocal : ∀ x : Fin 3 → ℝ, ∃ (c : ℂ) (R δ : ℝ), 0 < R ∧ 0 < δ ∧
      (∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H (fun i => (x i : ℂ)))) ∧
      ∀ y : Fin 3 → ℝ, (fun i => (y i : ℂ)) ∈ ball (fun i => (x i : ℂ)) δ →
        ∀ i, i ∈ C y ↔ (eig y i : ℂ) ∈ ball c R) :
    let p (x : Fin 3 → ℝ) :=
      let z := fun i => (x i : ℂ)
      U z * wannierRealOccupiedProjector (b x) (C x) * Ring.inverse (U z)
    ∃ (Q : (Fin 3 → ℂ) → E →L[ℂ] E) (t : Set (Fin 3 → ℂ)),
      IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
      (∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z) ∧
      (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t ∧ Q (fun j => (x j : ℂ)) = p x) ∧
      (WannierHilbertThreeFaceFluxZero (fun q => Q (wannierGappedMomentum q)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := by
  sorry

end Coelestis.SolidElectronic
