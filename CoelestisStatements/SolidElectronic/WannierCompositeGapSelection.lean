import CoelestisStatements.SolidElectronic.WannierCompositePhysicalLocalization
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.Compactness.Paracompact

/-!
# BS-15 · Periodic gap selection for a composite Schrödinger cluster

A cut is in the gap at a given spectral ordinal if it is no eigenvalue
and the span of eigenvectors strictly below it has the prescribed dimension.
For a compact-resolvent fiber, the cuts at one ordinal form a convex set and
every admissible constant cut remains admissible locally. Reciprocal graph
covariance makes these sets descend to the Brillouin torus. A partition of
unity there supplies continuous periodic cuts at the two prescribed ordinals.

Reference: Brouder, Panati, Calandra, Mourougane and Marzari,
*Exponential Localization of Wannier Functions in Insulators*, Phys. Rev. Lett.
98 (2007), 046402, p. 3, doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Complex Set Metric Filter MeasureTheory
open scoped Classical InnerProduct Topology

/-- A basis-independent lower spectral subspace of a graph fiber. -/
def wannierBelowFiber {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J A : D →L[ℂ] E) (cut : ℝ) : Submodule ℂ E :=
  Submodule.span ℂ {f | ∃ (d : ℝ) (v : D), d < cut ∧ J v = f ∧ A v = (d : ℂ) • J v}

/-- The cut is no eigenvalue and the lower spectral subspace has the given
dimension. For the lower-bounded compact-resolvent fibers below, this is
the number of lower eigenvalues counting multiplicity. -/
def WannierOrdinalGap {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J A : D →L[ℂ] E) (n : ℕ) (cut : ℝ) : Prop :=
  (∀ v, J v ≠ 0 → A v ≠ (cut : ℂ) • J v) ∧
    Module.finrank ℂ (wannierBelowFiber J A cut) = n

/-- Convex admissible sets with locally admissible constants and reciprocal
periods have a continuous periodic selection. The partition of unity is
taken on the Brillouin torus. -/
theorem wannier_periodic_convex_gap_selection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : (ι → ℝ) → Set ℝ) (hConvex : ∀ x, Convex ℝ (G x))
    (hPeriod : ∀ j, Function.Periodic G (Pi.single j (2 * Real.pi)))
    (hLocal : ∀ x, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ G y) :
    ∃ f : (ι → ℝ) → ℝ, Continuous f ∧
      (∀ j, Function.Periodic f (Pi.single j (2 * Real.pi))) ∧ ∀ x, f x ∈ G x := by
  sorry

/-- With complete compact-resolvent spectral data, an ordinal gap at a point
persists locally with the very same constant cut. The admissible cuts at
each point are convex. -/
theorem wannier_ordinal_gap_geometry {D E ι X : Type*} [TopologicalSpace X]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : D →L[ℂ] E) (A : X → D →L[ℂ] E) (hA : Continuous A)
    (hInj : Function.Injective J)
    (hSym : ∀ x u v, inner ℂ (A x u) (J v) = inner ℂ (J u) (A x v))
    (w : ℂ) (B : X → E →L[ℂ] D)
    (hL : ∀ x, B x ∘L (w • J - A x) = 1)
    (hR : ∀ x, (w • J - A x) ∘L B x = 1)
    (hCompact : ∀ x, IsCompactOperator (J ∘L B x))
    (b : X → HilbertBasis ι ℂ E) (u : X → ι → D) (eig : X → ι → ℝ)
    (hJ : ∀ x i, J (u x i) = b x i) (hEig : ∀ x i, A x (u x i) = (eig x i : ℂ) • b x i)
    (L : ℝ) (hLower : ∀ x i, L ≤ eig x i) :
    let C (x : X) (c : ℝ) := (wannier_fermi_occupied_finite J (A x) w (B x) (hL x) (hCompact x)
      (b x) (u x) (eig x) (hJ x) (hEig x) L c (hLower x)).toFinset
    (∀ x c, Module.finrank ℂ (wannierBelowFiber J (A x) c) = (C x c).card) ∧
    (∀ x n, Convex ℝ {c | WannierOrdinalGap J (A x) n c}) ∧
    (∀ x n c, WannierOrdinalGap J (A x) n c → ∀ᶠ y in 𝓝 x, WannierOrdinalGap J (A y) n c) := by
  sorry

/-- A block of consecutive bands isolated at each real momentum by cuts at
two fixed ordinals has the intrinsic three-dimensional Wannier localization
criterion. Arbitrary pointwise cuts suffice. The two threshold functions and
the common positive cluster rank are obtained in the proof. -/
theorem wannier_real_periodic_schrodinger_ordinal_cluster_localization
    (V : (Fin 3 → ℝ) → ℝ) (hV : Continuous V)
    (n₁ n₂ : ℕ) (hn : n₁ < n₂) :
    let μ := wannierFourierCellMeasure
    let V₀ := fun x => (V x : ℂ)
    let hV₀ := Complex.continuous_ofReal.comp hV
    let core := wannierPeriodicSchrodingerCore μ V₀ hV₀
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let H := wannierBlochGraphPolynomial J (wannierSchrodingerHamiltonian core)
      (wannierSchrodingerMomentum core)
    let A (x : Fin 3 → ℝ) := H (fun i => (x i : ℂ))
    ∀ (hIsolated : ∀ x, (∃ c, WannierOrdinalGap J (A x) n₁ c) ∧
      (∃ c, WannierOrdinalGap J (A x) n₂ c)),
    let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
    ∃ (α β : (Fin 3 → ℝ) → ℝ) (r : ℕ)
      (Q : (Fin 3 → ℂ) → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (t : Set (Fin 3 → ℂ)),
      Continuous α ∧ Continuous β ∧
      (∀ j, Function.Periodic α (Pi.single j (2 * Real.pi))) ∧
      (∀ j, Function.Periodic β (Pi.single j (2 * Real.pi))) ∧
      (∀ x, WannierOrdinalGap J (A x) n₁ (α x) ∧ WannierOrdinalGap J (A x) n₂ (β x) ∧ α x < β x) ∧
      IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
      (∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z) ∧
      (∀ x : Fin 3 → ℝ, let z := fun i => (x i : ℂ)
        z ∈ t ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ x : Fin 3 → ℝ, let z := fun i => (x i : ℂ)
        Module.finrank ℂ (Q z).toLinearMap.range = r + 1) ∧
      (WannierHilbertThreeFaceFluxZero (fun q => Q (wannierGappedMomentum q)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := by
  sorry

end Coelestis.SolidElectronic
