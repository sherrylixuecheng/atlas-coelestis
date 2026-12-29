import CoelestisStatements.SolidElectronic.WannierIntrinsicFlux
import CoelestisStatements.SolidElectronic.WannierHilbertLocalization
import CoelestisStatements.SolidElectronic.WannierBlochSchrodinger

/-!
# BS-15 · Intrinsic Hilbert-space Wannier localization criterion

The two compression maps intertwine the original and compressed ranges.
The three fluxes can therefore be computed in the original Hilbert space.
For the relation of the three first Chern numbers to exponential
Wannier localization, see Brouder et al., Phys. Rev. Lett. 98 (2007),
046402, doi:10.1103/physrevlett.98.046402, equations (4)–(6).
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex MeasureTheory Metric Set
open scoped Classical ContDiff InnerProduct

namespace Coelestis.SolidElectronic

/-- Vanishing of the occupied trace flux on each of the three unit
coordinate faces of a Hilbert projector in unit-period coordinates. -/
def WannierHilbertThreeFaceFluxZero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : ℝ × (ℝ × ℝ) → E →L[ℂ] E) : Prop :=
  (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature
    (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0 ∧
  (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature
    (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
  (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature
    (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0

/-- All three coordinate-face trace fluxes agree between the Hilbert
projector and each of its admissible finite compressions. -/
theorem wannier_hilbert_intrinsic_flux_zero_iff_compressed
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype ι] [DecidableEq ι] {r : ℕ}
    (P : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ))
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ P s)
    (hPer : ∀ z k, P (Function.update z k (z k + 2 * Real.pi)) = P z)
    (hFiber : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      P z * P z = P z ∧ Module.finrank ℂ (P z).toLinearMap.range = r + 1)
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] (b : OrthonormalBasis ι ℂ W)
    (hDefect : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      ‖P z * (1 - W.starProjection) * P z‖ < 1) :
    WannierHilbertThreeFaceFluxZero (fun p => P (wannierGappedMomentum p)) ↔
      WannierThreeFaceFluxZero (fun p => wannierHilbertCompressedMatrix W b (P (wannierGappedMomentum p))) := sorry

/-- Intrinsic three-face flux vanishing is equivalent to exponential
Hilbert-valued Wannier localization, without a chosen compression. -/
theorem wannier_hilbert_intrinsic_localization_iff_flux_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (P : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ P s)
    (hPer : ∀ z k, P (Function.update z k (z k + 2 * Real.pi)) = P z)
    (hFiber : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      P z * P z = P z ∧ IsSelfAdjoint (P z) ∧
        Module.finrank ℂ (P z).toLinearMap.range = r + 1) :
    WannierHilbertThreeFaceFluxZero (fun p => P (wannierGappedMomentum p)) ↔
      WannierHilbertThreeDimensionalLocalization (r + 1) P s := sorry

/-- The periodic Schrödinger core yields an intrinsic three-face
localization criterion in the explicit periodic Bloch trivialization,
under the real-fiber resolvent and eigencluster hypotheses. -/
theorem wannier_periodic_schrodinger_intrinsic_localization_criterion {ι : Type*} {r : ℕ}
    (μ : Measure (Fin 3 → unitInterval)) [IsFiniteMeasure μ]
    (V : (Fin 3 → ℝ) → ℂ) (hV : Continuous V) (c : ℂ) {R : ℝ} (hR : 0 < R) :
    let core := wannierPeriodicSchrodingerCore μ V hV
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let P := wannierSchrodingerMomentum core
    let H₀ := wannierSchrodingerHamiltonian core
    let H := wannierBlochGraphPolynomial J H₀ P
    ∀ (hRes : ∀ (x : Fin 3 → ℝ), ∀ w ∈ Metric.sphere c R,
        WannierGraphInvertible (w • J - H (fun i => (x i : ℂ))))
      (b : (Fin 3 → ℝ) → HilbertBasis ι ℂ (Lp ℂ 2 μ)) (u : (Fin 3 → ℝ) → ι → D)
      (eig : (Fin 3 → ℝ) → ι → ℝ)
      (hJ : ∀ x i, J (u x i) = b x i)
      (hEig : ∀ x i, H (fun j => (x j : ℂ)) (u x i) = (eig x i : ℂ) • b x i)
      (C : (Fin 3 → ℝ) → Finset ι)
      (hC : ∀ x i, i ∈ C x ↔ (eig x i : ℂ) ∈ Metric.ball c R)
      (hRank : ∀ x, (C x).card = r + 1),
    let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
    let Q (z : Fin 3 → ℂ) := U z * wannierGraphRiesz J (H z) c R * Ring.inverse (U z)
    let t := {z | ∀ w ∈ Metric.sphere c R, WannierGraphInvertible (w • J - H z)}
    Function.Injective J ∧ IsOpen t ∧
      (WannierHilbertThreeFaceFluxZero (fun p => Q (wannierGappedMomentum p)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := sorry

end Coelestis.SolidElectronic
