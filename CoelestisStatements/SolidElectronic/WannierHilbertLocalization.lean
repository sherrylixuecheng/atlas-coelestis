import CoelestisStatements.SolidElectronic.WannierHilbertFrameLift
import CoelestisStatements.SolidElectronic.WannierTwoDimensionalCompositeDichotomy

/-!
# BS-15 · Hilbert-space localization from finite compression

A uniformly injective finite compression gives a finite-dimensional
analytic projector. Apply the matrix localization criterion in an
orthonormal basis of that space, and lift its frame by the inverse
compression. The reverse direction compresses and normalizes a
Hilbert-space frame to recover a continuous frame on the torus.

The fluxes here are those of the compressed matrix projector. For the
analytic Bloch-frame criterion see Brouder et al.,
https://doi.org/10.1103/physrevlett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Matrix MeasureTheory Metric Set Topology
open scoped BigOperators Classical InnerProduct Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- The three coordinate-face trace fluxes of a matrix projector. -/
def WannierThreeFaceFluxZero {ι : Type*} [Fintype ι]
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) : Prop :=
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0

/-- The reduced projection in a fixed orthonormal basis of the compression. -/
noncomputable def wannierHilbertCompressedMatrix {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype ι] [DecidableEq ι]
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] (b : OrthonormalBasis ι ℂ W)
    (P : E →L[ℂ] E) : Matrix ι ι ℂ :=
  LinearMap.toMatrixOrthonormal b
    ((W.orthogonalProjectionOnto ∘L P) ∘L wannierHilbertInverseCompression W P).toLinearMap

/-- A periodic holomorphic Hilbert-valued Bloch frame with a common
exponential bound on all of its Wannier coefficients. -/
def WannierHilbertThreeDimensionalLocalization {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (r : ℕ)
    (P : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ)) : Prop :=
  ∃ (V : Fin r → (Fin 3 → ℂ) → E) (t : Set (Fin 3 → ℂ)) (a M : ℝ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ j, DifferentiableOn ℂ (V j) t) ∧
      (∀ j z k, V j (Function.update z k (z k + 2 * Real.pi)) = V j z) ∧
      (∀ x : Fin 3 → ℝ, Orthonormal ℂ (fun j => V j (fun k => (x k : ℂ))) ∧
        Submodule.span ℂ (range (fun j => V j (fun k => (x k : ℂ)))) =
          (P (fun k => (x k : ℂ))).toLinearMap.range) ∧
      0 < a ∧ 0 ≤ M ∧ ∀ (j : Fin r) (m n l : ℤ),
        ‖wannierHilbertThreeDimensionalCoeff (fun x y z => V j ![x, y, z]) m n l‖ ≤
          M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|))

/-- Two Bochner Fourier integrations for a Hilbert-valued Bloch frame. -/
noncomputable def wannierHilbertTwoDimensionalCoeff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : ℂ → ℂ → E) (m n : ℤ) : E :=
  wannierHilbertStripCoeff (fun y => wannierHilbertStripCoeff (fun x => U x y) m) n

/-- A periodic holomorphic Hilbert-valued frame with two-dimensional
exponential Wannier decay. -/
def WannierHilbertTwoDimensionalLocalization {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (r : ℕ)
    (P : ℂ × ℂ → E →L[ℂ] E) (s : Set (ℂ × ℂ)) : Prop :=
  ∃ (V : Fin r → ℂ × ℂ → E) (t : Set (ℂ × ℂ)) (a M : ℝ),
    IsOpen t ∧ t ⊆ s ∧ (∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ t) ∧
    (∀ j, DifferentiableOn ℂ (V j) t) ∧
    (∀ j y, Function.Periodic (fun x => V j (x, y)) (2 * Real.pi : ℂ)) ∧
    (∀ j x, Function.Periodic (fun y => V j (x, y)) (2 * Real.pi : ℂ)) ∧
    (∀ x y : ℝ, Orthonormal ℂ (fun j => V j (x, y)) ∧
      Submodule.span ℂ (range (fun j => V j (x, y))) = (P (x, y)).toLinearMap.range) ∧
    0 < a ∧ 0 ≤ M ∧ ∀ (j : Fin r) (m n : ℤ),
      ‖wannierHilbertTwoDimensionalCoeff (fun x y => V j (x, y)) m n‖ ≤
        M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)|))

/-- Given a uniformly admissible compression, its three coordinate fluxes
vanish exactly when the original Hilbert-space band is localized. -/
theorem wannier_hilbert_localization_iff_compressed_flux_zero
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype ι] [DecidableEq ι] {r : ℕ}
    (P : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ P s)
    (hPer : ∀ z k, P (Function.update z k (z k + 2 * Real.pi)) = P z)
    (hFiber : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      P z * P z = P z ∧ IsSelfAdjoint (P z) ∧
        Module.finrank ℂ (P z).toLinearMap.range = r + 1)
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] (b : OrthonormalBasis ι ℂ W)
    (hDefect : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      ‖P z * (1 - W.starProjection) * P z‖ < 1) :
    WannierThreeFaceFluxZero (fun p => wannierHilbertCompressedMatrix W b (P (wannierGappedMomentum p))) ↔
      WannierHilbertThreeDimensionalLocalization (r + 1) P s := by
  sorry

/-- Compactness of a real fundamental cell supplies a finite compression.
The resulting flux criterion requires no externally chosen compression. -/
theorem wannier_hilbert_localization_finite_flux_criterion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {r : ℕ}
    (P : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ P s)
    (hPer : ∀ z k, P (Function.update z k (z k + 2 * Real.pi)) = P z)
    (hFiber : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      P z * P z = P z ∧ IsSelfAdjoint (P z) ∧
        Module.finrank ℂ (P z).toLinearMap.range = r + 1)
    : ∃ (W : Submodule ℂ E) (hW : FiniteDimensional ℂ W),
      letI := hW
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W,
        (∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
          ‖P z * (1 - W.starProjection) * P z‖ < 1) ∧
        (WannierThreeFaceFluxZero (fun p => wannierHilbertCompressedMatrix W b (P (wannierGappedMomentum p))) ↔
          WannierHilbertThreeDimensionalLocalization (r + 1) P s) := by
  sorry

/-- Simultaneous vanishing of the compressed face fluxes is independent
of the admissible finite compression and the orthonormal coordinates. -/
theorem wannier_hilbert_compressed_flux_vanishing_independent
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {r : ℕ}
    (P : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ P s)
    (hPer : ∀ z k, P (Function.update z k (z k + 2 * Real.pi)) = P z)
    (hFiber : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      P z * P z = P z ∧ IsSelfAdjoint (P z) ∧
        Module.finrank ℂ (P z).toLinearMap.range = r + 1)
    (W₁ W₂ : Submodule ℂ E) [FiniteDimensional ℂ W₁] [FiniteDimensional ℂ W₂]
    (b₁ : OrthonormalBasis ι ℂ W₁) (b₂ : OrthonormalBasis κ ℂ W₂)
    (hD₁ : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      ‖P z * (1 - W₁.starProjection) * P z‖ < 1)
    (hD₂ : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      ‖P z * (1 - W₂.starProjection) * P z‖ < 1) :
    WannierThreeFaceFluxZero (fun p => wannierHilbertCompressedMatrix W₁ b₁ (P (wannierGappedMomentum p))) ↔
      WannierThreeFaceFluxZero (fun p => wannierHilbertCompressedMatrix W₂ b₂ (P (wannierGappedMomentum p))) := by
  sorry

/-- A fixed finite-dimensional compression exists for a periodic Hilbert
band in two dimensions, and its single face flux is an exact localization
criterion. -/
theorem wannier_hilbert_two_dimensional_finite_flux_criterion {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (P : ℂ × ℂ → E →L[ℂ] E) (s : Set (ℂ × ℂ)) (hs : IsOpen s)
    (hReal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ P s)
    (hX : ∀ y, Function.Periodic (fun x => P (x, y)) (2 * Real.pi : ℂ))
    (hY : ∀ x, Function.Periodic (fun y => P (x, y)) (2 * Real.pi : ℂ))
    (hFiber : ∀ x y : ℝ, P (x, y) * P (x, y) = P (x, y) ∧ IsSelfAdjoint (P (x, y)) ∧
      Module.finrank ℂ (P (x, y)).toLinearMap.range = r + 1) :
    ∃ (W : Submodule ℂ E) (hW : FiniteDimensional ℂ W),
      letI := hW
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W,
        (∀ x y : ℝ, ‖P (x, y) * (1 - W.starProjection) * P (x, y)‖ < 1) ∧
        ((∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
          (fun k => wannierHilbertCompressedMatrix W b (P (↑(2 * Real.pi * k.1), ↑(2 * Real.pi * k.2))))
          (1, 0) (0, 1) k) = 0 ↔ WannierHilbertTwoDimensionalLocalization (r + 1) P s) := by
  sorry

end Coelestis.SolidElectronic
