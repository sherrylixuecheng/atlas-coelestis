import CoelestisStatements.SolidElectronic.WannierCompositeDichotomy
import CoelestisShared.FiniteMatrixRieszProjector
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Matrix.Spectrum

/-!
# BS-15 · The spectral projector of a gapped periodic Bloch matrix

A common spectral circle selects an isolated cluster of finite-dimensional
Bloch bands. The resolvent integral is smooth as a function of the matrix
on the open set where the circle avoids the spectrum. The Hermitian
spectral theorem and the scalar Cauchy integral identify its range.

For the role of the analytic band projector in Wannier localization, see
Brouder et al., https://doi.org/10.1103/physrevlett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Matrix MeasureTheory Metric Set Topology
open scoped BigOperators Classical ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- Convert period-one momentum coordinates to the real angular locus. -/
noncomputable def wannierGappedMomentum (p : ℝ × (ℝ × ℝ)) : Fin 3 → ℂ :=
  ![((2 * Real.pi * p.1 : ℝ) : ℂ), ((2 * Real.pi * p.2.1 : ℝ) : ℂ),
    ((2 * Real.pi * p.2.2 : ℝ) : ℂ)]

/-- For a finite periodic analytic Hamiltonian with a common gapped spectral
circle, the three fluxes of the isolated band vanish exactly when the band
has an orthonormal periodic Bloch frame with exponential Wannier decay. -/
theorem wannier_gapped_hamiltonian_localization_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (H : (Fin 3 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, AnalyticOnNhd ℂ (fun z => H z i j) s)
    (hPer : ∀ (z : Fin 3 → ℂ) j, H (Function.update z j (z j + 2 * Real.pi)) = H z)
    (hHerm : ∀ x : Fin 3 → ℝ, (H (fun j => x j)).IsHermitian)
    (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hGap : ∀ (x : Fin 3 → ℝ) i, ((hHerm x).eigenvalues i : ℂ) ∉ sphere c R)
    (hOcc : ∀ x : Fin 3 → ℝ, Fintype.card {i // ((hHerm x).eigenvalues i : ℂ) ∈ ball c R} = r + 1) :
    let Q (z : Fin 3 → ℂ) := wannierRieszProjector c R (H z)
    let P (p : ℝ × (ℝ × ℝ)) := Q (wannierGappedMomentum p)
    ((∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) ↔
      ∃ (V : (Fin 3 → ℂ) → Matrix ι (Fin (r + 1)) ℂ) (t : Set (Fin 3 → ℂ)) (a M : ℝ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ i k, DifferentiableOn ℂ (fun z => V z i k) t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      (∀ x : Fin 3 → ℝ, (V (fun j => x j))ᴴ * V (fun j => x j) = 1 ∧
        (V (fun j => x j)).mulVecLin.range = (Q (fun j => x j)).mulVecLin.range) ∧
      0 < a ∧ 0 ≤ M ∧ ∀ (i : ι) (j : Fin (r + 1)) (m n l : ℤ),
        ‖wannierThreeDimensionalCoeff (fun x y z => V ![x, y, z] i j) m n l‖ ≤
          M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  sorry


/-- For bands below a fixed Fermi cut, a strict common lower bound
and exclusion of the cut from every real spectrum supply the Riesz
circle used in the localization criterion. -/
theorem wannier_fermi_cut_wannier_localization_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (H : (Fin 3 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, AnalyticOnNhd ℂ (fun z => H z i j) s)
    (hPer : ∀ (z : Fin 3 → ℂ) j, H (Function.update z j (z j + 2 * Real.pi)) = H z)
    (hHerm : ∀ x : Fin 3 → ℝ, (H (fun j => x j)).IsHermitian)
    (L μ : ℝ) (hLμ : L < μ)
    (hAbove : ∀ (x : Fin 3 → ℝ) i, L < (hHerm x).eigenvalues i)
    (hGap : ∀ (x : Fin 3 → ℝ) i, (hHerm x).eigenvalues i ≠ μ)
    (hOcc : ∀ x : Fin 3 → ℝ, Fintype.card {i // (hHerm x).eigenvalues i < μ} = r + 1) :
    let c : ℂ := ((L + μ) / 2 : ℝ)
    let R : ℝ := (μ - L) / 2
    let Q (z : Fin 3 → ℂ) := wannierRieszProjector c R (H z)
    let P (p : ℝ × (ℝ × ℝ)) := Q (wannierGappedMomentum p)
    ((∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) ↔
      ∃ (V : (Fin 3 → ℂ) → Matrix ι (Fin (r + 1)) ℂ) (t : Set (Fin 3 → ℂ)) (a M : ℝ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ i k, DifferentiableOn ℂ (fun z => V z i k) t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      (∀ x : Fin 3 → ℝ, (V (fun j => x j))ᴴ * V (fun j => x j) = 1 ∧
        (V (fun j => x j)).mulVecLin.range = (Q (fun j => x j)).mulVecLin.range) ∧
      0 < a ∧ 0 ≤ M ∧ ∀ (i : ι) (j : Fin (r + 1)) (m n l : ℤ),
        ‖wannierThreeDimensionalCoeff (fun x y z => V ![x, y, z] i j) m n l‖ ≤
          M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  sorry

end Coelestis.SolidElectronic
