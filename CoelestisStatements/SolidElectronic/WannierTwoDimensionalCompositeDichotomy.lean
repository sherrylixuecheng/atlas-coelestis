import CoelestisStatements.SolidElectronic.WannierGappedHamiltonian
import CoelestisStatements.SolidElectronic.WannierJointStripLocalization

/-!
# BS-15 · Composite Wannier localization in two dimensions

Extend a two-dimensional band constantly along a third momentum
coordinate. Only the original coordinate face can carry curvature flux.
The continuous equivalence descends by restriction, and the holomorphic
frame on the real slice gives uniform two-dimensional Fourier decay.

For the Chern and localization criterion see Brouder et al.,
https://doi.org/10.1103/physrevlett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Matrix MeasureTheory Metric Set Topology
open scoped BigOperators Classical ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- A periodic holomorphic composite Bloch frame with a common exponential
bound for all its two-dimensional Wannier coefficients. -/
def WannierTwoDimensionalCompositeLocalization {ι : Type*} [Fintype ι] (r : ℕ)
    (H : ℂ × ℂ → Matrix ι ι ℂ) (s : Set (ℂ × ℂ)) : Prop :=
  ∃ (V : ℂ × ℂ → Matrix ι (Fin r) ℂ) (t : Set (ℂ × ℂ)) (a M : ℝ),
    IsOpen t ∧ t ⊆ s ∧ (∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ t) ∧
    (∀ i j, DifferentiableOn ℂ (fun z => V z i j) t) ∧
    (∀ y, Function.Periodic (fun x => V (x, y)) (2 * Real.pi : ℂ)) ∧
    (∀ x, Function.Periodic (fun y => V (x, y)) (2 * Real.pi : ℂ)) ∧
    (∀ x y : ℝ, (V (x, y))ᴴ * V (x, y) = 1 ∧
      (V (x, y)).mulVecLin.range = (H (x, y)).mulVecLin.range) ∧
    0 < a ∧ 0 ≤ M ∧ ∀ (i : ι) (j : Fin r) (m n : ℤ),
      ‖wannierTwoDimensionalCoeff (fun z w => V (z, w) i j) m n‖ ≤
        M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)|))

/-- Zero trace flux characterizes a continuous full orthonormal frame on
the two-torus, at any positive finite rank. -/
theorem wannier_two_dimensional_zero_flux_iff_continuous_frame {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × ℝ → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hX : ∀ y, Function.Periodic (fun x => P (x, y)) 1)
    (hY : ∀ x, Function.Periodic (fun y => P (x, y)) 1) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature P (1, 0) (0, 1) k) = 0 ↔
      ∃ v : C(UnitAddCircle × UnitAddCircle, Matrix ι (Fin (r + 1)) ℂ),
        ∀ p : ℝ × ℝ, let V := v (p.1, p.2)
          Vᴴ * V = 1 ∧ P p * V = V := by
  sorry

/-- For a compatible periodic holomorphic extension, zero trace flux on
the two-torus characterizes exponential localization of a composite band. -/
theorem wannier_two_dimensional_zero_flux_iff_localization {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × ℝ → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hX : ∀ y, Function.Periodic (fun x => P (x, y)) 1)
    (hY : ∀ x, Function.Periodic (fun y => P (x, y)) 1)
    (H : ℂ × ℂ → Matrix ι ι ℂ) (s : Set (ℂ × ℂ)) (hs : IsOpen s)
    (hReal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => H z i j) s)
    (hHX : ∀ y, Function.Periodic (fun x => H (x, y)) (2 * Real.pi : ℂ))
    (hHY : ∀ x, Function.Periodic (fun y => H (x, y)) (2 * Real.pi : ℂ))
    (hCompat : ∀ x y : ℝ,
      P (x / (2 * Real.pi), y / (2 * Real.pi)) = H (x, y)) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature P (1, 0) (0, 1) k) = 0 ↔
      WannierTwoDimensionalCompositeLocalization (r + 1) H s := by
  sorry

/-- The two-dimensional finite-orbital Hamiltonian criterion for bands
selected by a common spectral circle. -/
theorem wannier_two_dimensional_gapped_localization_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (H : ℂ × ℂ → Matrix ι ι ℂ) (s : Set (ℂ × ℂ)) (hs : IsOpen s)
    (hReal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ s)
    (hHol : ∀ i j, AnalyticOnNhd ℂ (fun z => H z i j) s)
    (hX : ∀ y, Function.Periodic (fun x => H (x, y)) (2 * Real.pi : ℂ))
    (hY : ∀ x, Function.Periodic (fun y => H (x, y)) (2 * Real.pi : ℂ))
    (hHerm : ∀ x y : ℝ, (H (x, y)).IsHermitian)
    (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hGap : ∀ (x y : ℝ) i, ((hHerm x y).eigenvalues i : ℂ) ∉ sphere c R)
    (hOcc : ∀ x y : ℝ, Fintype.card {i // ((hHerm x y).eigenvalues i : ℂ) ∈ ball c R} = r + 1) :
    let Q (z : ℂ × ℂ) := wannierRieszProjector c R (H z)
    let P (p : ℝ × ℝ) := Q (↑(2 * Real.pi * p.1), ↑(2 * Real.pi * p.2))
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature P (1, 0) (0, 1) k) = 0 ↔
      WannierTwoDimensionalCompositeLocalization (r + 1) Q s := by
  sorry

/-- The two-dimensional localization criterion below a fixed Fermi cut,
starting from a common strict lower bound and a fixed occupied rank. -/
theorem wannier_two_dimensional_fermi_cut_localization_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (H : ℂ × ℂ → Matrix ι ι ℂ) (s : Set (ℂ × ℂ)) (hs : IsOpen s)
    (hReal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ s)
    (hHol : ∀ i j, AnalyticOnNhd ℂ (fun z => H z i j) s)
    (hX : ∀ y, Function.Periodic (fun x => H (x, y)) (2 * Real.pi : ℂ))
    (hY : ∀ x, Function.Periodic (fun y => H (x, y)) (2 * Real.pi : ℂ))
    (hHerm : ∀ x y : ℝ, (H (x, y)).IsHermitian)
    (L μ : ℝ) (hLμ : L < μ)
    (hAbove : ∀ (x y : ℝ) i, L < (hHerm x y).eigenvalues i)
    (hGap : ∀ (x y : ℝ) i, (hHerm x y).eigenvalues i ≠ μ)
    (hOcc : ∀ x y : ℝ, Fintype.card {i // (hHerm x y).eigenvalues i < μ} = r + 1) :
    let c : ℂ := ((L + μ) / 2 : ℝ)
    let R : ℝ := (μ - L) / 2
    let Q (z : ℂ × ℂ) := wannierRieszProjector c R (H z)
    let P (p : ℝ × ℝ) := Q (↑(2 * Real.pi * p.1), ↑(2 * Real.pi * p.2))
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature P (1, 0) (0, 1) k) = 0 ↔
      WannierTwoDimensionalCompositeLocalization (r + 1) Q s := by
  sorry

end Coelestis.SolidElectronic
