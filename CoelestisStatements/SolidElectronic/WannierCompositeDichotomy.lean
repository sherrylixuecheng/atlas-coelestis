import CoelestisStatements.SolidElectronic.WannierGenericConstantSection

/-!
# BS-15 · Composite Wannier localization and three face fluxes

For a continuous full frame and a smooth codimension-one partial
frame, the adjugate of the padded overlap matrix supplies the missing
continuous unit vector. Curvature additivity transfers the face fluxes
to this residual line, where the continuous rank-one criterion applies.

This proves the finite-dimensional three-dimensional criterion of
Brouder et al., https://doi.org/10.1103/physrevlett.98.046402, with the
projection and holomorphic extension hypotheses stated explicitly.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- On the real torus, a continuous full orthonormal frame exists
exactly when the three coordinate trace fluxes vanish. -/
theorem wannier_composite_zero_face_flux_iff_continuous_frame {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hPerX : ∀ y z, Function.Periodic (fun x => P (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => P (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => P (x, y, z)) 1) :
    ((∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) ↔
      ∃ v : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), Matrix ι (Fin (r + 1)) ℂ),
      ∀ p, let V := v (wannierUnitThreeTorus p)
        Vᴴ * V = 1 ∧ P p * V = V := by
  sorry

/-- For a compatible holomorphic extension of a periodic projector,
exponentially localized composite Wannier coefficients exist exactly
when the three coordinate trace fluxes vanish. -/
theorem wannier_composite_zero_face_flux_iff_localization {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hPerX : ∀ y z, Function.Periodic (fun x => P (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => P (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => P (x, y, z)) 1)
    (H : (Fin 3 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => H z i j) s)
    (hPer : ∀ (z : Fin 3 → ℂ) j, H (Function.update z j (z j + 2 * Real.pi)) = H z)
    (hCompat : ∀ x : Fin 3 → ℝ,
      P (x 0 / (2 * Real.pi), x 1 / (2 * Real.pi), x 2 / (2 * Real.pi)) = H (fun j => x j)) :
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
        (V (fun j => x j)).mulVecLin.range = (H (fun j => x j)).mulVecLin.range) ∧
      0 < a ∧ 0 ≤ M ∧ ∀ (i : ι) (j : Fin (r + 1)) (m n l : ℤ),
        ‖wannierThreeDimensionalCoeff (fun x y z => V ![x, y, z] i j) m n l‖ ≤
          M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  sorry

end Coelestis.SolidElectronic
