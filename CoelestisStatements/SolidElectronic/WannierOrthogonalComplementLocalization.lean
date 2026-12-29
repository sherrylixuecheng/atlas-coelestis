import CoelestisStatements.SolidElectronic.WannierCompositeLocalization
import CoelestisStatements.SolidElectronic.WannierCompositeFrameCurvature

/-!
# BS-15 · Removing a globally framed subbundle

An orthogonal splitting of a smooth Bloch projector splits its trace
curvature. The mixed contributions from the two blocks cancel under the
trace. A globally periodic orthonormal subframe has zero trace flux, so
its orthogonal complement carries the whole flux of the original band.
If the subframe leaves a rank-one complement, the three-dimensional
rank-one criterion constructs the last column. This gives a conditional
construction of a continuous composite frame from three zero fluxes.

The partial global subframe is supplied. This argument does not establish
its existence for an arbitrary smooth projector. For the projector
curvature formula see Brouder et al., Eq. (4),
https://doi.org/10.1103/PhysRevLett.98.046402. For the bundle interpretation
see Panati, https://arxiv.org/abs/math-ph/0601034.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix MeasureTheory Set
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- The projector trace of the derivative commutator is additive for an
orthogonal split, including the cancellation of the mixed terms. -/
theorem wannier_orthogonal_projector_curvature_trace_add {ι : Type*} [Fintype ι]
    (A B X Y U V : Matrix ι ι ℂ)
    (hA : A * A = A) (hB : B * B = B) (hAB : A * B = 0) (hBA : B * A = 0)
    (hX : X * A + A * X = X) (hY : Y * A + A * Y = Y)
    (hU : U * B + B * U = U) (hV : V * B + B * V = V)
    (hXU : X * B + A * U = 0) (hYV : Y * B + A * V = 0)
    (hUX : U * A + B * X = 0) (hVY : V * A + B * Y = 0) :
    Matrix.trace ((A + B) * ((X + U) * (Y + V) - (Y + V) * (X + U))) =
      Matrix.trace (A * (X * Y - Y * X)) + Matrix.trace (B * (U * V - V * U)) := by
  sorry

/-- The Berry trace curvature is additive for two smooth mutually orthogonal
projector families over a two-dimensional parameter plane. -/
theorem wannier_orthogonal_projector_curvature_add {ι : Type*} [Fintype ι]
    (A B : ℝ × ℝ → Matrix ι ι ℂ)
    (hDA : ∀ i j, Differentiable ℝ (fun p => A p i j))
    (hDB : ∀ i j, Differentiable ℝ (fun p => B p i j))
    (hA : ∀ p, A p * A p = A p) (hB : ∀ p, B p * B p = B p)
    (hAB : ∀ p, A p * B p = 0) (hBA : ∀ p, B p * A p = 0)
    (u v k : ℝ × ℝ) :
    wannierProjectorTraceCurvature (fun p => A p + B p) u v k =
      wannierProjectorTraceCurvature A u v k + wannierProjectorTraceCurvature B u v k := by
  sorry

/-- Removing a framed subspace of dimension `r` from an orthogonal
projector of rank `r+1` leaves an orthogonal rank-one projector. -/
theorem wannier_orthogonal_rank_one_remainder {ι : Type*} [Fintype ι] {r : ℕ}
    (P : Matrix ι ι ℂ) (U : Matrix ι (Fin r) ℂ)
    (hP : P.IsHermitian) (hPP : P * P = P) (hRank : P.rank = r + 1)
    (hU : Uᴴ * U = 1) (hFix : P * U = U) :
    let A := U * Uᴴ
    let B := P - A
    B.IsHermitian ∧ B * B = B ∧ B.rank = 1 ∧ A * B = 0 ∧ B * A = 0 := by
  sorry

/-- The complementary line has the same integrated curvature as the
original projector when the removed columns form a smooth periodic frame. -/
theorem wannier_remainder_face_flux_eq {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × ℝ → Matrix ι ι ℂ) (U : ℝ × ℝ → Matrix ι (Fin r) ℂ)
    (hP : ContDiff ℝ 2 P) (hU : ContDiff ℝ 2 U)
    (hPH : ∀ p, (P p).IsHermitian) (hPP : ∀ p, P p * P p = P p)
    (hRank : ∀ p, (P p).rank = r + 1)
    (hUO : ∀ p, (U p)ᴴ * U p = 1) (hFix : ∀ p, P p * U p = U p)
    (hX : ∀ y, U (0, y) = U (1, y)) (hY : ∀ x, U (x, 0) = U (x, 1)) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
      wannierProjectorTraceCurvature (fun p => P p - U p * (U p)ᴴ) (1, 0) (0, 1) k) =
    ∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature P (1, 0) (0, 1) k := by
  sorry

/-- Quotient of the unit momentum coordinates onto the three-torus. -/
def wannierUnitThreeTorus (p : ℝ × (ℝ × ℝ)) :
    UnitAddCircle × (UnitAddCircle × UnitAddCircle) := (p.1, p.2.1, p.2.2)

/-- A smooth global orthonormal partial frame with a one-dimensional
complement extends to a continuous full frame if all three projector
trace fluxes vanish. -/
theorem wannier_composite_section_of_codimension_one {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hPerX : ∀ y z, Function.Periodic (fun x => P (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => P (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => P (x, y, z)) 1)
    (u : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), Matrix ι (Fin r) ℂ))
    (hu : ContDiff ℝ 2 (fun p => u (wannierUnitThreeTorus p)))
    (hOrtho : ∀ p, (u (wannierUnitThreeTorus p))ᴴ * u (wannierUnitThreeTorus p) = 1)
    (hFix : ∀ p, P p * u (wannierUnitThreeTorus p) = u (wannierUnitThreeTorus p))
    (hFluxX : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0)
    (hFluxY : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0)
    (hFluxZ : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) :
    ∃ v : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), Matrix ι (Fin (r + 1)) ℂ),
      ∀ p, let V := v (wannierUnitThreeTorus p)
        Vᴴ * V = 1 ∧ P p * V = V := by
  sorry

/-- Under a compatible full holomorphic extension, the completed frame has
a common three-dimensional exponential Wannier bound. -/
theorem wannier_composite_localization_of_codimension_one {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hPerX : ∀ y z, Function.Periodic (fun x => P (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => P (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => P (x, y, z)) 1)
    (u : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), Matrix ι (Fin r) ℂ))
    (hu : ContDiff ℝ 2 (fun p => u (wannierUnitThreeTorus p)))
    (hOrtho : ∀ p, (u (wannierUnitThreeTorus p))ᴴ * u (wannierUnitThreeTorus p) = 1)
    (hFix : ∀ p, P p * u (wannierUnitThreeTorus p) = u (wannierUnitThreeTorus p))
    (hFluxX : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0)
    (hFluxY : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0)
    (hFluxZ : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0)
    (H : (Fin 3 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => H z i j) s)
    (hPer : ∀ (z : Fin 3 → ℂ) j, H (Function.update z j (z j + 2 * Real.pi)) = H z)
    (hCompat : ∀ x : Fin 3 → ℝ,
      P (x 0 / (2 * Real.pi), x 1 / (2 * Real.pi), x 2 / (2 * Real.pi)) = H (fun j => x j)) :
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
