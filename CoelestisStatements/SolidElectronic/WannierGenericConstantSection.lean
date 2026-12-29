import CoelestisStatements.SolidElectronic.WannierOrthogonalComplementLocalization
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# BS-15 · A generic constant seed for three-dimensional bands of complex rank at least two

At any momentum a complex matrix of rank at least two has a nonzero
two-by-two minor. On each minor chart, Cramer's rule reconstructs the
two pivot coordinates of a vector in the kernel from its remaining
coordinates. Two complex input coordinates can hold the three real
momentum parameters and one unused real parameter. The resulting
equal-dimensional map has a singular derivative everywhere on its
chart, since it ignores the unused imaginary coordinate. Sard's
fixed-dimension result gives Haar measure zero for each image. A finite
union contains all seeds that are killed at some momentum.

For an idempotent periodic family, projection and normalization of a
seed outside this union supply a global smooth periodic unit section.
This is the dimension-three nonvanishing step. For the low-dimensional
Bloch-bundle obstruction and the topological rank reduction see Panati,
https://arxiv.org/abs/math-ph/0601034.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- A differentiable matrix family on three real coordinates with
complex rank at least two admits a constant vector that avoids every kernel. -/
theorem wannier_exists_constant_seed_avoiding_all_kernels {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ)
    (hDiff : ∀ i j, Differentiable ℝ (fun p => Q p i j))
    (hRank : ∀ p, 2 ≤ (Q p).rank) :
    ∃ v : ι → ℂ, ∀ p, Q p *ᵥ v ≠ 0 := by
  sorry

/-- Projecting a generic constant seed and normalizing it gives a smooth
unit section for a periodic idempotent family of rank at least two. -/
theorem wannier_periodic_projector_has_smooth_unit_section {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 Q)
    (hIdem : ∀ p, Q p * Q p = Q p) (hRank : ∀ p, 2 ≤ (Q p).rank)
    (hX : ∀ y z, Function.Periodic (fun x => Q (x, y, z)) 1)
    (hY : ∀ x z, Function.Periodic (fun y => Q (x, y, z)) 1)
    (hZ : ∀ x y, Function.Periodic (fun z => Q (x, y, z)) 1) :
    ∃ u : ℝ × (ℝ × ℝ) → ι → ℂ, ContDiff ℝ 2 u ∧
      (∀ y z, Function.Periodic (fun x => u (x, y, z)) 1) ∧
      (∀ x z, Function.Periodic (fun y => u (x, y, z)) 1) ∧
      (∀ x y, Function.Periodic (fun z => u (x, y, z)) 1) ∧
      ∀ p, (∑ i, conj (u p i) * u p i) = 1 ∧ Q p *ᵥ u p = u p := by
  sorry

/-- Repeated projection of generic constant seeds gives a global C²
orthonormal frame for all but one column of a three-dimensional band. -/
theorem wannier_periodic_projector_has_smooth_partial_frame {ι : Type*} [Fintype ι] (r : ℕ)
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hX : ∀ y z, Function.Periodic (fun x => P (x, y, z)) 1)
    (hY : ∀ x z, Function.Periodic (fun y => P (x, y, z)) 1)
    (hZ : ∀ x y, Function.Periodic (fun z => P (x, y, z)) 1) :
    ∃ U : ℝ × (ℝ × ℝ) → Matrix ι (Fin r) ℂ, ContDiff ℝ 2 U ∧
      (∀ y z, Function.Periodic (fun x => U (x, y, z)) 1) ∧
      (∀ x z, Function.Periodic (fun y => U (x, y, z)) 1) ∧
      (∀ x y, Function.Periodic (fun z => U (x, y, z)) 1) ∧
      ∀ p, (U p)ᴴ * U p = 1 ∧ P p * U p = U p := by
  sorry

/-- An arbitrary finite-rank periodic three-dimensional projector has a continuous
full orthonormal frame when its three coordinate-face trace fluxes vanish. -/
theorem wannier_composite_section_of_zero_face_flux {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hPerX : ∀ y z, Function.Periodic (fun x => P (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => P (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => P (x, y, z)) 1)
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

/-- A compatible holomorphic continuation gives an exponentially localized composite
Wannier frame when the three coordinate-face trace fluxes vanish. -/
theorem wannier_composite_localization_of_zero_face_flux {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hPerX : ∀ y z, Function.Periodic (fun x => P (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => P (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => P (x, y, z)) 1)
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

/-- A smooth full orthonormal frame for a three-dimensional projector
forces zero trace flux through each of the three coordinate faces. -/
theorem wannier_composite_zero_face_flux_of_smooth_frame {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hRank : ∀ p, (P p).rank = r)
    (hHerm : ∀ p, (P p).IsHermitian) (hIdem : ∀ p, P p * P p = P p)
    (U : ℝ × (ℝ × ℝ) → Matrix ι (Fin r) ℂ) (hSmooth : ContDiff ℝ 2 U)
    (hOrtho : ∀ p, (U p)ᴴ * U p = 1) (hFix : ∀ p, P p * U p = U p)
    (hX : ∀ y z, Function.Periodic (fun x => U (x, y, z)) 1)
    (hY : ∀ x z, Function.Periodic (fun y => U (x, y, z)) 1)
    (hZ : ∀ x y, Function.Periodic (fun z => U (x, y, z)) 1) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0 := by
  sorry

/-- Three zero trace fluxes characterize a global C² orthonormal frame
for a positive finite-rank periodic three-dimensional projector. -/
theorem wannier_composite_zero_face_flux_iff_smooth_frame {ι : Type*} [Fintype ι] {r : ℕ}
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
      ∃ U : ℝ × (ℝ × ℝ) → Matrix ι (Fin (r + 1)) ℂ, ContDiff ℝ 2 U ∧
        (∀ y z, Function.Periodic (fun x => U (x, y, z)) 1) ∧
        (∀ x z, Function.Periodic (fun y => U (x, y, z)) 1) ∧
        (∀ x y, Function.Periodic (fun z => U (x, y, z)) 1) ∧
        ∀ p, (U p)ᴴ * U p = 1 ∧ P p * U p = U p := by
  sorry

end Coelestis.SolidElectronic
