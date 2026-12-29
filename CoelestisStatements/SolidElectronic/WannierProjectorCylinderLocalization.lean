import CoelestisStatements.SolidElectronic.WannierCylinderLocalization
import CoelestisStatements.SolidElectronic.WannierCompositeFrameCurvature

/-!
# BS-15 · Projector curvature and seam data for rank-one cylinder localization

A normalized section on a unit cylinder gives the rank-one orthogonal
projector by its outer product. The overlap of the edge sections is
therefore the unit seam phase and is as differentiable as the section.
The projector formula agrees with the section Berry curl on the closed
cell, including at its boundary by uniqueness of the within-cell derivative.
The zero-flux localization theorem then needs the flux of the projector,
with derivatives taken in the unit coordinates, rather than the seam or
curvature of the chosen section as inputs.

The smooth cylinder section, analytic projector, arbitrary rank case and
three-dimensional topology are separate. See Brouder et al., Eq. (4),
https://doi.org/10.1103/PhysRevLett.98.046402 and Cornean, Monaco and Teufel,
§3, https://arxiv.org/abs/1603.06752.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace Coelestis.SolidElectronic

/-- The restriction of an angular projector to real unit cylinder coordinates. -/
noncomputable def wannierUnitCylinderProjector {ι : Type*} (P : (Fin 2 → ℂ) → Matrix ι ι ℂ)
    (k : ℝ × ℝ) : Matrix ι ι ℂ :=
  P ![((2 * Real.pi * k.1 : ℝ) : ℂ), ((2 * Real.pi * k.2 : ℝ) : ℂ)]

/-- The scalar overlap of the sections on the two vertical edges. -/
noncomputable def wannierCylinderEdgeOverlap {ι : Type*} [Fintype ι]
    (u : ι → ℝ × ℝ → ℂ) (y : ℝ) : ℂ :=
  ∑ i, conj (u i (0, y)) * u i (1, y)

/-- Two unit orbital sections on the periodic edges differ by their smooth unit overlap. -/
theorem wannier_rank_one_cylinder_edge_phase {ι : Type*} [Fintype ι]
    (Q : ℝ × ℝ → Matrix ι ι ℂ) (u : ι → ℝ × ℝ → ℂ)
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (hNorm : ∀ k, ∑ i, conj (u i k) * u i k = 1)
    (hPer : ∀ y, Q (1, y) = Q (0, y))
    (hRank : ∀ y, (Q (0, y)).rank = 1)
    (hLeft : ∀ y, Q (0, y) *ᵥ (fun i => u i (0, y)) = fun i => u i (0, y))
    (hRight : ∀ y, Q (1, y) *ᵥ (fun i => u i (1, y)) = fun i => u i (1, y)) :
    ContDiff ℝ 2 (wannierCylinderEdgeOverlap u) ∧
      (∀ y, ‖wannierCylinderEdgeOverlap u y‖ = 1) ∧
      ∀ i y, u i (1, y) = wannierCylinderEdgeOverlap u y * u i (0, y) := by
  sorry

/-- The trace of the projector curvature on the closed cell is the
curl of the Berry connection of any normalized cylinder section. -/
theorem wannier_rank_one_cell_projector_curvature {ι : Type*} [Fintype ι]
    (Q : ℝ × ℝ → Matrix ι ι ℂ) (u : ι → ℝ × ℝ → ℂ)
    (hDiff : ∀ i j, Differentiable ℝ (fun k => Q k i j))
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (hNorm : ∀ k, ∑ i, conj (u i k) * u i k = 1)
    (hRank : ∀ k, (Q k).rank = 1) (hHerm : ∀ k, (Q k).IsHermitian)
    (hFixed : ∀ k, k.1 ∈ Icc (0 : ℝ) 1 → Q k *ᵥ (fun i => u i k) = fun i => u i k)
    (k : ℝ × ℝ) (hk : k ∈ Icc ((0, 0) : ℝ × ℝ) (1, 1)) :
    wannierProjectorTraceCurvature Q (1, 0) (0, 1) k =
      berryConnectionCurl (berrySectionConnection u (1, 0)) (berrySectionConnection u (0, 1)) k := by
  sorry

/-- Zero projector Berry flux gives localized rank-one Wannier coefficients in
two dimensions as soon as a smooth normalized cylinder section is given. -/
theorem wannier_rank_one_localization_of_projector_flux {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 2 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hIdem : ∀ x : Fin 2 → ℝ, P (fun j => x j) * P (fun j => x j) = P (fun j => x j))
    (hRank : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).rank = 1)
    (hHerm : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).IsHermitian)
    {B : ℝ} (hB : 0 < B)
    (hUpper : ∀ (x : Fin 2 → ℝ) (v : ι → ℂ), ‖P (fun j => x j) *ᵥ v‖ ≤ B * ‖v‖)
    (u : ι → ℝ × ℝ → ℂ)
    (hu : ∀ i, ContDiff ℝ 2 (u i))
    (hNorm : ∀ k, ∑ i, conj (u i k) * u i k = 1)
    (hVertical : ∀ i x, u i (x, 1) = u i (x, 0))
    (hFixed : ∀ k, k.1 ∈ Icc (0 : ℝ) 1 →
      wannierUnitCylinderProjector P k *ᵥ (fun i => u i k) = fun i => u i k)
    (hFlux : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
      wannierProjectorTraceCurvature (wannierUnitCylinderProjector P) (1, 0) (0, 1) k) = 0) :
    ∃ (V : (Fin 2 → ℂ) → ι → ℂ) (t : Set (Fin 2 → ℂ)) (a M : ℝ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ i, DifferentiableOn ℂ (fun z => V z i) t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      (∀ x : Fin 2 → ℝ, (∑ i, ‖V (fun j => x j) i‖ ^ 2) = 1 ∧
        Submodule.span ℂ {V (fun j => x j)} = (P (fun j => x j)).mulVecLin.range) ∧
      0 < a ∧ 0 ≤ M ∧
      ∀ (i : ι) (m n : ℤ),
        ‖wannierTwoDimensionalCoeff (fun z w => V ![z, w] i) m n‖ ≤
          M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(n : ℝ)|)) := by
  sorry

end Coelestis.SolidElectronic
