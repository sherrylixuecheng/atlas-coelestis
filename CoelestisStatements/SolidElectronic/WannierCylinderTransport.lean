import CoelestisStatements.SolidElectronic.WannierCircleSeed
import CoelestisStatements.SolidElectronic.WannierFourierApproximation
import CoelestisStatements.SolidElectronic.WannierProjectorCylinderLocalization
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# BS-15 · Finite projection transport of a smooth periodic cylinder seed

For a smooth, vertically periodic family of idempotent operators, begin
with a smooth nonzero periodic edge section. Heine--Cantor on a compact
square and vertical periodicity give a uniformly small change at each step
of a horizontal subdivision. Projection of a fixed vector through a change
of operator norm less than one cannot annihilate it. The finite sequence
of projections, evaluated at scaled horizontal coordinates, is smooth
and periodic. A smooth cutoff of the horizontal coordinate makes this
construction nonzero on the full real plane and preserves the cylinder.

This is a finite-projection alternative to parallel transport along one
coordinate (compare Cornean, Monaco and Teufel, §3,
https://arxiv.org/abs/1603.06752). The transport also works at higher rank. For a line, the circle projector
constructs the left seed and Fourier approximation makes it smooth before
the horizontal transport and normalization.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- A nonzero smooth periodic section at the left edge extends to the
cylinder by a finite sequence of sufficiently close projections. -/
theorem wannier_cylinder_projector_transport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (Q : ℝ × ℝ → E →L[ℂ] E) (hQ : ContDiff ℝ 2 Q)
    (hPer : ∀ x : ℝ, Function.Periodic (fun y => Q (x, y)) 1)
    (hIdem : ∀ p v, Q p (Q p v) = Q p v)
    (b : ℝ → E) (hb : ContDiff ℝ 2 b) (hbPer : Function.Periodic b 1)
    (hbFix : ∀ y, Q (0, y) (b y) = b y) (hbNonzero : ∀ y, b y ≠ 0) :
    ∃ u : ℝ × ℝ → E, ContDiff ℝ 2 u ∧
      (∀ x : ℝ, Function.Periodic (fun y => u (x, y)) 1) ∧
      (∀ p, u p ≠ 0) ∧ (∀ y, u (0, y) = b y) ∧
      ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → Q p (u p) = u p := by
  sorry

/-- A smooth periodic family with a complex line as fixed space along its left
edge has a smooth normalized cylinder section, with no supplied edge section. -/
theorem wannier_rank_one_cylinder_projector_section {ι : Type*} [Fintype ι]
    (Q : ℝ × ℝ → (ι → ℂ) →L[ℂ] (ι → ℂ)) (hQ : ContDiff ℝ 2 Q)
    (hPer : ∀ x : ℝ, Function.Periodic (fun y => Q (x, y)) 1)
    (hIdem : ∀ p v, Q p (Q p v) = Q p v)
    (hNonzero : ∀ y : ℝ, ∃ v, Q (0, y) v ≠ 0)
    (hLine : ∀ (y : ℝ) (v w : ι → ℂ), Q (0, y) v = v → Q (0, y) w = w →
      v ≠ 0 → ∃ a : ℂ, w = a • v) :
    ∃ u : ι → ℝ × ℝ → ℂ, (∀ i, ContDiff ℝ 2 (u i)) ∧
      (∀ i x, u i (x, 1) = u i (x, 0)) ∧
      (∀ p, ∑ i, conj (u i p) * u i p = 1) ∧
      ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → Q p (fun i => u i p) = fun i => u i p := by
  sorry

/-- A finite-dimensional analytic rank-one periodic orthogonal projector
with zero trace-curvature flux has exponentially localized Wannier coefficients. -/
theorem wannier_rank_one_localization_from_projector_zero_flux {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hAnalytic : ∀ i j, AnalyticOnNhd ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 2 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hIdem : ∀ x : Fin 2 → ℝ, P (fun j => x j) * P (fun j => x j) = P (fun j => x j))
    (hRank : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).rank = 1)
    (hHerm : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).IsHermitian)
    {B : ℝ} (hB : 0 < B)
    (hUpper : ∀ (x : Fin 2 → ℝ) (v : ι → ℂ), ‖P (fun j => x j) *ᵥ v‖ ≤ B * ‖v‖)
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
