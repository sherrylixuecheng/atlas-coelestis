import CoelestisStatements.SolidElectronic.WannierRankOneDichotomy
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# BS-15 · Winding of the cylinder seam and quantization of projector flux

The overlap of a normalized rank-one section on the two edges of a unit
cylinder is a unit complex loop. Its topological winding is the Mathlib
fundamental-group winding of the loop transferred to AddCircle (2π).
The integrated angular velocity constructs a real lift. Stokes identifies
its endpoint difference with the projector trace-curvature flux, so the
integer is independent of the cylinder section. Its vanishing is
equivalent to exponential localization for the finite-dimensional analytic
rank-one projector.

The convention uses the right-edge orbital equal to the seam scalar times
the left-edge orbital. For the projector formula and the localization
criterion see Brouder et al., Eq. (4),
https://doi.org/10.1103/PhysRevLett.98.046402. For the matching matrix see
Cornean, Monaco and Teufel, §3, https://arxiv.org/abs/1603.06752.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MeasureTheory Set
open scoped BigOperators ComplexConjugate unitInterval Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- Unit complex phases transferred to the additive circle of period 2π. -/
noncomputable def wannierSeamAngle (z : ℂ) (hz : ‖z‖ = 1) : AddCircle (2 * Real.pi) :=
  AddCircle.homeomorphCircle'.symm ⟨z, by
    change dist z 0 = 1
    simpa only [dist_zero_right] using hz⟩

/-- The cylinder seam as an actual loop in the additive circle. -/
noncomputable def wannierSeamLoop (g : ℝ → ℂ) (hg : Continuous g)
    (hUnit : ∀ y, ‖g y‖ = 1) (hClose : g 1 = g 0) :
    Path (wannierSeamAngle (g 0) (hUnit 0)) (wannierSeamAngle (g 0) (hUnit 0)) where
  toFun y := wannierSeamAngle (g y) (hUnit y)
  continuous_toFun := by
    unfold wannierSeamAngle
    apply AddCircle.homeomorphCircle'.symm.continuous_toFun.comp
    exact (hg.comp continuous_subtypeVal).subtype_mk (fun y => by
      change dist (g y) 0 = 1
      simpa only [dist_zero_right] using hUnit y)
  source' := rfl
  target' := by
    change wannierSeamAngle (g 1) _ = wannierSeamAngle (g 0) _
    unfold wannierSeamAngle
    exact congrArg AddCircle.homeomorphCircle'.symm (Circle.ext hClose)

/-- The integer fundamental-group winding of the seam loop. -/
noncomputable def wannierSeamWinding (g : ℝ → ℂ) (hg : Continuous g)
    (hUnit : ∀ y, ‖g y‖ = 1) (hClose : g 1 = g 0) : ℤ :=
  letI : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩
  AddCircle.windingNumber (.of (.mk (wannierSeamLoop g hg hUnit hClose)))

/-- Integrating the angular velocity and dividing by 2π computes the
topological winding of a smooth unit complex loop. -/
theorem wannier_seam_winding_eq_integral (g : ℝ → ℂ) (hg : ContDiff ℝ 1 g)
    (hUnit : ∀ y, ‖g y‖ = 1) (hClose : g 1 = g 0) :
    (wannierSeamWinding g hg.continuous hUnit hClose : ℝ) =
      (∫ y in (0 : ℝ)..1, (conj (g y) * deriv g y).im) / (2 * Real.pi) := by
  sorry

/-- Every smooth normalized cylinder section computes the same projector flux
through the winding of its seam overlap. -/
theorem wannier_cylinder_winding_eq_projector_flux {ι : Type*} [Fintype ι]
    (Q : ℝ × ℝ → Matrix ι ι ℂ) (u : ι → ℝ × ℝ → ℂ)
    (hDiff : ∀ i j, Differentiable ℝ (fun k => Q k i j))
    (hRank : ∀ k, (Q k).rank = 1) (hHerm : ∀ k, (Q k).IsHermitian)
    (hPer : ∀ y, Q (1, y) = Q (0, y))
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (hNorm : ∀ k, ∑ i, conj (u i k) * u i k = 1)
    (hVertical : ∀ i x, u i (x, 1) = u i (x, 0))
    (hFixed : ∀ k, k.1 ∈ Icc (0 : ℝ) 1 → Q k *ᵥ (fun i => u i k) = fun i => u i k) :
    ∃ (hg : Continuous (wannierCylinderEdgeOverlap u))
      (hUnit : ∀ y, ‖wannierCylinderEdgeOverlap u y‖ = 1)
      (hClose : wannierCylinderEdgeOverlap u 1 = wannierCylinderEdgeOverlap u 0),
      (wannierSeamWinding (wannierCylinderEdgeOverlap u) hg hUnit hClose : ℝ) =
        (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature Q (1, 0) (0, 1) k) /
          (2 * Real.pi) := by
  sorry

/-- The normalized projector flux determines a unique integer, and
exponential localization holds exactly when that integer is zero. -/
theorem wannier_rank_one_flux_quantization_and_localization {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hAnalytic : ∀ i j, AnalyticOnNhd ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 2 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hIdem : ∀ x : Fin 2 → ℝ, P (fun j => x j) * P (fun j => x j) = P (fun j => x j))
    (hRank : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).rank = 1)
    (hHerm : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).IsHermitian)
    : ∃! n : ℤ, (n : ℝ) = wannierUnitProjectorFlux P / (2 * Real.pi) ∧
      (n = 0 ↔ WannierExponentiallyLocalizedLineFrame P s) := by
  sorry

end Coelestis.SolidElectronic
