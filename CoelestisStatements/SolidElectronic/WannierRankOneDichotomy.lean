import CoelestisStatements.SolidElectronic.WannierCylinderTransport

/-!
# BS-15 · Two-dimensional rank-one projector flux and Wannier localization

Finite-dimensional periodic analytic rank-one orthogonal projectors admit
a continuous unit Bloch section exactly when their trace-curvature flux
through the unit momentum cell vanishes. The sufficiency theorem also
gives a periodic holomorphic frame with exponentially decaying Wannier
coefficients. For necessity it is enough to approximate a continuous torus
section by Fourier polynomials, project the result back into the line, and
normalize. Stokes' theorem for this smooth periodic section then gives
zero integrated projector curvature.

The equivalence uses a localized Wannier basis supplied by a Bloch frame.
It does not infer a frame from decay bounds on an arbitrary coefficient
sequence. For the localization criterion see Brouder et al.,
https://doi.org/10.1103/PhysRevLett.98.046402 (arXiv:cond-mat/0606726).
The finite-coordinate trace flux and the continuum Chern class
identification are different steps. Catalogue parent BS-15.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate

namespace Coelestis.SolidElectronic

/-- The integrated trace curvature on the unit cell of a two-dimensional band. -/
noncomputable def wannierUnitProjectorFlux {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) : ℝ :=
  ∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
    wannierProjectorTraceCurvature (wannierUnitCylinderProjector P) (1, 0) (0, 1) k

/-- A continuous periodic unit section of the real projector, in unit coordinates. -/
def WannierContinuousUnitSection {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) : Prop :=
  ∃ u : ℝ × ℝ → ι → ℂ, Continuous u ∧
    (∀ y, Function.Periodic (fun x => u (x, y)) 1) ∧
    (∀ x, Function.Periodic (fun y => u (x, y)) 1) ∧
    ∀ p, (∑ i, ‖u p i‖ ^ 2) = 1 ∧ wannierUnitCylinderProjector P p *ᵥ u p = u p

/-- A periodic holomorphic normalized line frame with uniformly localized coefficients. -/
def WannierExponentiallyLocalizedLineFrame {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ)) : Prop :=
  ∃ (V : (Fin 2 → ℂ) → ι → ℂ) (t : Set (Fin 2 → ℂ)) (a M : ℝ),
    IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
    (∀ i, DifferentiableOn ℂ (fun z => V z i) t) ∧
    (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
    (∀ x : Fin 2 → ℝ, (∑ i, ‖V (fun j => x j) i‖ ^ 2) = 1 ∧
      Submodule.span ℂ {V (fun j => x j)} = (P (fun j => x j)).mulVecLin.range) ∧
    0 < a ∧ 0 ≤ M ∧
    ∀ (i : ι) (m n : ℤ),
      ‖wannierTwoDimensionalCoeff (fun z w => V ![z, w] i) m n‖ ≤
        M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(n : ℝ)|))

/-- Vanishing projector Berry flux is equivalent to a continuous periodic unit section. -/
theorem wannier_rank_one_flux_zero_iff_continuous_unit_section {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hAnalytic : ∀ i j, AnalyticOnNhd ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 2 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hIdem : ∀ x : Fin 2 → ℝ, P (fun j => x j) * P (fun j => x j) = P (fun j => x j))
    (hRank : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).rank = 1)
    (hHerm : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).IsHermitian)
    : wannierUnitProjectorFlux P = 0 ↔ WannierContinuousUnitSection P := by
  sorry

/-- Vanishing projector Berry flux is equivalent to a periodic holomorphic
line frame with exponential Wannier localization. -/
theorem wannier_rank_one_flux_zero_iff_exponential_localization {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hAnalytic : ∀ i j, AnalyticOnNhd ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 2 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hIdem : ∀ x : Fin 2 → ℝ, P (fun j => x j) * P (fun j => x j) = P (fun j => x j))
    (hRank : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).rank = 1)
    (hHerm : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).IsHermitian)
    : wannierUnitProjectorFlux P = 0 ↔ WannierExponentiallyLocalizedLineFrame P s := by
  sorry

end Coelestis.SolidElectronic
