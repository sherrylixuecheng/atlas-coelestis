import CoelestisStatements.SolidElectronic.WannierThreeDimensionalDichotomy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Thickening

/-!
# BS-15 · Three-dimensional rank-one Wannier localization

Periodicity and a compact real momentum cell give a common complex tube
inside the translates of an open domain of holomorphy, with one bound for
all orbital components. Apply the two-coordinate contour estimate to two
overlapping pairs of coordinates. Fubini interchanges the outer two
integrals for the second estimate. Both estimates bound the same
three-dimensional coefficient, so the larger pair of lattice frequencies
gives exponential decay in the sum of all three indices.

For a finite rank-one periodic orthogonal projector this gives the
three-dimensional localization criterion from the three coordinate
trace-curvature fluxes. The reverse implication uses the real restriction
of the periodic holomorphic frame. The coefficient bound concerns the
Wannier transform of this frame. For the localization argument see
Brouder et al., https://doi.org/10.1103/PhysRevLett.98.046402, and
Cornean and Monaco, https://arxiv.org/abs/1703.06308.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- Three angular-period Fourier integrals, taken from the first coordinate outwards. -/
noncomputable def wannierThreeDimensionalCoeff (U : ℂ → ℂ → ℂ → ℂ) (m n l : ℤ) : ℂ :=
  wannierStripCoeff (fun z => wannierTwoDimensionalCoeff (fun x y => U x y z) m n) l

/-- A jointly holomorphic periodic frame has exponentially decaying three-dimensional
Fourier coefficients, with one common rate and prefactor for all components. -/
theorem wannier_three_dimensional_joint_frame_decay {ι : Type*} [Fintype ι]
    (V : ℂ × (ℂ × ℂ) → ι → ℂ) (s : Set (ℂ × (ℂ × ℂ))) (hs : IsOpen s)
    (hReal : ∀ x y z : ℝ, ((x : ℂ), (y : ℂ), (z : ℂ)) ∈ s)
    (hPerX : ∀ y z : ℂ, Function.Periodic (fun x => V (x, y, z)) (2 * Real.pi : ℂ))
    (hPerY : ∀ x z : ℂ, Function.Periodic (fun y => V (x, y, z)) (2 * Real.pi : ℂ))
    (hPerZ : ∀ x y : ℂ, Function.Periodic (fun z => V (x, y, z)) (2 * Real.pi : ℂ))
    (hHol : ∀ i, DifferentiableOn ℂ (fun p => V p i) s) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (i : ι) (m n l : ℤ),
      ‖wannierThreeDimensionalCoeff (fun x y z => V (x, y, z) i) m n l‖ ≤
        M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  sorry

/-- A three-dimensional periodic holomorphic normalized line frame with
exponentially localized Wannier coefficients. -/
def WannierThreeDimensionalLocalizedFrame {ι : Type*} [Fintype ι]
    (P : (Fin 3 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 3 → ℂ)) : Prop :=
  ∃ (V : (Fin 3 → ℂ) → ι → ℂ) (t : Set (Fin 3 → ℂ)) (a M : ℝ),
    IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
    (∀ i, DifferentiableOn ℂ (fun z => V z i) t) ∧
    (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
    (∀ x : Fin 3 → ℝ, (∑ i, ‖V (fun j => x j) i‖ ^ 2) = 1 ∧
      Submodule.span ℂ {V (fun j => x j)} = (P (fun j => x j)).mulVecLin.range) ∧
    0 < a ∧ 0 ≤ M ∧ ∀ (i : ι) (m n l : ℤ),
      ‖wannierThreeDimensionalCoeff (fun x y z => V ![x, y, z] i) m n l‖ ≤
        M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|))

/-- The three coordinate trace fluxes vanish exactly when a finite rank-one
band has a periodic holomorphic line frame with localized Wannier coefficients. -/
theorem wannier_rank_one_three_dimensional_flux_zero_iff_exponential_localization {ι : Type*}
    [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 Q)
    (hRank : ∀ p, (Q p).rank = 1) (hHerm : ∀ p, (Q p).IsHermitian)
    (hIdem : ∀ p, Q p * Q p = Q p)
    (hPerX : ∀ y z, Function.Periodic (fun x => Q (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => Q (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => Q (x, y, z)) 1)
    (P : (Fin 3 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 3 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hCompat : ∀ x : Fin 3 → ℝ,
      Q (x 0 / (2 * Real.pi), x 1 / (2 * Real.pi), x 2 / (2 * Real.pi)) = P (fun j => x j))
    : ((∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (0, p)) (1, 0) (0, 1) k) = 0 ∧
      (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
      (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) ↔
      WannierThreeDimensionalLocalizedFrame P s := by
  sorry

end Coelestis.SolidElectronic
