import CoelestisStatements.SolidElectronic.WannierThreeDimensionalLocalization
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# BS-15 · Holomorphic orthonormalization and localization at arbitrary finite rank

For a periodic holomorphic matrix with independent real columns,
perform Gram–Schmidt with conjugation at reflected momentum. On real
momenta the residuals agree with the usual Gram–Schmidt residuals.
All division denominators and principal square roots have positive real
part there. Induction and finite intersection give one open neighborhood
where all columns are holomorphic. Normalization preserves the projector
range and yields an orthonormal real frame.

For a three-dimensional periodic orthogonal projector, a continuous
orthonormal seed is uniformly approximated by Fourier polynomials and
projected back into the band. The holomorphic normalization then gives
a common exponential decay bound on the resulting Wannier coefficients.
No decomposition into rank-one bands is used. Existence of the seed
from Chern data is a separate step. For orthonormalization via complex
continuation and localization see Brouder et al.,
https://doi.org/10.1103/PhysRevLett.98.046402 (arXiv:cond-mat/0606726).
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Matrix Set
open scoped BigOperators ComplexConjugate

namespace Coelestis.SolidElectronic

/-- A holomorphic periodic matrix frame is orthonormalized on the real zone
by a holomorphic periodic frame of the same fiber range. -/
theorem wannier_reflected_gram_schmidt_frame {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    {r : ℕ} (P : (d → ℂ) → Matrix ι ι ℂ) (W : (d → ℂ) → Matrix ι (Fin r) ℂ)
    (s : Set (d → ℂ)) (hs : IsOpen s) (hReal : ∀ x : d → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i k, DifferentiableOn ℂ (fun z => W z i k) s)
    (hPer : ∀ z j, W (Function.update z j (z j + 2 * Real.pi)) = W z)
    (hRank : ∀ x : d → ℝ, (P (fun j => x j)).rank = r)
    (hFix : ∀ x : d → ℝ, P (fun j => x j) * W (fun j => x j) = W (fun j => x j))
    (hInd : ∀ (x : d → ℝ) (a : Fin r → ℂ), W (fun j => x j) *ᵥ a = 0 → a = 0) :
    ∃ (V : (d → ℂ) → Matrix ι (Fin r) ℂ) (t : Set (d → ℂ)),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : d → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ i k, DifferentiableOn ℂ (fun z => V z i k) t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      ∀ x : d → ℝ, (V (fun j => x j))ᴴ * V (fun j => x j) = 1 ∧
        (V (fun j => x j)).mulVecLin.range = (P (fun j => x j)).mulVecLin.range := by
  sorry

/-- A continuous orthonormal seed for a three-dimensional rank-`r` projector
gives a periodic holomorphic orthonormal frame with common exponential
Wannier decay in all three lattice directions. -/
theorem wannier_three_dimensional_composite_localization {ι : Type*} [Fintype ι] {r : ℕ}
    (P : (Fin 3 → ℂ) → Matrix ι ι ℂ)
    (U : ι → Fin r → C(UnitAddTorus (Fin 3), ℂ))
    (hIdem : ∀ x : Fin 3 → ℝ, P (fun j => x j) * P (fun j => x j) = P (fun j => x j))
    (hHerm : ∀ x : Fin 3 → ℝ, (P (fun j => x j)).IsHermitian)
    (hRank : ∀ x : Fin 3 → ℝ, (P (fun j => x j)).rank = r)
    (hFix : ∀ x : Fin 3 → ℝ,
      P (fun j => x j) * Matrix.of (fun i k => U i k (wannierAngularTorus x)) =
        Matrix.of (fun i k => U i k (wannierAngularTorus x)))
    (hOrtho : ∀ x : Fin 3 → ℝ,
      let F : Matrix ι (Fin r) ℂ := Matrix.of (fun i k => U i k (wannierAngularTorus x))
      Fᴴ * F = 1)
    (hPer : ∀ (z : Fin 3 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (s : Set (Fin 3 → ℂ)) (hs : IsOpen s) (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) s) :
    ∃ (V : (Fin 3 → ℂ) → Matrix ι (Fin r) ℂ) (t : Set (Fin 3 → ℂ)) (a M : ℝ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ i k, DifferentiableOn ℂ (fun z => V z i k) t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      (∀ x : Fin 3 → ℝ, (V (fun j => x j))ᴴ * V (fun j => x j) = 1 ∧
        (V (fun j => x j)).mulVecLin.range = (P (fun j => x j)).mulVecLin.range) ∧
      0 < a ∧ 0 ≤ M ∧ ∀ (i : ι) (j : Fin r) (m n l : ℤ),
        ‖wannierThreeDimensionalCoeff (fun x y z => V ![x, y, z] i j) m n l‖ ≤
          M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  sorry

end Coelestis.SolidElectronic
