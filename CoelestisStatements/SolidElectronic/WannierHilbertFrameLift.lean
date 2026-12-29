import CoelestisStatements.SolidElectronic.WannierHilbertFiniteReduction
import CoelestisStatements.SolidElectronic.WannierThreeDimensionalLocalization
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# BS-15 · Holomorphic lifting and normalization of Bloch frames

The Neumann inverse from finite-dimensional compression is holomorphic
near the real momenta. The inverse identifies each compressed fiber with
its Hilbert-space fiber. A reflected inner product gives a holomorphic
version of Gram–Schmidt whose real values are the usual normalized frame.

For the analytic-frame formulation of localization see Brouder et al.,
https://doi.org/10.1103/physrevlett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex MeasureTheory Metric Set Topology
open scoped BigOperators Classical ComplexConjugate ComplexOrder InnerProduct Interval

namespace Coelestis.SolidElectronic

/-- The analytic formula for undoing orthogonal compression on a fiber. -/
noncomputable def wannierHilbertInverseCompression {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (W : Submodule ℂ E) [W.HasOrthogonalProjection]
    (P : E →L[ℂ] E) : W →L[ℂ] E :=
  Ring.inverse (1 - P * (1 - W.starProjection) * P) ∘L (P ∘L W.subtypeL)

/-- Bochner-valued Wannier coefficients with the positive angular phase. -/
noncomputable def wannierHilbertStripCoeff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (u : ℂ → E) (m : ℤ) : E :=
  (2 * (Real.pi : ℂ))⁻¹ •
    (∫ x : ℝ in 0..(2 * Real.pi), Complex.exp ((m : ℂ) * I * x) • u x)

/-- The three angular Fourier integrations in the Hilbert norm. -/
noncomputable def wannierHilbertThreeDimensionalCoeff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (U : ℂ → ℂ → ℂ → E) (m n l : ℤ) : E :=
  wannierHilbertStripCoeff (fun z => wannierHilbertStripCoeff
    (fun y => wannierHilbertStripCoeff (fun x => U x y z) m) n) l

/-- A periodic Hilbert-valued frame with linearly independent real
columns admits a holomorphic normalization with the same real spans. -/
theorem wannier_hilbert_reflected_orthonormalize {d E : Type*} [Fintype d] [DecidableEq d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {r : ℕ}
    (U : Fin r → (d → ℂ) → E) (s : Set (d → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : d → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ j, DifferentiableOn ℂ (U j) s)
    (hPer : ∀ j z k, U j (Function.update z k (z k + 2 * Real.pi)) = U j z)
    (hInd : ∀ x : d → ℝ, LinearIndependent ℂ (fun j => U j (fun k => (x k : ℂ)))) :
    ∃ (V : Fin r → (d → ℂ) → E) (t : Set (d → ℂ)),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : d → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ j, DifferentiableOn ℂ (V j) t) ∧
      (∀ j z k, V j (Function.update z k (z k + 2 * Real.pi)) = V j z) ∧
      ∀ x : d → ℝ, Orthonormal ℂ (fun j => V j (fun k => (x k : ℂ))) ∧
        Submodule.span ℂ (range (fun j => V j (fun k => (x k : ℂ)))) =
          Submodule.span ℂ (range (fun j => U j (fun k => (x k : ℂ)))) := by
  sorry

/-- A frame for the compressed projection lifts to a holomorphic
periodic orthonormal frame for the original Hilbert-space fibers. -/
theorem wannier_hilbert_holomorphic_frame_lift {d E : Type*} [Fintype d] [DecidableEq d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (W : Submodule ℂ E) [FiniteDimensional ℂ W]
    (P : (d → ℂ) → E →L[ℂ] E) (U : Fin r → (d → ℂ) → W)
    (s : Set (d → ℂ)) (hs : IsOpen s) (hReal : ∀ x : d → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hP : DifferentiableOn ℂ P s) (hU : ∀ j, DifferentiableOn ℂ (U j) s)
    (hPper : ∀ z k, P (Function.update z k (z k + 2 * Real.pi)) = P z)
    (hUper : ∀ j z k, U j (Function.update z k (z k + 2 * Real.pi)) = U j z)
    (hFiber : ∀ x : d → ℝ, let z := fun j => (x j : ℂ)
      let A := W.orthogonalProjectionOnto ∘L P z
      let B := wannierHilbertInverseCompression W (P z)
      P z * P z = P z ∧ ‖P z * (1 - W.starProjection) * P z‖ < 1 ∧
      LinearIndependent ℂ (fun j => U j z) ∧
      Submodule.span ℂ (range (fun j => U j z)) = (A ∘L B).toLinearMap.range) :
    ∃ (V : Fin r → (d → ℂ) → E) (t : Set (d → ℂ)),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : d → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ j, DifferentiableOn ℂ (V j) t) ∧
      (∀ j z k, V j (Function.update z k (z k + 2 * Real.pi)) = V j z) ∧
      ∀ x : d → ℝ, Orthonormal ℂ (fun j => V j (fun k => (x k : ℂ))) ∧
        Submodule.span ℂ (range (fun j => V j (fun k => (x k : ℂ)))) =
          (P (fun k => (x k : ℂ))).toLinearMap.range := by
  sorry

/-- A jointly holomorphic finite-column Hilbert-valued periodic frame
has exponential Fourier decay in three lattice directions. -/
theorem wannier_hilbert_three_dimensional_frame_decay {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (V : Fin r → ℂ × (ℂ × ℂ) → E) (s : Set (ℂ × (ℂ × ℂ))) (hs : IsOpen s)
    (hReal : ∀ x y z : ℝ, ((x : ℂ), (y : ℂ), (z : ℂ)) ∈ s)
    (hX : ∀ j y z, Function.Periodic (fun x => V j (x, y, z)) (2 * Real.pi : ℂ))
    (hY : ∀ j x z, Function.Periodic (fun y => V j (x, y, z)) (2 * Real.pi : ℂ))
    (hZ : ∀ j x y, Function.Periodic (fun z => V j (x, y, z)) (2 * Real.pi : ℂ))
    (hHol : ∀ j, DifferentiableOn ℂ (V j) s) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (j : Fin r) (m n l : ℤ),
      ‖wannierHilbertThreeDimensionalCoeff (fun x y z => V j (x, y, z)) m n l‖ ≤
        M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  sorry

/-- A holomorphic periodic frame of the compressed three-dimensional
band lifts to a Hilbert-valued orthonormal frame with uniform exponential
Wannier decay. -/
theorem wannier_hilbert_three_dimensional_localization_from_compressed_frame {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (W : Submodule ℂ E) [FiniteDimensional ℂ W]
    (P : (Fin 3 → ℂ) → E →L[ℂ] E) (U : Fin r → (Fin 3 → ℂ) → W)
    (s : Set (Fin 3 → ℂ)) (hs : IsOpen s) (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hP : DifferentiableOn ℂ P s) (hU : ∀ j, DifferentiableOn ℂ (U j) s)
    (hPper : ∀ z k, P (Function.update z k (z k + 2 * Real.pi)) = P z)
    (hUper : ∀ j z k, U j (Function.update z k (z k + 2 * Real.pi)) = U j z)
    (hFiber : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      let A := W.orthogonalProjectionOnto ∘L P z
      let B := wannierHilbertInverseCompression W (P z)
      P z * P z = P z ∧ ‖P z * (1 - W.starProjection) * P z‖ < 1 ∧
      LinearIndependent ℂ (fun j => U j z) ∧
      Submodule.span ℂ (range (fun j => U j z)) = (A ∘L B).toLinearMap.range) :
    ∃ (V : Fin r → (Fin 3 → ℂ) → E) (t : Set (Fin 3 → ℂ)) (a M : ℝ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ j, DifferentiableOn ℂ (V j) t) ∧
      (∀ j z k, V j (Function.update z k (z k + 2 * Real.pi)) = V j z) ∧
      (∀ x : Fin 3 → ℝ, Orthonormal ℂ (fun j => V j (fun k => (x k : ℂ))) ∧
        Submodule.span ℂ (range (fun j => V j (fun k => (x k : ℂ)))) =
          (P (fun k => (x k : ℂ))).toLinearMap.range) ∧
      0 < a ∧ 0 ≤ M ∧ ∀ (j : Fin r) (m n l : ℤ),
        ‖wannierHilbertThreeDimensionalCoeff (fun x y z => V j ![x, y, z]) m n l‖ ≤
          M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  sorry

end Coelestis.SolidElectronic
