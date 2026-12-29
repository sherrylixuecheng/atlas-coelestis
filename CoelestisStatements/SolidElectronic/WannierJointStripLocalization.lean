import CoelestisStatements.SolidElectronic.WannierProjectedGram
import CoelestisStatements.SolidElectronic.WannierTwoDimensionalStripDecay
import Mathlib.Topology.MetricSpace.Thickening

/-!
# BS-15 · Uniform two-dimensional Wannier localization from a joint analytic frame

Periodicity reduces both real parts to the angular cell. A compact thickening
of that cell fits inside any open domain of holomorphy containing the real
zone. Translations transfer differentiability and the common bound on this
compact neighborhood to the full complex tube. Restriction to either
coordinate and contour shifting now give exponential decay of all the
Wannier coefficients with one rate and one prefactor.

The rank-two specialization constructs the orthonormal frame from continuous
seeds by Fourier approximation and reflected Gram normalization. The
existence of continuous seeds from the Chern numbers and the spectral
projector construction for continuum Hamiltonians remain separate.
For the analytic Bloch frame localization argument see Brouder et al.,
https://doi.org/10.1103/PhysRevLett.98.046402 (arXiv:cond-mat/0606726).
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Matrix Set

namespace Coelestis.SolidElectronic

/-- Local analyticity near the real zone and global angular periodicity suffice for a
single exponential bound on every component of a finite frame. -/
theorem wannier_joint_periodic_frame_decay {ι : Type*} [Fintype ι]
    (V : ℂ × ℂ → ι → ℂ) (s : Set (ℂ × ℂ)) (hs : IsOpen s)
    (hReal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ s)
    (hPerX : ∀ w : ℂ, Function.Periodic (fun z => V (z, w)) (2 * Real.pi : ℂ))
    (hPerY : ∀ z : ℂ, Function.Periodic (fun w => V (z, w)) (2 * Real.pi : ℂ))
    (hHol : ∀ i, DifferentiableOn ℂ (fun p => V p i) s) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧
      ∀ (i : ι) (m n : ℤ),
        ‖wannierTwoDimensionalCoeff (fun z w => V (z, w) i) m n‖ ≤
          M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(n : ℝ)|)) := by
  sorry

/-- A rank-two analytic periodic projector with continuous independent seeds has an
orthonormal real frame with exponentially localized Wannier coefficients. -/
theorem wannier_projected_rank_two_localization {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ)
    (U : ι → Fin 2 → C(UnitAddTorus (Fin 2), ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hIdem : ∀ x : Fin 2 → ℝ, P (fun i => x i) * P (fun i => x i) = P (fun i => x i))
    (hRank : ∀ x : Fin 2 → ℝ, (P (fun i => x i)).rank = 2)
    (hFix : ∀ x : Fin 2 → ℝ,
      P (fun i => x i) * Matrix.of (fun i j => U i j (wannierAngularTorus x)) =
        Matrix.of (fun i j => U i j (wannierAngularTorus x)))
    (hLower : ∀ (x : Fin 2 → ℝ) (w : Fin 2 → ℂ),
      A * ‖w‖ ≤ ‖Matrix.of (fun i j => U i j (wannierAngularTorus x)) *ᵥ w‖)
    (hUpper : ∀ (x : Fin 2 → ℝ) (v : ι → ℂ), ‖P (fun i => x i) *ᵥ v‖ ≤ B * ‖v‖)
    (hPer : ∀ (z : Fin 2 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (s : Set (Fin 2 → ℂ)) (hs : IsOpen s) (hReal : ∀ x : Fin 2 → ℝ, (fun i => (x i : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) s) :
    ∃ (V : (Fin 2 → ℂ) → Matrix ι (Fin 2) ℂ) (a M : ℝ), 0 < a ∧ 0 ≤ M ∧
      (∀ x : Fin 2 → ℝ, (V (fun i => x i))ᴴ * V (fun i => x i) = 1 ∧
        (V (fun i => x i)).mulVecLin.range = (P (fun i => x i)).mulVecLin.range) ∧
      ∀ (i : ι) (j : Fin 2) (m n : ℤ),
        ‖wannierTwoDimensionalCoeff (fun z w => V ![z, w] i j) m n‖ ≤
          M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(n : ℝ)|)) := by
  sorry

end Coelestis.SolidElectronic
