import CoelestisStatements.SolidElectronic.WannierFourierApproximation
import CoelestisStatements.SolidElectronic.WannierTwoColumnOrthogonalization

/-!
# BS-67 · Periodic analytic orthonormal frames from projected Fourier seeds

A uniformly independent continuous two-column seed in the range of a finite
rank-two projector is approximated by entire Fourier polynomials and projected
back into the range. The reflected Gram construction normalizes the resulting
frame on an open complex neighborhood of the real momenta. The projector is
holomorphic on a supplied open neighborhood of those momenta. The construction
does not use an entire projector or provide a prescribed holomorphic strip.
-/

set_option autoImplicit false

open Matrix

namespace Coelestis.SolidElectronic

/-- A continuous uniformly independent two-column seed upgrades to a periodic
orthonormal basis of each real projector range, with holomorphic entries on
an open neighborhood of the real momenta within the projector domain. -/
theorem wannier_projected_orthonormal_rank_two {d ι : Type*} [Fintype d] [Fintype ι]
    [DecidableEq d] (P : (d → ℂ) → Matrix ι ι ℂ)
    (U : ι → Fin 2 → C(UnitAddTorus d, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hIdem : ∀ x : d → ℝ, P (fun i => x i) * P (fun i => x i) = P (fun i => x i))
    (hRank : ∀ x : d → ℝ, (P (fun i => x i)).rank = 2)
    (hFix : ∀ x : d → ℝ,
      P (fun i => x i) * Matrix.of (fun i j => U i j (wannierAngularTorus x)) =
        Matrix.of (fun i j => U i j (wannierAngularTorus x)))
    (hLower : ∀ (x : d → ℝ) (w : Fin 2 → ℂ),
      A * ‖w‖ ≤ ‖Matrix.of (fun i j => U i j (wannierAngularTorus x)) *ᵥ w‖)
    (hUpper : ∀ (x : d → ℝ) (v : ι → ℂ), ‖P (fun i => x i) *ᵥ v‖ ≤ B * ‖v‖)
    (hPer : ∀ (z : d → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (s : Set (d → ℂ)) (hs : IsOpen s) (hReal : ∀ x : d → ℝ, (fun i => (x i : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) s) :
    ∃ (t : Set (d → ℂ)) (V : (d → ℂ) → Matrix ι (Fin 2) ℂ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : d → ℝ, (fun i => (x i : ℂ)) ∈ t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      (∀ i j, DifferentiableOn ℂ (fun z => V z i j) t) ∧
      ∀ x : d → ℝ, (V (fun i => x i))ᴴ * V (fun i => x i) = 1 ∧
        (V (fun i => x i)).mulVecLin.range = (P (fun i => x i)).mulVecLin.range := by
  sorry

end Coelestis.SolidElectronic
