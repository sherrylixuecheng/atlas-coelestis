import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib

/-!
# BS-16 · Entire angular Fourier approximations on the Bloch torus

Every continuous scalar orbital on a finite-dimensional unit torus
has uniform approximants whose angular lifts are entire and separately
periodic in every momentum coordinate. This constructs the analytic
seed needed by projection and normalization. Projection of the
approximations preserves independence if the continuous frame has a
uniform lower bound and the projector has a uniform upper bound.
-/

set_option autoImplicit false
open scoped BigOperators Matrix
open Complex Matrix

namespace Coelestis.SolidElectronic

/-- Reduce real angular momenta modulo (2\pi) into the unit torus. -/
noncomputable def wannierAngularTorus {d : Type*} (x : d → ℝ) : UnitAddTorus d :=
  fun i => ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle)

/-- A finite angular Fourier polynomial, evaluated at complex momenta. -/
noncomputable def wannierEntireFourier {d : Type*} [Fintype d]
    (c : (d → ℤ) →₀ ℂ) (z : d → ℂ) : ℂ :=
  ∑ n ∈ c.support, c n * Complex.exp (∑ i, I * (n i : ℂ) * z i)

theorem wannier_entire_fourier_differentiable {d : Type*} [Fintype d]
    (c : (d → ℤ) →₀ ℂ) : Differentiable ℂ (wannierEntireFourier c) := by
  sorry

theorem wannier_entire_fourier_periodic {d : Type*} [Fintype d] [DecidableEq d]
    (c : (d → ℤ) →₀ ℂ) (j : d) (z : d → ℂ) :
    wannierEntireFourier c (Function.update z j (z j + 2 * Real.pi)) =
      wannierEntireFourier c z := by
  sorry

theorem wannier_entire_fourier_real {d : Type*} [Fintype d]
    (c : (d → ℤ) →₀ ℂ) (x : d → ℝ) :
    wannierEntireFourier c (fun i => (x i : ℂ)) =
      (c.sum fun n a => a • UnitAddTorus.mFourier n) (wannierAngularTorus x) := by
  sorry

/-- The entire approximation can be chosen for each orbital component. -/
theorem wannier_entire_fourier_approximation {d : Type*} [Fintype d]
    (u : C(UnitAddTorus d, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : (d → ℤ) →₀ ℂ, ∀ x : d → ℝ,
      ‖wannierEntireFourier c (fun i => (x i : ℂ)) - u (wannierAngularTorus x)‖ < ε := by
  sorry

/-- Projecting an entire approximation to a uniformly independent continuous
frame preserves independence on the real torus. The periodic holomorphic
projector then supplies an analytic composite frame of the same size. -/
theorem wannier_projected_fourier_frame {d ι r : Type*} [Fintype d] [Fintype ι] [Fintype r]
    [DecidableEq d] (P : (d → ℂ) → Matrix ι ι ℂ)
    (U : ι → r → C(UnitAddTorus d, ℂ)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hIdem : ∀ x : d → ℝ, P (fun i => x i) * P (fun i => x i) = P (fun i => x i))
    (hFix : ∀ x : d → ℝ,
      P (fun i => x i) * Matrix.of (fun i j => U i j (wannierAngularTorus x)) =
        Matrix.of (fun i j => U i j (wannierAngularTorus x)))
    (hLower : ∀ (x : d → ℝ) (w : r → ℂ),
      A * ‖w‖ ≤ ‖Matrix.of (fun i j => U i j (wannierAngularTorus x)) *ᵥ w‖)
    (hUpper : ∀ (x : d → ℝ) (v : ι → ℂ), ‖P (fun i => x i) *ᵥ v‖ ≤ B * ‖v‖)
    (hPer : ∀ (z : d → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (s : Set (d → ℂ))
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) s) :
    ∃ W : (d → ℂ) → Matrix ι r ℂ,
      (∀ z j, W (Function.update z j (z j + 2 * Real.pi)) = W z) ∧
      (∀ i j, DifferentiableOn ℂ (fun z => W z i j) s) ∧
      ∀ x : d → ℝ, P (fun i => x i) * W (fun i => x i) = W (fun i => x i) ∧
        ∀ w : r → ℂ, W (fun i => x i) *ᵥ w = 0 → w = 0 := by
  sorry

end Coelestis.SolidElectronic
