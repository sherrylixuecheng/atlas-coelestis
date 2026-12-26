import CoelestisStatements.ContinuumMechanics.MaterialJacobian

import CoelestisStatements.GeneralRelativity.RaychaudhuriVolumeFocusing

import Lightlike.Spacetime.VariationDet

import Mathlib.Algebra.Order.Chebyshev

import Mathlib.Tactic

/-!
# Focal points of a Jacobi tensor (GR-18)

GR-47 assumes the volume law `J' = θ J` and the Raychaudhuri inequality. Both follow from the
matrix Jacobi equation. In a parallel orthonormal frame along a normal geodesic, the Jacobi
tensor `A` solves `A'' = -R A` with symmetric tidal matrix `R`. If `Aᵀ A' = A'ᵀ A` at time zero
(a normal congruence of a hypersurface), `tr R ≥ 0`, `det A(0) > 0` and
`θ₀ = tr (A'(0) A(0)⁻¹) < 0`, then `det A` vanishes no later than `n / |θ₀|`.

Setting: matrix functions of one real variable. The parallel frame, the identification of `A`
with the differential of the normal exponential map and the causal part of Hawking's theorem are
not formalized. For Hawking's theorem `n = 3`; for null generators in dimension four `n = 2`.
Proof sketch: `Aᵀ B - Bᵀ A` is constant, so `U = B A⁻¹` is symmetric;
`(tr U)' = -tr R - tr U² ≤ -(tr U)²/n`; Jacobi's formula gives `(det A)' = tr U det A`; apply GR-47.
Without the symmetry hypothesis the conclusion fails (last theorem).
Catalogue id: GR-18. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Set Matrix

namespace Coelestis.GeneralRelativity

variable {n : ℕ}

/-- A Jacobi tensor with symmetric initial shape, nonnegative tidal trace and negative initial
expansion becomes singular by time `n / |θ₀|`. -/
theorem jacobi_tensor_focal_point {A B R : ℝ → Matrix (Fin n) (Fin n) ℝ} {θ₀ : ℝ}
    (hTheta : θ₀ = (B 0 * (A 0)⁻¹).trace) (hContracting : θ₀ < 0)
    (hA : ∀ s ∈ Icc 0 (n / (-θ₀)), ∀ i j, HasDerivAt (fun x => A x i j) (B s i j) s)
    (hB : ∀ s ∈ Icc 0 (n / (-θ₀)), ∀ i j,
      HasDerivAt (fun x => B x i j) ((-(R s * A s)) i j) s)
    (hTidalSymm : ∀ s ∈ Icc 0 (n / (-θ₀)), (R s)ᵀ = R s)
    (hTidalTrace : ∀ s ∈ Icc 0 (n / (-θ₀)), 0 ≤ (R s).trace)
    (hNormal : (A 0)ᵀ * B 0 = (B 0)ᵀ * A 0)
    (hRegular : 0 < (A 0).det) :
    ∃ s ∈ Ioc 0 (n / (-θ₀)), (A s).det = 0 := by
  sorry

/-- In flat space, `A(s) = 1 + s B₀` with `B₀ = !![-1, -1; 1, -1]` has initial expansion `-2` and
never becomes singular. Only the symmetry of the initial shape fails. -/
theorem jacobi_tensor_rotation_avoids_focus :
    (∀ s : ℝ, ∀ i j,
      HasDerivAt (fun x : ℝ => (!![1 - x, -x; x, 1 - x] : Matrix (Fin 2) (Fin 2) ℝ) i j)
      ((!![-1, -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) i j) s) ∧
    (!![-1, -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).trace = -2 ∧
    (!![-1, -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ ≠ !![-1, -1; 1, -1] ∧
    ∀ s : ℝ, 0 < (!![1 - s, -s; s, 1 - s] : Matrix (Fin 2) (Fin 2) ℝ).det := by
  sorry

end Coelestis.GeneralRelativity
