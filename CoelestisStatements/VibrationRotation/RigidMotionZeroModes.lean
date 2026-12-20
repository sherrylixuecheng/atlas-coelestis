import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Rigid-motion zero modes of the molecular Hessian (3N − 6 and 3N − 5)

A potential energy surface `V` of `N` atoms in three dimensions is invariant under rigid
translations and proper rotations. At a stationary configuration `x₀` its Hessian annihilates the
three translation vectors `(c)_a` and the three infinitesimal rotations `(ω × x₀_a)_a`. The map
`(c, ω) ↦ (c + ω × x₀_a)_a` is linear and injective when the configuration is not collinear, so
the Hessian has rank at most `3N − 6`. When at least two atoms are at different positions its
kernel is at most one-dimensional, which gives rank at most `3N − 5`; this covers collinear
configurations.

Setting and assumptions (each an explicit hypothesis):
* configurations are `x : Fin N → Fin 3 → ℝ` (atom `a` at `x a`);
* `hDiff`: `V` is differentiable everywhere, and `hHess`: its derivative `fderiv ℝ V` is
  differentiable at `x₀`. This is weaker than `C²`, which implies both; the Hessian is
  `fderiv ℝ (fderiv ℝ V) x₀`, and no symmetry of it is used;
* `hStationary`: `fderiv ℝ V x₀ = 0`;
* `hTrans`: `V (fun a => x a + c) = V x` for every translation `c` and every `x`;
* `hRot`: `V (fun a => R *ᵥ x a) = V x` for every `R ∈ SO(3)` (Mathlib's
  `Matrix.specialOrthogonalGroup (Fin 3) ℝ`) and every `x`. Invariance under the full group is
  assumed; the proof only uses the three one-parameter families of rotations about the coordinate
  axes;
* non-collinearity: some three atoms `a, b, d` have `(x₀ b - x₀ a) × (x₀ d - x₀ a) ≠ 0`;
* for the `3N − 5` bound: some two atoms have `x₀ a ≠ x₀ b`.

Rank means `Module.finrank` of the range of the Hessian viewed as a linear map from
configurations to linear functionals. Natural-number subtraction is used in `3 * N - 6`; the
non-collinear hypothesis forces `N ≥ 3`, and the proof gives `rank + 6 ≤ 3N`.

Not covered: equality of the rank with `3N − 6` (a nondegenerate minimum), mass weighting and the
Eckart frame (VR-02), the Wilson GF correspondence of nonzero modes (VR-17), the classification
of the stationary point, and anything beyond the Hessian at a single point.

Related: QF-123 (`goldstone_hessian_zero_mode`), the generic symmetry zero-mode lemma used for the
rotations; MD-03 (equivariance).

Catalogue id: VR-24 (extension of VR-01). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open Matrix

/-- The rigid-motion displacement `(c, ω) ↦ (c + ω × x_a)_a` at the configuration `x`: a
translation by `c` plus the infinitesimal rotation with angular velocity `ω`. -/
def rigidMode {N : ℕ} (x : Fin N → Fin 3 → ℝ) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] (Fin N → Fin 3 → ℝ) where
  toFun p a := p.1 + p.2 ⨯₃ x a
  map_add' p q := by
    funext a
    simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, Pi.add_apply]
    abel
  map_smul' r p := by
    funext a
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, Pi.smul_apply,
      RingHom.id_apply, smul_add]

/-- At a stationary point of a translation- and rotation-invariant potential, the Hessian
annihilates every rigid-motion displacement `(c + ω × x₀_a)_a`. -/
theorem hessian_rigidMode_eq_zero {N : ℕ} (V : (Fin N → Fin 3 → ℝ) → ℝ)
    (x₀ : Fin N → Fin 3 → ℝ)
    (hDiff : Differentiable ℝ V)
    (hHess : DifferentiableAt ℝ (fderiv ℝ V) x₀)
    (hStationary : fderiv ℝ V x₀ = 0)
    (hTrans : ∀ (c : Fin 3 → ℝ) (x : Fin N → Fin 3 → ℝ), V (fun a => x a + c) = V x)
    (hRot : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x : Fin N → Fin 3 → ℝ,
      V (fun a => R *ᵥ x a) = V x)
    (c ω : Fin 3 → ℝ) :
    fderiv ℝ (fderiv ℝ V) x₀ (rigidMode x₀ (c, ω)) = 0 := by
  sorry

/-- For a non-collinear configuration the six rigid-motion displacements are linearly
independent. -/
theorem rigidMode_injective_of_not_collinear {N : ℕ} (x : Fin N → Fin 3 → ℝ)
    (hNonCollinear : ∃ a b d : Fin N, (x b - x a) ⨯₃ (x d - x a) ≠ 0) :
    Function.Injective (rigidMode x) := by
  sorry

/-- **3N − 6.** At a stationary non-collinear configuration of a translation- and
rotation-invariant potential, the Hessian has rank at most `3N − 6`. -/
theorem finrank_range_hessian_le_of_not_collinear {N : ℕ} (V : (Fin N → Fin 3 → ℝ) → ℝ)
    (x₀ : Fin N → Fin 3 → ℝ)
    (hDiff : Differentiable ℝ V)
    (hHess : DifferentiableAt ℝ (fderiv ℝ V) x₀)
    (hStationary : fderiv ℝ V x₀ = 0)
    (hTrans : ∀ (c : Fin 3 → ℝ) (x : Fin N → Fin 3 → ℝ), V (fun a => x a + c) = V x)
    (hRot : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x : Fin N → Fin 3 → ℝ,
      V (fun a => R *ᵥ x a) = V x)
    (hNonCollinear : ∃ a b d : Fin N, (x₀ b - x₀ a) ⨯₃ (x₀ d - x₀ a) ≠ 0) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (fderiv ℝ V) x₀).toLinearMap) ≤ 3 * N - 6 := by
  sorry

/-- **3N − 5.** If at least two atoms are at different positions (in particular for a collinear
configuration that is not a single point), the Hessian has rank at most `3N − 5`. -/
theorem finrank_range_hessian_le_of_ne {N : ℕ} (V : (Fin N → Fin 3 → ℝ) → ℝ)
    (x₀ : Fin N → Fin 3 → ℝ)
    (hDiff : Differentiable ℝ V)
    (hHess : DifferentiableAt ℝ (fderiv ℝ V) x₀)
    (hStationary : fderiv ℝ V x₀ = 0)
    (hTrans : ∀ (c : Fin 3 → ℝ) (x : Fin N → Fin 3 → ℝ), V (fun a => x a + c) = V x)
    (hRot : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x : Fin N → Fin 3 → ℝ,
      V (fun a => R *ᵥ x a) = V x)
    (hDistinct : ∃ a b : Fin N, x₀ a ≠ x₀ b) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (fderiv ℝ V) x₀).toLinearMap) ≤ 3 * N - 5 := by
  sorry

end Coelestis.VibrationRotation
