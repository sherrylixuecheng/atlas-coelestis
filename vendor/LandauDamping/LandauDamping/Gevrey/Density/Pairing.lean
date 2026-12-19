/-
# The `i(ξ−kτ)·E(τ,ℓ)` pairing of `eq:P11-Hnl` (P11 item 22's carrier layer)

In `eq:P11-Hnl` and `eq:P11-THL` the source writes `i(ξ−kτ) · E(τ,ℓ)` as a juxtaposition of two
`ℂ^d`-valued quantities. That juxtaposition is a **bilinear dot product**, not the sesquilinear inner
product of `EuclideanSpace ℂ (Fin d)`: no conjugation appears on either factor in the source, and the
whole expression is the `ξ`-Fourier symbol of `∇_v · (E f)`, which is bilinear in `(∇, E)`.

Getting that pairing and its coercions right is what the P11 blueprint calls "the remaining carrier
work ... the reason item 22 is *not* a transcription exercise even with the formula pinned". This file
does exactly that, and composes it with the two landed pointwise inputs (`lem:P11-prefactor`,
`lem:P11-field`) into the bound item 22's Step 3 consumes.

**What is here is the carrier layer only.** `lem:P11-majorant` itself — the `dξ dτ` double integral of
the `ℓ`-sum, with its four proof steps — is not in this file; see the deferral register.
-/
import Mathlib
import LandauDamping.Gevrey.Density.Splitting

open CylinderFourier
open Geometry
open PeriodicBox

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## The two carriers -/

/-- The real velocity-frequency vector, viewed in `ℂ^d`. -/
noncomputable def cvec (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun j => ((v j : ℝ) : ℂ)

@[simp]
theorem cvec_apply (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    cvec v j = ((v j : ℝ) : ℂ) := rfl

/-- The coercion is an isometry: `‖cvec v‖ = ‖v‖`. -/
theorem norm_cvec (v : EuclideanSpace ℝ (Fin d)) : ‖cvec v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => ?_)
  rw [cvec_apply, Complex.norm_real, Real.norm_eq_abs]

/-- **The bilinear coordinate pairing** the source writes as juxtaposition: `x · y = Σ_j x_j y_j`.

Deliberately **not** `inner`: `EuclideanSpace ℂ`'s inner product conjugates its first argument, and
the source's expression does not. Writing `inner` here would silently conjugate `i(ξ−kτ)` and flip a
sign in the reaction term — the kind of drift that no elaboration check would catch. -/
noncomputable def cdot (x y : EuclideanSpace ℂ (Fin d)) : ℂ := ∑ j, x j * y j

/-- Cauchy–Schwarz for the bilinear pairing: `‖x · y‖ ≤ ‖x‖‖y‖`.

Through the *discrete* Cauchy–Schwarz inequality `Real.sum_sqrt_mul_sqrt_le` on the coordinate norms
rather than through `norm_inner_le_norm`, precisely because `cdot` is not `inner`. -/
theorem norm_cdot_le (x y : EuclideanSpace ℂ (Fin d)) : ‖cdot x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [cdot]
  refine le_trans (norm_sum_le _ _) ?_
  have hpt : ∀ j : Fin d, ‖x j * y j‖ = Real.sqrt (‖x j‖ ^ 2) * Real.sqrt (‖y j‖ ^ 2) := by
    intro j
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), norm_mul]
  rw [Finset.sum_congr rfl fun j _ => hpt j, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact Real.sum_sqrt_mul_sqrt_le Finset.univ (fun j => sq_nonneg ‖x j‖) (fun j => sq_nonneg ‖y j‖)

/-- Multiplying by `i` does not change the norm of a coerced real vector. -/
theorem norm_smul_I_cvec (v : EuclideanSpace ℝ (Fin d)) :
    ‖(Complex.I : ℂ) • cvec v‖ = ‖v‖ := by
  rw [norm_smul, Complex.norm_I, one_mul, norm_cvec]

/-! ## The composite pointwise bound of item 22's Step 3 -/

/-- **`eq:P11-prefactor` composed with `eq:P11-HW`, in the pairing carrier.**

For `ℓ ≠ 0` and `0 ≤ τ`,

`‖i(ξ−kτ) · E(τ,ℓ)‖ ≤ 2·C_W·⟨L⟩·⟨M⟩·‖ρ̂(τ,ℓ)‖`,   `L = (ℓ,ℓτ)`, `M = (k−ℓ,ξ−ℓτ)`.

This is exactly what item 22's Step 3 spends: Cauchy–Schwarz on the pairing, then the landed
`norm_sub_smul_le_two_mul` (`lem:P11-prefactor`, where `ℓ ≠ 0` is used) on the gradient factor and
`norm_fieldSymbol_le_of_sup` (`lem:P11-field`, the `(H_W)` hypothesis in its weakest form) on the
field factor.

`0 ≤ C_W` is **not** a hypothesis: it follows from `hW` at the given `ℓ ≠ 0`, since the left side of
that bound is a product of norms. -/
theorem norm_cdot_field_le {C_W : ℝ} (W rho : LatticeVec d → ℂ)
    (hW : ∀ l : LatticeVec d, l ≠ 0 → latticeNorm l * ‖W l‖ ≤ C_W)
    (k : LatticeVec d) {l : LatticeVec d} (hl : l ≠ 0) {tau : ℝ} (htau : 0 ≤ tau)
    (xi : EuclideanSpace ℝ (Fin d)) :
    ‖cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k)) (fieldSymbol W rho l)‖
      ≤ 2 * C_W * mixedBracket l (tau • latticeToEuclidean l)
          * mixedBracket (k - l) (xi - tau • latticeToEuclidean l) * ‖rho l‖ := by
  have hCW0 : (0 : ℝ) ≤ C_W :=
    le_trans (mul_nonneg (latticeNorm_nonneg l) (norm_nonneg _)) (hW l hl)
  have hgrad : ‖(Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k)‖
      ≤ 2 * mixedBracket l (tau • latticeToEuclidean l)
          * mixedBracket (k - l) (xi - tau • latticeToEuclidean l) := by
    rw [norm_smul_I_cvec]
    exact norm_sub_smul_le_two_mul k hl htau xi
  have hfield : ‖fieldSymbol W rho l‖ ≤ C_W * ‖rho l‖ :=
    norm_fieldSymbol_le_of_sup W rho hW hl
  have hgrad0 : (0 : ℝ) ≤ 2 * mixedBracket l (tau • latticeToEuclidean l)
      * mixedBracket (k - l) (xi - tau • latticeToEuclidean l) := by
    have h1 : (0 : ℝ) < mixedBracket l (tau • latticeToEuclidean l) := mixedBracket_pos _ _
    have h2 : (0 : ℝ) < mixedBracket (k - l) (xi - tau • latticeToEuclidean l) :=
      mixedBracket_pos _ _
    positivity
  refine le_trans (norm_cdot_le _ _) (le_trans (mul_le_mul hgrad hfield (norm_nonneg _) hgrad0) ?_)
  exact le_of_eq (by ring)

end LandauDamping.Density
