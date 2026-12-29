import Mathlib

/-!
# QF-31 · Ground-state reference overlap from a free gap and a small perturbation

The free reference is a unit eigenvector. The free Hamiltonian has a
positive Rayleigh gap on its orthogonal complement. The interacting state
is a unit Rayleigh minimizer for the sum of the free Hamiltonian and a
bounded perturbation. Decomposition along the free reference bounds the
free energy excess from below by the gap times the perpendicular weight.
The variational comparison with the free reference bounds that excess
above by twice the perturbation norm. In particular, a perturbation of
norm below half the free gap makes the endpoint overlap nonzero.

This supplies an endpoint hypothesis for intermediate normalization.
Existence of a minimizer and the dynamical adiabatic limit are separate
steps. For the role of this overlap in Gell–Mann–Low normalization, see
Molinari, arXiv:math-ph/0612030, equation (4).
-/

set_option autoImplicit false

open Complex
open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem gellMannLow_rayleigh_overlap_bound (H₀ V : E →L[ℂ] E)
    (hSelf : IsSelfAdjoint H₀) (φ ψ : E) (E₀ gap : ℝ)
    (hgap : 0 < gap) (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    (hEigen : H₀ φ = (E₀ : ℂ) • φ)
    (hCoercive : ∀ x : E, ⟪φ, x⟫_ℂ = 0 →
      (E₀ + gap) * ‖x‖ ^ 2 ≤ (⟪x, H₀ x⟫_ℂ).re)
    (hMin : ∀ x : E, ‖x‖ = 1 →
      (⟪ψ, (H₀ + V) ψ⟫_ℂ).re ≤ (⟪x, (H₀ + V) x⟫_ℂ).re) :
    1 - 2 * ‖V‖ / gap ≤ ‖⟪φ, ψ⟫_ℂ‖ ^ 2 := by
  let z := ⟪φ, ψ⟫_ℂ
  let y := z • φ
  let w := ψ - y
  have hsplit : y + w = ψ := by dsimp [w]; abel
  have hw : ⟪φ, w⟫_ℂ = 0 := by
    dsimp only [w, y, z]
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ]
    simp
  have hyw : ⟪y, w⟫_ℂ = 0 := by rw [show y = z • φ from rfl, inner_smul_left, hw, mul_zero]
  have hnorm : ‖y‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
    simpa only [hsplit, hψ, one_mul, pow_two] using
      (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y w hyw).symm
  have hY : H₀ y = (E₀ : ℂ) • y := by dsimp only [y]; rw [map_smul, hEigen, smul_comm]
  have hcross_yw : ⟪y, H₀ w⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hSelf.star_eq, hY, inner_smul_left, hyw, mul_zero]
  have hcross_wy : ⟪w, H₀ y⟫_ℂ = 0 := by
    rw [hY, inner_smul_right, inner_eq_zero_symm.mp hyw, mul_zero]
  have hRealNorm (u : E) : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  have heigen_y : (⟪y, H₀ y⟫_ℂ).re = E₀ * ‖y‖ ^ 2 := by
    rw [hY, inner_smul_right, Complex.re_ofReal_mul, hRealNorm]
  have hy_norm : ‖y‖ = ‖z‖ := by simp [y, norm_smul, hφ]
  have hfree : E₀ + gap * (1 - ‖z‖ ^ 2) ≤ (⟪ψ, H₀ ψ⟫_ℂ).re := by
    have hP : ‖w‖ ^ 2 = 1 - ‖z‖ ^ 2 := by rw [hy_norm] at hnorm; linarith
    rw [← hsplit, map_add, inner_add_left, inner_add_right, inner_add_right,
      hcross_yw, hcross_wy, add_zero, zero_add, Complex.add_re, heigen_y, ← hP]
    calc
      _ = E₀ * (‖y‖ ^ 2 + ‖w‖ ^ 2) + gap * ‖w‖ ^ 2 := by rw [hnorm, mul_one]
      _ = E₀ * ‖y‖ ^ 2 + (E₀ + gap) * ‖w‖ ^ 2 := by ring
      _ ≤ _ := add_le_add (le_refl _) (hCoercive w hw)
  have hV (x : E) (hx : ‖x‖ = 1) : |(⟪x, V x⟫_ℂ).re| ≤ ‖V‖ := by
    calc
      _ ≤ ‖⟪x, V x⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖x‖ * ‖V x‖ := norm_inner_le_norm _ _
      _ ≤ ‖V‖ := by simpa only [hx, one_mul, mul_one] using V.le_opNorm x
  have htrial := hMin φ hφ
  simp only [ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re] at htrial
  have hfree_φ : (⟪φ, H₀ φ⟫_ℂ).re = E₀ := by
    rw [hEigen, inner_smul_right, Complex.re_ofReal_mul, hRealNorm, hφ, one_pow, mul_one]
  rw [hfree_φ] at htrial
  have hUpper := (abs_le.mp (hV φ hφ)).2
  have hLower := (abs_le.mp (hV ψ hψ)).1
  have hexcess : gap * (1 - ‖z‖ ^ 2) ≤ 2 * ‖V‖ := by linarith
  have hdivision : 1 - ‖z‖ ^ 2 ≤ 2 * ‖V‖ / gap :=
    (le_div_iff₀ hgap).mpr (by simpa only [mul_comm] using hexcess)
  change 1 - 2 * ‖V‖ / gap ≤ ‖z‖ ^ 2
  linarith

theorem gellMannLow_rayleigh_overlap_ne_zero (H₀ V : E →L[ℂ] E)
    (hSelf : IsSelfAdjoint H₀) (φ ψ : E) (E₀ gap : ℝ)
    (hgap : 0 < gap) (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    (hEigen : H₀ φ = (E₀ : ℂ) • φ)
    (hCoercive : ∀ x : E, ⟪φ, x⟫_ℂ = 0 →
      (E₀ + gap) * ‖x‖ ^ 2 ≤ (⟪x, H₀ x⟫_ℂ).re)
    (hMin : ∀ x : E, ‖x‖ = 1 →
      (⟪ψ, (H₀ + V) ψ⟫_ℂ).re ≤ (⟪x, (H₀ + V) x⟫_ℂ).re)
    (hSmall : 2 * ‖V‖ < gap) :
    ⟪φ, ψ⟫_ℂ ≠ 0 := by
  intro hz
  have h := gellMannLow_rayleigh_overlap_bound H₀ V hSelf φ ψ E₀ gap
    hgap hφ hψ hEigen hCoercive hMin
  have hp : 0 < 1 - 2 * ‖V‖ / gap := sub_pos.mpr (by
    apply (div_lt_iff₀ hgap).mpr
    simpa using hSmall)
  rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  exact (not_le_of_gt hp) h

end Coelestis.QuantumFieldTheory
