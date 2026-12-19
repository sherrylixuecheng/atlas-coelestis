import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
import Mathlib.Tactic

/-!
# Covariant back-to-back coordinates for a massless pair (QF-22 supplement)

Two noncollinear future null momenta with positive Minkowski product
define their common center-of-momentum axis without choosing spatial
coordinates. The normalized sum is unit future timelike, and the normalized
difference is orthogonal unit spacelike. Each original momentum has the same
time coefficient and opposite axial coefficients. Linear transformations
fixing both axes therefore fix the momenta. The transformation of helicity
states and the forward charge limit remain open.
-/

open Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false


/-- The total momentum and momentum difference define normalized covariant
back-to-back axes for a null pair with positive product. -/
theorem massless_back_to_back_axes {d : ℕ} (p q : Lorentz.Vector d)
    (hp : ⟪p, p⟫ₘ = 0) (hq : ⟪q, q⟫ₘ = 0)
    (hpFuture : 0 < p.timeComponent) (hqFuture : 0 < q.timeComponent)
    (hPair : 0 < ⟪p, q⟫ₘ) :
    let M := Real.sqrt (2 * ⟪p, q⟫ₘ)
    let T := M⁻¹ • (p + q)
    let L := M⁻¹ • (p - q)
    0 < M ∧ 0 < T.timeComponent ∧
      ⟪T, T⟫ₘ = 1 ∧ ⟪L, L⟫ₘ = -1 ∧ ⟪T, L⟫ₘ = 0 ∧
      p = (M / 2) • (T + L) ∧ q = (M / 2) • (T - L) := by
  let M := Real.sqrt (2 * ⟪p, q⟫ₘ)
  let T := M⁻¹ • (p + q)
  let L := M⁻¹ • (p - q)
  change 0 < M ∧ 0 < T.timeComponent ∧
      ⟪T, T⟫ₘ = 1 ∧ ⟪L, L⟫ₘ = -1 ∧ ⟪T, L⟫ₘ = 0 ∧
      p = (M / 2) • (T + L) ∧ q = (M / 2) • (T - L)
  have hM : 0 < M := Real.sqrt_pos.2 (by positivity)
  have hMSq : M ^ 2 = 2 * ⟪p, q⟫ₘ := Real.sq_sqrt (by positivity)
  have hT : ⟪p + q, p + q⟫ₘ = M ^ 2 := by
    rw [minkowskiProduct_add_self, hp, hq, hMSq]
    ring
  have hL : ⟪p - q, p - q⟫ₘ = -(M ^ 2) := by
    simp only [map_sub, sub_apply, hp, hq, minkowskiProduct_symm q p, hMSq]
    ring
  have hTL : ⟪p + q, p - q⟫ₘ = 0 := by
    simp only [map_add, map_sub, add_apply, sub_apply, hp, hq,
      minkowskiProduct_symm q p]
    ring
  have hHalf : (M / 2) * M⁻¹ = (1 / 2 : ℝ) := by
    field_simp [hM.ne']
  refine ⟨hM, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < M⁻¹ * (p.timeComponent + q.timeComponent)
    exact mul_pos (inv_pos.mpr hM) (add_pos hpFuture hqFuture)
  · dsimp only [T]
    rw [minkowskiProduct_smul_self, hT, ← mul_pow, inv_mul_cancel₀ hM.ne']
    norm_num
  · dsimp only [L]
    rw [minkowskiProduct_smul_self, hL, mul_neg, ← mul_pow, inv_mul_cancel₀ hM.ne']
    norm_num
  · simp only [T, L, map_smul, smul_apply, smul_eq_mul, hTL, mul_zero]
  · dsimp only [T, L]
    rw [_root_.smul_add, smul_smul, smul_smul, hHalf]
    module
  · dsimp only [T, L]
    rw [_root_.smul_sub, smul_smul, smul_smul, hHalf]
    module

/-- A linear axis rotation fixing the normalized axes fixes both momenta. -/
theorem massless_back_to_back_rotation_fixes {d : ℕ} (p q T L : Lorentz.Vector d)
    (E : ℝ) (Λ : Lorentz.Vector d →ₗ[ℝ] Lorentz.Vector d)
    (hp : p = E • (T + L)) (hq : q = E • (T - L))
    (hT : Λ T = T) (hL : Λ L = L) :
    Λ p = p ∧ Λ q = q := by
  constructor
  · rw [hp, map_smul, map_add, hT, hL]
  · rw [hq, map_smul, map_sub, hT, hL]
end Coelestis.QuantumFieldTheory
