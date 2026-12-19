import Coelestis.ParticlePhysics.SU2FourModePfaffian

/-!
# PP-14 · Kernel of the coupled skew crossing

For the oriented four-mode real skew family with a nonsingular regular
pair, solve the first two rows for the regular coordinates. Substitution
shows that the remaining two kernel constraints are exactly the signed
Schur coefficient times the crossing coordinates. A Pfaffian zero thus
gives a genuine two-parameter kernel even with nonzero coupling. This
finite calculation leaves the reduction of the continuum Dirac family
and its mod-two index open.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix

namespace Coelestis.ParticlePhysics

/-- Solve the regular coordinates of a kernel vector in terms of the crossing pair. -/
theorem su2_coupled_kernel_iff (r a b c d s : ℝ) (hr : r ≠ 0) (v : Fin 4 → ℝ) :
    su2FourModeMatrix r a b c d s *ᵥ v = 0 ↔
      v 0 = (c * v 2 + d * v 3) / r ∧
      v 1 = -(a * v 2 + b * v 3) / r ∧
      (s - (a * d - b * c) / r) * v 2 = 0 ∧
      (s - (a * d - b * c) / r) * v 3 = 0 := by
  let w := su2FourModeMatrix r a b c d s *ᵥ v
  have h0 : w 0 = r * v 1 + a * v 2 + b * v 3 := by
    simp [w, su2FourModeMatrix, mulVec, dotProduct, Fin.sum_univ_four]
  have h1 : w 1 = -r * v 0 + c * v 2 + d * v 3 := by
    simp [w, su2FourModeMatrix, mulVec, dotProduct, Fin.sum_univ_four]
  have h2 : w 2 = -a * v 0 - c * v 1 + s * v 3 := by
    simp [w, su2FourModeMatrix, mulVec, dotProduct, Fin.sum_univ_four]
    <;> ring
  have h3 : w 3 = -b * v 0 - d * v 1 - s * v 2 := by
    simp [w, su2FourModeMatrix, mulVec, dotProduct, Fin.sum_univ_four]
    <;> ring
  have hRest (hx : v 0 = (c * v 2 + d * v 3) / r)
      (hy : v 1 = -(a * v 2 + b * v 3) / r) :
      w 2 = (s - (a * d - b * c) / r) * v 3 ∧
      w 3 = -((s - (a * d - b * c) / r) * v 2) := by
    constructor
    · rw [h2, hx, hy]
      field_simp [hr] <;> ring
    · rw [h3, hx, hy]
      field_simp [hr] <;> ring
  change w = 0 ↔ _
  constructor
  · intro hw
    have hx : v 0 = (c * v 2 + d * v 3) / r := by
      have h := h1
      rw [hw, Pi.zero_apply] at h
      apply (eq_div_iff hr).mpr
      linear_combination h
    have hy : v 1 = -(a * v 2 + b * v 3) / r := by
      have h := h0
      rw [hw, Pi.zero_apply] at h
      apply (eq_div_iff hr).mpr
      linear_combination -h
    obtain ⟨hPair₂, hPair₃⟩ := hRest hx hy
    rw [hw, Pi.zero_apply] at hPair₂ hPair₃
    exact ⟨hx, hy, neg_eq_zero.mp hPair₃.symm, hPair₂.symm⟩
  · rintro ⟨hx, hy, hv₂, hv₃⟩
    obtain ⟨hPair₂, hPair₃⟩ := hRest hx hy
    have hw₀ : w 0 = 0 := by
      rw [h0, hy]
      field_simp [hr] <;> ring
    have hw₁ : w 1 = 0 := by
      rw [h1, hx]
      field_simp [hr] <;> ring
    have hw₂ : w 2 = 0 := hPair₂.trans hv₃
    have hw₃ : w 3 = 0 := by rw [hPair₃, hv₂, neg_zero]
    funext i
    fin_cases i
    · exact hw₀
    · exact hw₁
    · exact hw₂
    · exact hw₃

/-- The Pfaffian zero is equivalent to existence of a nonzero zero mode. -/
theorem su2_coupled_pfaffian_zero_iff (r a b c d s : ℝ) (hr : r ≠ 0) :
    su2PfaffianFour (su2FourModeMatrix r a b c d s) = 0 ↔
      ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ su2FourModeMatrix r a b c d s *ᵥ v = 0 := by
  rw [su2_four_mode_pfaffian_schur _ _ _ _ _ _ hr]
  constructor
  · intro hp
    have hk := (mul_eq_zero.mp hp).resolve_left hr
    let v : Fin 4 → ℝ := ![c / r, -a / r, 1, 0]
    have hv : v ≠ 0 := by
      intro hz
      have h := congrFun hz (2 : Fin 4)
      norm_num [v] at h
    exact ⟨v, hv, (su2_coupled_kernel_iff r a b c d s hr v).mpr (by simp [v, hk])⟩
  · rintro ⟨v, hv, hKernel⟩
    obtain ⟨h₀, h₁, h₂, h₃⟩ := (su2_coupled_kernel_iff r a b c d s hr v).mp hKernel
    by_contra hp
    have hk : s - (a * d - b * c) / r ≠ 0 := fun hz => hp (by simp [hz])
    have hv₂ := (mul_eq_zero.mp h₂).resolve_left hk
    have hv₃ := (mul_eq_zero.mp h₃).resolve_left hk
    rw [hv₂, hv₃] at h₀ h₁
    simp only [mul_zero, add_zero, neg_zero, zero_div] at h₀ h₁
    apply hv
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact hv₂
    · exact hv₃

end Coelestis.ParticlePhysics
