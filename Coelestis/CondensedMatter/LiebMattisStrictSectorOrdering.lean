import Mathlib

/-!
# CD-22 · Strict energy ordering at a highest-weight sector ground state

A positive-magnetization energy eigenvector descends to the next sector
at the same energy. The adjoint raising map does not kill the descended
vector. If the next sector has a simple ground state killed by raising,
the descended vector therefore lies strictly above that ground energy.
This gives the adjacent-sector comparison used above the Lieb–Mattis
ground spin once the highest-weight reference and sector simplicity
have been identified.

## CD-22 · Descent of an energy eigenstate in positive magnetization

For an adjoint pair of spin-ladder operators with the spin commutator,
a nonzero eigenstate of positive magnetization cannot vanish under
lowering. When the Hamiltonian commutes with lowering, the resulting
state has the same energy and one unit less magnetization.
The operators and their commutation relations are explicit hypotheses.
The bipartite reference multiplet and the ordering of its sector
energies require further construction.
-/

set_option autoImplicit false
open scoped InnerProductSpace

namespace Coelestis.CondensedMatter

theorem lieb_mattis_ladder_descent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H Z R L : E →ₗ[ℝ] E) (v : E) (hv : v ≠ 0) (e m : ℝ) (hm : 0 < m)
    (hH : H v = e • v) (hZ : Z v = m • v)
    (hAdj : ∀ x y, ⟪R x, y⟫_ℝ = ⟪x, L y⟫_ℝ)
    (hRL : ∀ x, R (L x) - L (R x) = (2 : ℝ) • Z x)
    (hZL : ∀ x, Z (L x) - L (Z x) = -L x)
    (hHL : ∀ x, H (L x) = L (H x)) :
    L v ≠ 0 ∧ H (L v) = e • L v ∧ Z (L v) = (m - 1) • L v := by
  have h := congrArg (fun x => ⟪x, v⟫_ℝ) (hRL v)
  have h₁ : ⟪R (L v), v⟫_ℝ = ‖L v‖ ^ 2 := by
    rw [hAdj, real_inner_self_eq_norm_sq]
  have h₂ : ⟪L (R v), v⟫_ℝ = ‖R v‖ ^ 2 := by
    rw [real_inner_comm, ← hAdj, real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, h₁, h₂, hZ, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h
  have hp : 0 < 2 * (m * ‖v‖ ^ 2) :=
    mul_pos (by norm_num) (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    simp only [hzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    linarith [sq_nonneg ‖R v‖]
  · rw [hHL, hH, map_smul]
  · have h := hZL v
    rw [hZ, map_smul] at h
    rw [sub_smul, one_smul]
    exact (sub_eq_iff_eq_add.mp h).trans (by abel)

/-- When the lower sector ground ray is annihilated by raising, a
nonzero descended vector has strictly higher energy. -/
theorem lieb_mattis_strict_descent_energy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H Z R L : E →ₗ[ℝ] E) (v w : E) (e e₀ m : ℝ)
    (hAdj : ∀ x y, ⟪R x, y⟫_ℝ = ⟪x, L y⟫_ℝ)
    (hL : L v ≠ 0) (hH : H (L v) = e • L v) (hZ : Z (L v) = m • L v)
    (hw : R w = 0)
    (hmin : ∀ (u : E) (a : ℝ), u ≠ 0 → Z u = m • u → H u = a • u → e₀ ≤ a)
    (hsimple : ∀ u : E, Z u = m • u → H u = e₀ • u → ∃ c : ℝ, u = c • w) :
    e₀ < e := by
  apply lt_of_le_of_ne (hmin _ _ hL hZ hH)
  intro he
  have hEig : H (L v) = e₀ • L v := by simpa only [he] using hH
  obtain ⟨c, hc⟩ := hsimple _ hZ hEig
  have hzero : R (L v) = 0 := by rw [hc, map_smul, hw, smul_zero]
  have h := hAdj (L v) v
  rw [hzero, inner_zero_left, real_inner_self_eq_norm_sq] at h
  exact (sq_pos_of_pos (norm_pos_iff.mpr hL)).ne' h.symm

/-- Strict adjacent-sector ordering whenever the lower sector has a
simple highest-weight ground state. -/
theorem lieb_mattis_strict_adjacent_energy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H Z R L : E →ₗ[ℝ] E) (v w : E) (e e₀ m : ℝ)
    (hv : v ≠ 0) (hm : 0 < m)
    (hH : H v = e • v) (hZ : Z v = m • v)
    (hAdj : ∀ x y, ⟪R x, y⟫_ℝ = ⟪x, L y⟫_ℝ)
    (hRL : ∀ x, R (L x) - L (R x) = (2 : ℝ) • Z x)
    (hZL : ∀ x, Z (L x) - L (Z x) = -L x)
    (hHL : ∀ x, H (L x) = L (H x))
    (hw : R w = 0)
    (hmin : ∀ (u : E) (a : ℝ), u ≠ 0 → Z u = (m - 1) • u →
      H u = a • u → e₀ ≤ a)
    (hsimple : ∀ u : E, Z u = (m - 1) • u → H u = e₀ • u → ∃ c : ℝ, u = c • w) :
    e₀ < e := by
  obtain ⟨hnz, hHe, hZe⟩ := lieb_mattis_ladder_descent H Z R L v hv e m hm hH hZ
    hAdj hRL hZL hHL
  exact lieb_mattis_strict_descent_energy H Z R L v w e e₀ (m - 1)
    hAdj hnz hHe hZe hw hmin hsimple

end Coelestis.CondensedMatter
