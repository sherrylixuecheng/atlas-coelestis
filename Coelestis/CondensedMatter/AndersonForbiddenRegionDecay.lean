import Mathlib

/-!
# CD-07 · Exponential bound in a uniformly forbidden half-line region

For a one-dimensional discrete Schrödinger recurrence, suppose the
energy is uniformly separated from all site potentials by at least
r+r⁻¹ with 0<r<1. A solution tending to zero at infinity is bounded
by its boundary value times rⁿ. Compare the absolute solution to the
exponential barrier, and use the discrete maximum principle.
Localization inside the random spectrum needs probabilistic estimates
with no such pointwise separation.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.CondensedMatter

theorem anderson_forbidden_region_exp_decay (V u : ℕ → ℝ) (E r : ℝ)
    (hr : 0 < r) (hr₁ : r < 1)
    (hrec : ∀ n, u (n + 2) + u n = (E - V (n + 1)) * u (n + 1))
    (hgap : ∀ n, r + r⁻¹ ≤ |E - V (n + 1)|)
    (hzero : Tendsto u atTop (𝓝 0)) (n : ℕ) :
    |u n| ≤ |u 0| * r ^ n := by
  let K := r + r⁻¹
  let w (n : ℕ) := |u n| - |u 0| * r ^ n
  have hK : 2 ≤ K := by
    dsimp [K]
    have hk : (2 - r) * r ≤ 1 := by nlinarith [sq_nonneg (r - 1)]
    have h := (le_div_iff₀ hr).2 hk
    rw [inv_eq_one_div]
    linarith
  have hbar (j : ℕ) : r ^ (j + 2) + r ^ j = K * r ^ (j + 1) := by
    dsimp [K]
    rw [pow_add, pow_succ r j]
    field_simp [hr.ne'] <;> ring
  have hwrec (j : ℕ) : K * w (j + 1) ≤ w (j + 2) + w j := by
    have h := mul_le_mul_of_nonneg_right (hgap j) (abs_nonneg (u (j + 1)))
    rw [← abs_mul, ← hrec] at h
    have ha := abs_add_le (u (j + 2)) (u j)
    have hb := congrArg (fun y : ℝ => |u 0| * y) (hbar j)
    change K * (|u (j + 1)| - |u 0| * r ^ (j + 1)) ≤
      |u (j + 2)| - |u 0| * r ^ (j + 2) + (|u j| - |u 0| * r ^ j)
    nlinarith only [h, ha, hb]
  have hlim : Tendsto w atTop (𝓝 0) := by
    simpa [w] using hzero.abs.sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁).const_mul |u 0|)
  by_contra! hn
  have hex : ∃ j, 0 < w j := ⟨n, sub_pos.mpr hn⟩
  have hw₀ : w 0 = 0 := by simp [w]
  have hminpos : 0 < w (Nat.find hex) := Nat.find_spec hex
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
    cases hk : Nat.find hex with
    | zero => simp [hk, hw₀] at hminpos
    | succ j => exact ⟨j, rfl⟩
  have hjpos : 0 < w (j + 1) := hj ▸ hminpos
  have hjprev : w j ≤ 0 := le_of_not_gt (Nat.find_min hex (by omega))
  have hstep (k : ℕ) (hk₁ : 0 ≤ w (k + 1)) (hk₂ : w k ≤ w (k + 1)) :
      w (k + 1) ≤ w (k + 2) := by
    have hm := mul_le_mul_of_nonneg_right hK hk₁
    linarith [hwrec k]
  have hall (k : ℕ) : w (j + 1) ≤ w (j + k + 1) ∧ w (j + k) ≤ w (j + k + 1) := by
    induction k with
    | zero => exact ⟨by simp, by simpa using hjprev.trans hjpos.le⟩
    | succ k ih =>
      have h := hstep (j + k) (hjpos.le.trans ih.1) ih.2
      exact ⟨ih.1.trans h, h⟩
  have hsmall : ∀ᶠ k in atTop, w k < w (j + 1) :=
    hlim.eventually (gt_mem_nhds hjpos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  exact (not_lt_of_ge (hall N).1) (hN _ (by omega))

theorem anderson_forbidden_region_exp_decay_at_zero (V u : ℕ → ℝ) (E r : ℝ)
    (hr : 0 < r) (hr₁ : r < 1)
    (hrec : ∀ n, u (n + 2) + u n = (E - V (n + 1)) * u (n + 1))
    (hgap : ∀ n, r + r⁻¹ ≤ |E - V (n + 1)|)
    (hzero : Tendsto u atTop (𝓝 0)) :
    |u 0| ≤ |u 0| * r ^ 0 := by
  simpa using (anderson_forbidden_region_exp_decay V u E r hr hr₁ hrec hgap hzero 0)

end Coelestis.CondensedMatter
