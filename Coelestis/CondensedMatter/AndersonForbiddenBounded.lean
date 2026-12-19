import Mathlib

/-!
# CD-07 · Bounded solutions decay in a deterministic forbidden half-line

With a uniform gap r+r⁻¹>2, a bounded solution is bounded by
its exponentially decaying boundary barrier. A positive excess
over that barrier would force a positive increment and then
at least linear growth. The boundedness condition replaces the
assumed vanishing boundary condition at infinity. The random
in-spectrum localization theorem remains separate.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

theorem anderson_forbidden_bounded_decay (V u : ℕ → ℝ) (E r M : ℝ)
    (hr : 0 < r) (hr₁ : r < 1)
    (hrec : ∀ n, u (n + 2) + u n = (E - V (n + 1)) * u (n + 1))
    (hgap : ∀ n, r + r⁻¹ ≤ |E - V (n + 1)|)
    (hM : ∀ n, |u n| ≤ M) (n : ℕ) :
    |u n| ≤ |u 0| * r ^ n := by
  let K := r + r⁻¹
  let w (k : ℕ) := |u k| - |u 0| * r ^ k
  have hK : 2 ≤ K := by
    have h : (2 - r) * r ≤ 1 := by nlinarith [sq_nonneg (r - 1)]
    have h' := (le_div_iff₀ hr).mpr h
    dsimp [K]
    rw [inv_eq_one_div]
    linarith
  have hbar (k : ℕ) : r ^ (k + 2) + r ^ k = K * r ^ (k + 1) := by
    rw [pow_succ r (k + 1), pow_succ r k]
    dsimp [K]
    field_simp [hr.ne'] <;> ring
  have hwrec (k : ℕ) : K * w (k + 1) ≤ w (k + 2) + w k := by
    have h := mul_le_mul_of_nonneg_right (hgap k) (abs_nonneg (u (k + 1)))
    rw [← abs_mul, ← hrec] at h
    have h' := abs_add_le (u (k + 2)) (u k)
    have h'' := congrArg (fun y : ℝ => |u 0| * y) (hbar k)
    change K * |u (k + 1)| ≤ _ at h
    dsimp [w]
    nlinarith only [h, h', h'']
  have hwM (k : ℕ) : w k ≤ M :=
    (sub_le_self _ (mul_nonneg (abs_nonneg _) (pow_nonneg hr.le _))).trans (hM k)
  by_contra! hn
  have hex : ∃ j, 0 < w j := ⟨n, sub_pos.mpr hn⟩
  let j := Nat.find hex
  have hj : 0 < w j := Nat.find_spec hex
  have h0 : w 0 = 0 := by simp [w]
  have hjne : j ≠ 0 := by intro he; simp [he, h0] at hj
  obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hkp : 0 < w (k + 1) := hk ▸ hj
  have hprev : w k ≤ 0 :=
    le_of_not_gt (Nat.find_min hex (by change k < j; omega))
  let d := w (k + 1)
  have hd : 0 < d := hkp
  have hall (m : ℕ) :
      d + (m : ℝ) * d ≤ w (k + m + 1) ∧ d ≤ w (k + m + 1) - w (k + m) := by
    induction m with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul, add_zero, d] using
        (And.intro (le_refl (w (k + 1))) (by linarith : w (k + 1) ≤ w (k + 1) - w k))
    | succ m ih =>
      have hnpos : 0 ≤ w (k + m + 1) :=
        (add_nonneg hd.le (mul_nonneg (Nat.cast_nonneg m) hd.le)).trans ih.1
      have hstep := hwrec (k + m)
      have hb := mul_le_mul_of_nonneg_right hK hnpos
      rw [show k + m.succ + 1 = k + m + 2 by omega,
        show k + m.succ = k + m + 1 by omega, Nat.cast_succ]
      constructor <;> nlinarith only [ih.1, ih.2, hb, hstep]
  obtain ⟨m, hm⟩ := exists_nat_gt (M / d)
  have hm' : M < (m : ℝ) * d := (div_lt_iff₀ hd).mp hm
  have h := (hall m).1.trans (hwM (k + m + 1))
  linarith

end Coelestis.CondensedMatter