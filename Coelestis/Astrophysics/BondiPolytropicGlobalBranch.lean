import Mathlib

/-!
# AC-32 · Global critical polytropic Bondi Mach branch (part of AC-16)

For a polytropic exponent γ strictly between 1 and 5/3, the critical
Bernoulli relation separates in x = r/r_s and the positive Mach number
m. Both separated functions are weighted sums of a positive and a
negative real power with a strict minimum at one. Every level above
the minimum has two roots. Select the supersonic root inside the sonic
radius and the subsonic root outside. The result concerns the reduced
Bernoulli relation and does not assert differentiability through x = 1.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Set Filter
open scoped Topology

noncomputable def bondiTwoPowers (a b x : ℝ) : ℝ :=
  b / (a + b) * x ^ a + a / (a + b) * x ^ (-b)

private theorem bondi_two_powers_derivative (a b x : ℝ) (hx : 0 < x) :
    HasDerivAt (bondiTwoPowers a b)
      (a * b / (a + b) * x ^ (-b - 1) * (x ^ (a + b) - 1)) x := by
  have ha := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).const_mul (b / (a + b))
  have hb := (Real.hasDerivAt_rpow_const (p := -b) (Or.inl hx.ne')).const_mul (a / (a + b))
  apply (ha.add hb).congr_deriv
  rw [mul_sub, mul_one, mul_assoc _ _ (x ^ (a + b)), ← Real.rpow_add hx,
    show -b - 1 + (a + b) = a - 1 by ring]
  ring

private theorem bondi_two_powers_shape (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (bondiTwoPowers a b) (Ioi 0) ∧
      StrictAntiOn (bondiTwoPowers a b) (Ioc 0 1) ∧
      StrictMonoOn (bondiTwoPowers a b) (Ici 1) ∧ bondiTwoPowers a b 1 = 1 := by
  have hc (x : ℝ) (hx : 0 < x) := (bondi_two_powers_derivative a b x hx).continuousAt
  have hp (x : ℝ) (hx : 0 < x) : 0 < a * b / (a + b) * x ^ (-b - 1) :=
    mul_pos (div_pos (mul_pos ha hb) (add_pos ha hb)) (Real.rpow_pos_of_pos hx _)
  refine ⟨fun x hx => (hc x hx).continuousWithinAt, ?_, ?_, ?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
      (fun x hx => (hc x hx.1).continuousWithinAt)
    intro x hx
    rw [interior_Ioc] at hx
    rw [(bondi_two_powers_derivative a b x hx.1).deriv]
    exact mul_neg_of_pos_of_neg (hp x hx.1)
      (sub_neg.mpr (Real.rpow_lt_one hx.1.le hx.2 (add_pos ha hb)))
  · apply strictMonoOn_of_deriv_pos (convex_Ici 1)
      (fun x hx => (hc x (one_pos.trans_le hx)).continuousWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    rw [(bondi_two_powers_derivative a b x (one_pos.trans hx)).deriv]
    exact mul_pos (hp x (one_pos.trans hx)) (sub_pos.mpr (Real.one_lt_rpow hx (add_pos ha hb)))
  · unfold bondiTwoPowers
    rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one, ← add_div]
    rw [add_comm b a, div_self (add_pos ha hb).ne']

private theorem bondi_two_powers_upper_point (a b H : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ x : ℝ, 1 ≤ x ∧ H ≤ bondiTwoPowers a b x := by
  let c := b / (a + b)
  have hc : 0 < c := div_pos hb (add_pos ha hb)
  have ht : Tendsto (fun x : ℝ => x ^ a) atTop atTop := tendsto_rpow_atTop ha
  obtain ⟨x, hx, hlarge⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (ht.eventually (eventually_ge_atTop (H / c)))).exists
  refine ⟨x, hx, ?_⟩
  have h := (div_le_iff₀ hc).mp hlarge
  unfold bondiTwoPowers
  have hp : 0 ≤ a / (a + b) * x ^ (-b) :=
    mul_nonneg (div_nonneg ha.le (add_pos ha hb).le) (Real.rpow_nonneg (one_pos.trans_le hx).le _)
  change H ≤ c * x ^ a + _
  linarith

private theorem bondi_two_powers_lower_point (a b H : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ x ∈ Ioo (0 : ℝ) 1, H ≤ bondiTwoPowers a b x := by
  let c := a / (a + b)
  have hc : 0 < c := div_pos ha (add_pos ha hb)
  have ht : Tendsto (fun x : ℝ => x ^ (-b)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hb)
  have hNear : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨x, hx, hlarge⟩ := (hNear.and
    (ht.eventually (eventually_ge_atTop (H / c)))).exists
  refine ⟨x, hx, ?_⟩
  have h := (div_le_iff₀ hc).mp hlarge
  unfold bondiTwoPowers
  have hp : 0 ≤ b / (a + b) * x ^ a :=
    mul_nonneg (div_nonneg hb.le (add_pos ha hb).le) (Real.rpow_nonneg hx.1.le _)
  change H ≤ _ + c * x ^ (-b)
  linarith

/-- Exponent in the separated critical Bernoulli relation. -/
noncomputable def bondiPolytropicExponent (γ : ℝ) : ℝ := 2 * (γ - 1) / (γ + 1)

/-- The normalized polytropic critical Bernoulli relation, selecting the
supersonic interior and subsonic exterior branches. -/
def IsBondiPolytropicMach (γ x m : ℝ) : Prop :=
  let b := bondiPolytropicExponent γ
  0 < m ∧ bondiTwoPowers (2 - b) b m = bondiTwoPowers (2 * b) (1 - 2 * b) x ∧
    (x < 1 → 1 < m) ∧ (1 < x → m < 1) ∧ (x = 1 → m = 1)

/-- The critical polytropic relation has a unique physical Mach root
at every positive radius for 1 < γ < 5/3. -/
theorem bondi_polytropic_mach_unique (γ x : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (hx : 0 < x) : ∃! m, IsBondiPolytropicMach γ x m := by
  let b := bondiPolytropicExponent γ
  let H := bondiTwoPowers (2 * b) (1 - 2 * b)
  let F := bondiTwoPowers (2 - b) b
  have hγp : 0 < γ + 1 := by linarith
  have hb : 0 < b := div_pos (by linarith) hγp
  have hb' : b < 1 / 2 := (div_lt_iff₀ hγp).mpr (by linarith)
  have ha : 0 < 2 - b := by linarith
  obtain ⟨hFcont, hFanti, hFmono, hFone⟩ := bondi_two_powers_shape (2 - b) b ha hb
  obtain ⟨_, hHanti, hHmono, hHone⟩ :=
    bondi_two_powers_shape (2 * b) (1 - 2 * b) (by linarith) (by linarith)
  change F 1 = 1 at hFone
  change H 1 = 1 at hHone
  change ∃! m, 0 < m ∧ F m = H x ∧
    (x < 1 → 1 < m) ∧ (1 < x → m < 1) ∧ (x = 1 → m = 1)
  rcases lt_trichotomy x 1 with hsmall | rfl | hlarge
  · have hH : 1 < H x := by
      rw [← hHone]
      exact hHanti ⟨hx, hsmall.le⟩ ⟨one_pos, le_rfl⟩ hsmall
    obtain ⟨B, hB, hbound⟩ := bondi_two_powers_upper_point (2 - b) b (H x) ha hb
    obtain ⟨m, hm, heq⟩ := intermediate_value_Icc (f := F) hB
      (hFcont.mono fun y hy => one_pos.trans_le hy.1)
      (show H x ∈ Icc (F 1) (F B) by rw [hFone]; exact ⟨hH.le, hbound⟩)
    have hm' : 1 < m := hm.1.lt_of_ne (by
      intro h
      rw [← h, hFone] at heq
      exact hH.ne heq)
    refine ⟨m, ⟨one_pos.trans hm', heq, fun _ => hm', fun h => (lt_asymm hsmall h).elim,
      fun h => (hsmall.ne h).elim⟩, ?_⟩
    intro u hu
    exact hFmono.injOn (hu.2.2.1 hsmall).le hm'.le (hu.2.1.trans heq.symm)
  · refine ⟨1, ⟨one_pos, hFone.trans hHone.symm, fun h => (lt_irrefl 1 h).elim,
      fun h => (lt_irrefl 1 h).elim, fun _ => rfl⟩, fun u hu => hu.2.2.2.2 rfl⟩
  · have hH : 1 < H x := by
      rw [← hHone]
      exact hHmono (show (1 : ℝ) ∈ Ici 1 by simp) hlarge.le hlarge
    obtain ⟨A, hA, hbound⟩ := bondi_two_powers_lower_point (2 - b) b (H x) ha hb
    obtain ⟨m, hm, heq⟩ := intermediate_value_Icc' (f := F) hA.2.le
      (hFcont.mono fun y hy => hA.1.trans_le hy.1)
      (show H x ∈ Icc (F 1) (F A) by rw [hFone]; exact ⟨hH.le, hbound⟩)
    have hm' : m < 1 := hm.2.lt_of_ne (by
      intro h
      rw [h, hFone] at heq
      exact hH.ne heq)
    have hm0 := hA.1.trans_le hm.1
    refine ⟨m, ⟨hm0, heq, fun h => (lt_asymm hlarge h).elim, fun _ => hm',
      fun h => (hlarge.ne' h).elim⟩, ?_⟩
    intro u hu
    exact hFanti.injOn ⟨hu.1, (hu.2.2.2.1 hlarge).le⟩ ⟨hm0, hm'.le⟩ (hu.2.1.trans heq.symm)

/-- The selected Mach root satisfies the dimensionless critical Bernoulli
equation with the sound-speed ratio obtained from the critical mass flux. -/
theorem bondi_polytropic_mach_bernoulli (γ x m : ℝ)
    (hγ : 1 < γ) (hx : 0 < x) (hm : IsBondiPolytropicMach γ x m) :
    (m * x ^ 2) ^ (-bondiPolytropicExponent γ) * (m ^ 2 / 2 + 1 / (γ - 1)) =
      1 / (γ - 1) - 3 / 2 + 2 / x := by
  let b := bondiPolytropicExponent γ
  change (m * x ^ 2) ^ (-b) * (m ^ 2 / 2 + 1 / (γ - 1)) =
    1 / (γ - 1) - 3 / 2 + 2 / x
  change 0 < m ∧ bondiTwoPowers (2 - b) b m = bondiTwoPowers (2 * b) (1 - 2 * b) x ∧
    (x < 1 → 1 < m) ∧ (1 < x → m < 1) ∧ (x = 1 → m = 1) at hm
  have hδ : 0 < γ - 1 := sub_pos.mpr hγ
  have hγ' : 0 < γ + 1 := by linarith
  have hb : 0 < b := div_pos (by linarith) hγ'
  have hcoeff : b / (γ - 1) = 1 - b / 2 := by
    unfold b bondiPolytropicExponent
    field_simp [hδ.ne', hγ'.ne']
    ring
  have hpowM : m ^ (2 - b) = m ^ (2 : ℕ) * m ^ (-b) := by
    rw [show 2 - b = 2 + (-b) by ring, Real.rpow_add hm.1]
    norm_num
  have hpowX : x ^ (2 * b - 1) = x ^ (2 * b) / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  have hSound : x ^ (2 * b) * (m * x ^ 2) ^ (-b) = m ^ (-b) := by
    have hInner : (x ^ (2 : ℕ)) ^ (-b) = x ^ (-(2 * b)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      congr 1
      push_cast
      ring
    rw [Real.mul_rpow hm.1.le (sq_nonneg x), hInner, mul_comm (m ^ (-b)), ← mul_assoc,
      ← Real.rpow_add hx,
      show 2 * b + -(2 * b) = 0 by ring, Real.rpow_zero, one_mul]
  have hLeft :
      (b * x ^ (2 * b)) * ((m * x ^ 2) ^ (-b) * (m ^ 2 / 2 + 1 / (γ - 1))) =
        bondiTwoPowers (2 - b) b m := by
    rw [mul_assoc, ← mul_assoc (x ^ (2 * b)), hSound, bondiTwoPowers, hpowM,
      show 2 - b + b = 2 by ring]
    have he : b * (1 / (γ - 1)) = 1 - b / 2 := by simpa [div_eq_mul_inv] using hcoeff
    linear_combination m ^ (-b) * he
  have hRight :
      (b * x ^ (2 * b)) * (1 / (γ - 1) - 3 / 2 + 2 / x) =
        bondiTwoPowers (2 * b) (1 - 2 * b) x := by
    rw [bondiTwoPowers, show -(1 - 2 * b) = 2 * b - 1 by ring, hpowX,
      show 2 * b + (1 - 2 * b) = 1 by ring, div_one, div_one]
    have he : b * (1 / (γ - 1)) = 1 - b / 2 := by simpa [div_eq_mul_inv] using hcoeff
    linear_combination x ^ (2 * b) * he
  apply mul_left_cancel₀ (mul_pos hb (Real.rpow_pos_of_pos hx _)).ne'
  exact hLeft.trans (hm.2.1.trans hRight.symm)

end Coelestis.Astrophysics
