import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Symmetric cold two-stream instability (PL-21)

Two equal-density cold electron beams with velocities ±v and an immobile neutralizing
ion background. The longitudinal electrostatic Fourier equations, with a nonzero
electric field normalized to one, give two density responses and the Poisson closure.
Off the Doppler poles, eliminating the amplitudes gives the dispersion polynomial.
Its roots in ω² are real, and the lower root is negative exactly in the unstable band.
Here p is the squared plasma frequency of **one** beam and a = k v. No kinetic or
unequal-density model is asserted.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

/-- The normalized cold-beam response and the Poisson closure reduce to one quartic. -/
theorem coldTwoStream_dispersion (ω a p : ℂ) (hminus : ω - a ≠ 0) (hplus : ω + a ≠ 0) :
    (∃ u v : ℂ, (ω - a)^2 * u = p ∧ (ω + a)^2 * v = p ∧ u + v = 1) ↔
      (ω^2 - a^2)^2 = 2 * p * (ω^2 + a^2) := by
  have hminus_sq : (ω - a)^2 ≠ 0 := pow_ne_zero 2 hminus
  have hplus_sq : (ω + a)^2 ≠ 0 := pow_ne_zero 2 hplus
  constructor
  · rintro ⟨u, v, hu, hv, hsum⟩
    calc
      (ω^2 - a^2)^2 = (ω - a)^2 * (ω + a)^2 * (u + v) := by rw [hsum]; ring
      _ = (ω + a)^2 * ((ω - a)^2 * u) + (ω - a)^2 * ((ω + a)^2 * v) := by ring
      _ = 2 * p * (ω^2 + a^2) := by rw [hu, hv]; ring
  · intro h
    refine ⟨p / (ω - a)^2, p / (ω + a)^2, ?_, ?_, ?_⟩
    · rw [mul_comm, div_mul_cancel₀ _ hminus_sq]
    · rw [mul_comm, div_mul_cancel₀ _ hplus_sq]
    · field_simp
      linear_combination -h

/-- A growing Fourier mode exists precisely when 0 < |k v|² < 2p. -/
theorem coldTwoStream_growing_iff (a p : ℝ) (hp : 0 < p) :
    (∃ ω : ℂ, 0 < ω.im ∧ ω - (a : ℂ) ≠ 0 ∧ ω + (a : ℂ) ≠ 0 ∧
      (ω^2 - (a : ℂ)^2)^2 = 2 * (p : ℂ) * (ω^2 + (a : ℂ)^2)) ↔
      0 < a^2 ∧ a^2 < 2 * p := by
  let s := Real.sqrt (p^2 + 4 * p * a^2)
  have hprod : 0 ≤ p * a^2 := mul_nonneg hp.le (sq_nonneg a)
  have hs : s^2 = p^2 + 4 * p * a^2 := Real.sq_sqrt (by nlinarith [hprod])
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hbase : 0 < a^2 + p := by linarith [sq_nonneg a]
  have hfactor : (∃ ω : ℂ, 0 < ω.im ∧ ω - (a : ℂ) ≠ 0 ∧ ω + (a : ℂ) ≠ 0 ∧
      (ω^2 - (a : ℂ)^2)^2 = 2 * (p : ℂ) * (ω^2 + (a : ℂ)^2)) ↔
      a^2 + p - s < 0 := by
    have hsc : (s : ℂ)^2 = (p : ℂ)^2 + 4 * (p : ℂ) * (a : ℂ)^2 := by exact_mod_cast hs
    have hpoly (ω : ℂ) :
        ((ω^2 - (a : ℂ)^2)^2 = 2 * (p : ℂ) * (ω^2 + (a : ℂ)^2)) ↔
        ω^2 = ((a^2 + p - s : ℝ) : ℂ) ∨ ω^2 = ((a^2 + p + s : ℝ) : ℂ) := by
      have hf :
          (ω^2 - ((a^2 + p - s : ℝ) : ℂ)) *
            (ω^2 - ((a^2 + p + s : ℝ) : ℂ)) =
          (ω^2 - (a : ℂ)^2)^2 - 2 * (p : ℂ) * (ω^2 + (a : ℂ)^2) := by
        push_cast
        linear_combination -hsc
      rw [← sub_eq_zero, ← hf, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    constructor
    · rintro ⟨ω, hω, _, _, hdisp⟩
      have hn (r : ℝ) (he : ω^2 = (r : ℂ)) : r < 0 := by
        have hi := congrArg Complex.im he
        have hr := congrArg Complex.re he
        simp [pow_two, Complex.mul_im] at hi
        simp [pow_two, Complex.mul_re] at hr
        have hre : ω.re = 0 := by
          nlinarith [mul_pos (show 0 < (2 : ℝ) by norm_num) hω,
            (mul_eq_zero.mp (show ω.re * ω.im = 0 by linarith)).resolve_right hω.ne']
        rw [hre] at hr
        nlinarith [sq_pos_of_pos hω]
      rcases (hpoly ω).mp hdisp with h | h
      · exact hn _ h
      · linarith [hn _ h]
    · intro h
      let g := Real.sqrt (-(a^2 + p - s))
      have hg : 0 < g := Real.sqrt_pos.2 (by linarith)
      have hgs : g^2 = -(a^2 + p - s) := Real.sq_sqrt (by linarith)
      let ω := (g : ℂ) * Complex.I
      have hi : ω.im = g := by simp [ω, Complex.mul_im]
      refine ⟨ω, hi ▸ hg, ?_, ?_, (hpoly ω).mpr (Or.inl ?_)⟩
      · intro hz
        have : ω = (a : ℂ) := sub_eq_zero.mp hz
        have := congrArg Complex.im this
        simp [hi] at this
        exact hg.ne' this
      · intro hz
        have : ω = -(a : ℂ) := eq_neg_of_add_eq_zero_left hz
        have := congrArg Complex.im this
        simp [hi] at this
        exact hg.ne' this
      · have hgc : (g : ℂ)^2 = -(((a^2 + p - s : ℝ) : ℂ)) := by exact_mod_cast hgs
        change ((g : ℂ) * Complex.I)^2 = _
        rw [mul_pow, Complex.I_sq, hgc, neg_mul_neg, mul_one]
  rw [hfactor]
  have hsign : a^2 + p - s < 0 ↔ 0 < a^2 * (2 * p - a^2) := by
    have hid : s^2 - (a^2 + p)^2 = a^2 * (2 * p - a^2) := by linear_combination hs
    constructor
    · intro h
      have hh : 0 < (s - (a^2 + p)) * (s + (a^2 + p)) := mul_pos (by linarith) (by linarith)
      nlinarith
    · intro h
      by_contra! hno
      have hh : 0 ≤ ((a^2 + p) - s) * ((a^2 + p) + s) :=
        mul_nonneg hno (by linarith)
      nlinarith
  rw [hsign, mul_pos_iff]
  constructor
  · rintro (⟨ha, hb⟩ | ⟨ha, _⟩)
    · exact ⟨ha, by linarith⟩
    · exact False.elim ((not_lt_of_ge (sq_nonneg a)) ha)
  · rintro ⟨ha, hb⟩
    exact Or.inl ⟨ha, by linarith⟩

end Coelestis.Plasma
