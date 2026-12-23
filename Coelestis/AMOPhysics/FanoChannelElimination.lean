import Mathlib

/-!
# AM-28 · Discrete level coupled to diagonal channels

The finite Friedrichs model has one discrete level coupled to diagonal
channel energies. Solving the channel equations yields the exact projected
resolvent with a self-energy sum. For real channel energies and a strictly
positive imaginary part of the spectral parameter, this self-energy has
nonpositive imaginary part. A continuum boundary value and an optical
matrix element are needed for an actual Fano line shape.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.AMOPhysics

noncomputable def fanoChannelShift {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (g : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ j, (Complex.normSq (g j) : ℂ) / (z - E j)

theorem fano_channel_shift_im {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (g : ι → ℂ) (z : ℂ) (hz : 0 ≤ z.im) :
    (fanoChannelShift E g z).im ≤ 0 := by
  change Complex.imCLM (∑ j, (Complex.normSq (g j) : ℂ) / (z - E j)) ≤ 0
  rw [map_sum]
  apply Finset.sum_nonpos
  intro j _
  change (((Complex.normSq (g j) : ℂ) / (z - E j))).im ≤ 0
  rw [Complex.div_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, sub_zero, zero_mul,
    zero_div, zero_sub]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg
    (Complex.normSq_nonneg _) hz) (Complex.normSq_nonneg _))

theorem fano_channel_elimination {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (g : ι → ℂ) (z : ℂ) (E₀ : ℝ)
    (a : ℂ) (b : ι → ℂ) (hz : 0 < z.im)
    (hDiscrete : (z - E₀) * a - ∑ j, (starRingEnd ℂ (g j)) * b j = 1)
    (hChannel : ∀ j, (z - E j) * b j = g j * a) :
    a = 1 / (z - E₀ - fanoChannelShift E g z) := by
  have hDen (j : ι) : z - (E j : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hb (j : ι) : b j = g j * a / (z - E j) :=
    (eq_div_iff (hDen j)).2 (by rw [mul_comm, hChannel])
  have hshift : (∑ j, (starRingEnd ℂ (g j)) * b j) = fanoChannelShift E g z * a := by
    rw [fanoChannelShift, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have hnorm : (starRingEnd ℂ (g j)) * g j = (Complex.normSq (g j) : ℂ) :=
      (mul_comm _ _).trans (Complex.mul_conj (g j))
    calc
      (starRingEnd ℂ (g j)) * b j = ((starRingEnd ℂ (g j)) * g j / (z - E j)) * a := by
        rw [hb j]
        ring
      _ = _ := by rw [hnorm]
  have hproduct : (z - E₀ - fanoChannelShift E g z) * a = 1 := by
    rwa [hshift, ← sub_mul] at hDiscrete
  have hnonzero : z - E₀ - fanoChannelShift E g z ≠ 0 := by
    intro h
    rw [h, zero_mul] at hproduct
    exact zero_ne_one hproduct
  exact (eq_div_iff hnonzero).2 (by rw [mul_comm, hproduct])

theorem fano_channel_shift_zero_coupling {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (z : ℂ) :
    fanoChannelShift E (fun _ => 0) z = 0 := by
  simp [fanoChannelShift]

end Coelestis.AMOPhysics
