import Coelestis.AMOPhysics.FanoChannelElimination

/-!
# AM-28 · Optical resolvent matrix element in a finite Friedrichs model

A transition excites both the discrete level and the diagonal channels.
Eliminating the channels with this source yields a direct response plus
a product of two dressed transition vertices over the common resonance
denominator. The source and observed transition can be different, and
each can address the channels with arbitrary complex weights. A
continuum boundary limit and identification with the measured Fano
intensity require additional hypotheses.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.AMOPhysics

/-- The source corrected by excitation through the diagonal channels. -/
noncomputable def fanoDrivenVertex {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (g src : ι → ℂ) (z d : ℂ) : ℂ :=
  d + ∑ j, (starRingEnd ℂ (g j)) * src j / (z - E j)

private theorem fano_channel_nonzero_above (e : ℝ) (z : ℂ) (hz : 0 < z.im) :
    z - (e : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  linarith

/-- The inhomogeneous channel equations uniquely determine all amplitudes
for positive imaginary spectral parameter. -/
theorem fano_driven_channel_solution {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (g src : ι → ℂ) (E₀ : ℝ) (z d a : ℂ) (b : ι → ℂ)
    (hz : 0 < z.im) :
    ((z - E₀) * a - ∑ j, (starRingEnd ℂ (g j)) * b j = d ∧
      ∀ j, (z - E j) * b j = g j * a + src j) ↔
    (a = fanoDrivenVertex E g src z d / (z - E₀ - fanoChannelShift E g z) ∧
      ∀ j, b j = (g j * a + src j) / (z - E j)) := by
  let D := z - E₀ - fanoChannelShift E g z
  have hD : D ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    have hIm := fano_channel_shift_im E g z hz.le
    simp [D] at him
    linarith
  have hb (j : ι) :
      (z - E j) * b j = g j * a + src j ↔ b j = (g j * a + src j) / (z - E j) := by
    rw [eq_div_iff (fano_channel_nonzero_above (E j) z hz), mul_comm (b j)]
  have hsum (h : ∀ j, b j = (g j * a + src j) / (z - E j)) :
      (∑ j, (starRingEnd ℂ (g j)) * b j) =
        fanoChannelShift E g z * a + ∑ j, (starRingEnd ℂ (g j)) * src j / (z - E j) := by
    rw [fanoChannelShift, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hnorm : (starRingEnd ℂ (g j)) * g j = (Complex.normSq (g j) : ℂ) :=
      (mul_comm _ _).trans (Complex.mul_conj (g j))
    rw [h j, ← hnorm]
    ring
  constructor
  · rintro ⟨hd, hc⟩
    have h := fun j => (hb j).mp (hc j)
    refine ⟨(eq_div_iff hD).mpr ?_, h⟩
    rw [hsum h] at hd
    unfold fanoDrivenVertex
    dsimp only [D]
    linear_combination hd
  · rintro ⟨ha, h⟩
    refine ⟨?_, fun j => (hb j).mpr (h j)⟩
    rw [hsum h]
    have hp := (eq_div_iff hD).mp ha
    dsimp only [D, fanoDrivenVertex] at hp
    linear_combination hp

/-- The observed transition separates into a direct channel sum and a
resonant correction with independently dressed input and output vertices. -/
theorem fano_driven_optical_response {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (g src obs : ι → ℂ) (E₀ : ℝ) (z d o a : ℂ) (b : ι → ℂ)
    (hz : 0 < z.im)
    (hd : (z - E₀) * a - ∑ j, (starRingEnd ℂ (g j)) * b j = d)
    (hc : ∀ j, (z - E j) * b j = g j * a + src j) :
    (starRingEnd ℂ o) * a + ∑ j, (starRingEnd ℂ (obs j)) * b j =
      (∑ j, (starRingEnd ℂ (obs j)) * src j / (z - E j)) +
        ((starRingEnd ℂ o) + ∑ j, (starRingEnd ℂ (obs j)) * g j / (z - E j)) *
          (fanoDrivenVertex E g src z d / (z - E₀ - fanoChannelShift E g z)) := by
  obtain ⟨ha, hb⟩ := (fano_driven_channel_solution E g src E₀ z d a b hz).mp ⟨hd, hc⟩
  have hs : (∑ j, (starRingEnd ℂ (obs j)) * b j) =
      (∑ j, (starRingEnd ℂ (obs j)) * src j / (z - E j)) +
        (∑ j, (starRingEnd ℂ (obs j)) * g j / (z - E j)) * a := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hb j]
    ring
  rw [hs, ← ha]
  ring

end Coelestis.AMOPhysics
