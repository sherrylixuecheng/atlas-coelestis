import Mathlib

/-!
# QF-32 · Positive-energy two-particle cut in the center-of-mass frame

Select positive energies on both propagator shells. The on-shell equations
fix the two energies and the radial momentum squared. Such shells exist
exactly at and above the mass-sum threshold for strictly positive masses
and positive external energy. The radial derivative gives the cut
Jacobian away from threshold. Interpretation as a loop discontinuity
requires the separate contour and distributional arguments.
-/

set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

/-- Two positive-energy shells with opposite spatial momenta of length `k`. -/
def cutkoskyTwoBodyShell (m₁ m₂ E k e₁ e₂ : ℝ) : Prop :=
  0 ≤ k ∧ 0 < e₁ ∧ 0 < e₂ ∧ e₁ + e₂ = E ∧
    e₁ ^ 2 = k ^ 2 + m₁ ^ 2 ∧ e₂ ^ 2 = k ^ 2 + m₂ ^ 2

/-- The simultaneous physical shells give the radial Källén factor. -/
theorem cutkosky_two_body_kallen (m₁ m₂ E k e₁ e₂ : ℝ)
    (h : cutkoskyTwoBodyShell m₁ m₂ E k e₁ e₂) :
    2 * E * e₁ = E ^ 2 + m₁ ^ 2 - m₂ ^ 2 ∧
    2 * E * e₂ = E ^ 2 + m₂ ^ 2 - m₁ ^ 2 ∧
    4 * E ^ 2 * k ^ 2 =
      (E ^ 2 - (m₁ + m₂) ^ 2) * (E ^ 2 - (m₁ - m₂) ^ 2) := by
  obtain ⟨_, _, _, hE, h₁, h₂⟩ := h
  have he₁ : 2 * E * e₁ = E ^ 2 + m₁ ^ 2 - m₂ ^ 2 := by
    rw [← hE]
    linear_combination h₁ - h₂
  have he₂ : 2 * E * e₂ = E ^ 2 + m₂ ^ 2 - m₁ ^ 2 := by
    rw [← hE]
    linear_combination h₂ - h₁
  refine ⟨he₁, he₂, ?_⟩
  linear_combination -4 * E ^ 2 * h₁ +
    (2 * E * e₁ + (E ^ 2 + m₁ ^ 2 - m₂ ^ 2)) * he₁

/-- Positive-energy selection excludes the pseudothreshold branch. -/
theorem cutkosky_two_body_threshold (m₁ m₂ E : ℝ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (∃ k e₁ e₂ : ℝ, cutkoskyTwoBodyShell m₁ m₂ E k e₁ e₂) ↔ m₁ + m₂ ≤ E := by
  constructor
  · rintro ⟨k, e₁, e₂, _, he₁, he₂, hE, h₁, h₂⟩
    have hle₁ : m₁ ≤ e₁ := by
      by_contra! hh
      have hs := pow_lt_pow_left₀ hh he₁.le (by decide : 2 ≠ 0)
      linarith [sq_nonneg k]
    have hle₂ : m₂ ≤ e₂ := by
      by_contra! hh
      have hs := pow_lt_pow_left₀ hh he₂.le (by decide : 2 ≠ 0)
      linarith [sq_nonneg k]
    linarith
  · intro hE
    have hE₀ : 0 < E := by linarith
    let e₁ := (E ^ 2 + m₁ ^ 2 - m₂ ^ 2) / (2 * E)
    let e₂ := (E ^ 2 + m₂ ^ 2 - m₁ ^ 2) / (2 * E)
    have he₁ : 2 * E * e₁ = E ^ 2 + m₁ ^ 2 - m₂ ^ 2 := by
      dsimp [e₁]
      field_simp [hE₀.ne']
    have he₂ : 2 * E * e₂ = E ^ 2 + m₂ ^ 2 - m₁ ^ 2 := by
      dsimp [e₂]
      field_simp [hE₀.ne']
    have h₁ : m₁ ≤ e₁ := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * E)).2
      nlinarith [mul_nonneg (show 0 ≤ E - m₁ - m₂ by linarith)
        (show 0 ≤ E - m₁ + m₂ by linarith)]
    have h₂ : m₂ ≤ e₂ := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * E)).2
      nlinarith [mul_nonneg (show 0 ≤ E - m₂ - m₁ by linarith)
        (show 0 ≤ E - m₂ + m₁ by linarith)]
    have hsum : e₁ + e₂ = E := by
      apply mul_left_cancel₀ (show 2 * E ≠ 0 by positivity)
      linear_combination he₁ + he₂
    have hs : 0 ≤ e₁ ^ 2 - m₁ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h₁) (show 0 ≤ e₁ + m₁ by linarith)]
    let k := Real.sqrt (e₁ ^ 2 - m₁ ^ 2)
    have hk : k ^ 2 = e₁ ^ 2 - m₁ ^ 2 := Real.sq_sqrt hs
    refine ⟨k, e₁, e₂, Real.sqrt_nonneg _, hm₁.trans_le h₁, hm₂.trans_le h₂, hsum,
      by linarith, ?_⟩
    have hdiff : e₁ ^ 2 - e₂ ^ 2 = m₁ ^ 2 - m₂ ^ 2 := by
      rw [← hsum] at he₁
      linear_combination he₁
    linarith

/-- Radial derivative of the energy-sum constraint off threshold. -/
theorem cutkosky_two_body_radial_derivative (m₁ m₂ E k e₁ e₂ : ℝ)
    (h : cutkoskyTwoBodyShell m₁ m₂ E k e₁ e₂) :
    HasDerivAt (fun r : ℝ => Real.sqrt (r ^ 2 + m₁ ^ 2) +
      Real.sqrt (r ^ 2 + m₂ ^ 2) - E) (k * E / (e₁ * e₂)) k := by
  obtain ⟨_, he₁, he₂, hE, h₁, h₂⟩ := h
  have hsq₁ : Real.sqrt (k ^ 2 + m₁ ^ 2) = e₁ := by
    rw [← h₁, Real.sqrt_sq he₁.le]
  have hsq₂ : Real.sqrt (k ^ 2 + m₂ ^ 2) = e₂ := by
    rw [← h₂, Real.sqrt_sq he₂.le]
  have hpoly (m : ℝ) : HasDerivAt (fun r : ℝ => r ^ 2 + m ^ 2) (2 * k) k := by
    simpa [add_comm, mul_comm] using ((hasDerivAt_id' k).fun_pow 2).add_const (m ^ 2)
  have hd₁ := (hpoly m₁).sqrt (show k ^ 2 + m₁ ^ 2 ≠ 0 by rw [← h₁]; positivity)
  have hd₂ := (hpoly m₂).sqrt (show k ^ 2 + m₂ ^ 2 ≠ 0 by rw [← h₂]; positivity)
  rw [hsq₁] at hd₁
  rw [hsq₂] at hd₂
  convert (hd₁.add hd₂).sub_const E using 1
  rw [← hE]
  field_simp [he₁.ne', he₂.ne']
  <;> ring

end Coelestis.QuantumFieldTheory
