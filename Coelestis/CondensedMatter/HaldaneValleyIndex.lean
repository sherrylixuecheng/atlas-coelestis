import Coelestis.CondensedMatter.HaldaneGapClosing

/-!
# CD-14 · Valley index of the Haldane Bloch Hamiltonian

The two zeros of the planar Bloch coefficients have opposite orientation.
At a gapped parameter point their masses give a north-pole preimage count,
equal to the sign of the oriented hopping when the masses have opposite
sign and zero when they have equal sign. The identification of this count
with the occupied-band Berry-curvature integral requires a separate degree
theorem and a choice of band and orientation conventions.
-/

namespace Coelestis.CondensedMatter
set_option autoImplicit false

/-- Determinant of the derivative of `(1 + Re u + Re v, Im u + Im v)`
with respect to the positively oriented phase angles of `u, v`. -/
def haldanePlanarJacobian (x₁ y₁ x₂ y₂ : ℝ) : ℝ :=
  (-y₁) * x₂ - (-y₂) * x₁

/-- Evaluate the orientation and mass at every zero of the planar coefficients. -/
theorem haldane_valley_mass_orientation (m c x₁ y₁ x₂ y₂ : ℝ)
    (hu : x₁ ^ 2 + y₁ ^ 2 = 1) (hv : x₂ ^ 2 + y₂ ^ 2 = 1)
    (hre : 1 + x₁ + x₂ = 0) (him : y₁ + y₂ = 0) :
    x₁ = -(1 / 2 : ℝ) ∧ x₂ = -(1 / 2 : ℝ) ∧
      y₂ = -y₁ ∧ y₁ ^ 2 = 3 / 4 ∧
      haldanePlanarJacobian x₁ y₁ x₂ y₂ = y₁ ∧
      haldaneMass m c x₁ y₁ x₂ y₂ = m + 6 * c * y₁ := by
  have hx₂ : x₂ = -1 - x₁ := by linarith
  have hy₂ : y₂ = -y₁ := by linarith
  rw [hx₂, hy₂] at hv
  have hx₁ : x₁ = -(1 / 2 : ℝ) := by nlinarith
  have hx₂' : x₂ = -(1 / 2 : ℝ) := by linarith
  refine ⟨hx₁, hx₂', hy₂, ?_, ?_, ?_⟩
  · rw [hx₁] at hu
    nlinarith
  · rw [hx₁, hx₂', hy₂]
    unfold haldanePlanarJacobian
    ring
  · rw [hx₁, hx₂', hy₂]
    unfold haldaneMass
    ring

/-- Signed count of positive-mass valleys, using the phase-angle orientation. -/
noncomputable def haldaneNorthValleyIndex (m c : ℝ) : ℤ :=
  (if 0 < m + 3 * Real.sqrt 3 * c then 1 else 0) -
    (if 0 < m - 3 * Real.sqrt 3 * c then 1 else 0)

/-- In the gapped regime the count is nonzero exactly inside the
opposite-mass region, where its sign is the sign of `c`. -/
theorem haldane_north_valley_index (m c : ℝ) (hgap : m ^ 2 ≠ 27 * c ^ 2) :
    haldaneNorthValleyIndex m c =
      if m ^ 2 < 27 * c ^ 2 then (if 0 < c then 1 else -1) else 0 := by
  have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let a := 3 * Real.sqrt 3 * c
  have ha : a ^ 2 = 27 * c ^ 2 := by
    dsimp [a]
    linear_combination 9 * c ^ 2 * hs2
  have hprod : (m + a) * (m - a) = m ^ 2 - 27 * c ^ 2 := by
    linear_combination -ha
  change (if 0 < m + a then (1 : ℤ) else 0) -
      (if 0 < m - a then 1 else 0) = _
  by_cases hplus : 0 < m + a
  · by_cases hminus : 0 < m - a
    · have hp := mul_pos hplus hminus
      rw [hprod] at hp
      have hout : ¬m ^ 2 < 27 * c ^ 2 := by linarith
      simp [hplus, hminus, hout]
    · have hneg : m - a < 0 := by
        apply lt_of_le_of_ne (le_of_not_gt hminus)
        intro hz
        rw [hz, mul_zero] at hprod
        exact hgap (by linarith)
      have hp := mul_neg_of_pos_of_neg hplus hneg
      rw [hprod] at hp
      have hin : m ^ 2 < 27 * c ^ 2 := by linarith
      have hpa : 0 < a := by linarith
      have hc : 0 < c := pos_of_mul_pos_right hpa (by positivity : 0 ≤ 3 * Real.sqrt 3)
      simp [hplus, hminus, hin, hc]
  · have hneg : m + a < 0 := by
      apply lt_of_le_of_ne (le_of_not_gt hplus)
      intro hz
      rw [hz, zero_mul] at hprod
      exact hgap (by linarith)
    by_cases hminus : 0 < m - a
    · have hp := mul_neg_of_neg_of_pos hneg hminus
      rw [hprod] at hp
      have hin : m ^ 2 < 27 * c ^ 2 := by linarith
      have hna : a < 0 := by linarith
      have hc : ¬0 < c := fun hc => (not_lt_of_gt hna) (mul_pos (by positivity) hc)
      simp [hplus, hminus, hin, hc]
    · have hn : m - a < 0 := by
        apply lt_of_le_of_ne (le_of_not_gt hminus)
        intro hz
        rw [hz, mul_zero] at hprod
        exact hgap (by linarith)
      have hp := mul_pos_of_neg_of_neg hneg hn
      rw [hprod] at hp
      have hout : ¬m ^ 2 < 27 * c ^ 2 := by linarith
      simp [hplus, hminus, hout]

end Coelestis.CondensedMatter
