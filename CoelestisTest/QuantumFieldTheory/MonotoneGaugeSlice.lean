import Coelestis.QuantumFieldTheory.MonotoneGaugeSlice

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example : ∃! t : ℝ, t ∈ Set.Icc (-1) 1 ∧ t = 0 := by
  simpa using monotone_gauge_slice_unique id (-1) 1 (by norm_num)
    continuous_id.continuousOn (strictMono_id.strictMonoOn (Set.Icc (-1 : ℝ) 1)) (by norm_num) (by norm_num)

/-- Nonlinear gauge `F t = t³ - 8` on `[0, 3]`: the slice is crossed exactly once,
and uniqueness pins the crossing to the known root `t = 2`. -/
example : ∀ t : ℝ, t ∈ Set.Icc 0 3 ∧ t ^ 3 - 8 = 0 → t = 2 := by
  have hmono : StrictMonoOn (fun t : ℝ => t ^ 3 - 8) (Set.Icc 0 3) := by
    intro a ha b _ hab
    have hq : 0 < a ^ 2 + a * b + b ^ 2 := by nlinarith [ha.1]
    show a ^ 3 - 8 < b ^ 3 - 8
    nlinarith [mul_pos (sub_pos.2 hab) hq]
  have hu := monotone_gauge_slice_unique (fun t : ℝ => t ^ 3 - 8) 0 3 (by norm_num)
    (by fun_prop) hmono (by norm_num) (by norm_num)
  intro t ht
  exact hu.unique ht ⟨by norm_num, by norm_num⟩

/-- Jacobian identity with the nonlinear gauge `F t = t²` and weight `w y = y`:
`∫₀² 2t · t² dt = ∫₀⁴ y dy = 8`. -/
example : (∫ t in (0 : ℝ)..2, (2 * t) * (t ^ 2)) = 8 := by
  show (∫ t in (0 : ℝ)..2, (2 * t) * id (t ^ 2)) = 8
  rw [monotone_gauge_slice_jacobian (fun t => t ^ 2) (fun t => 2 * t) id 0 2
    (fun t _ => by simpa using hasDerivAt_pow 2 t) (by fun_prop) continuous_id]
  norm_num [integral_id]

end Coelestis.QuantumFieldTheory
