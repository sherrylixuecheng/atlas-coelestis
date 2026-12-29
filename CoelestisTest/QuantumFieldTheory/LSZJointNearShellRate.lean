import CoelestisStatements.QuantumFieldTheory.LSZJointNearShellRate

/-! QF-07 · A shell atom and a nearby off-shell atom give a nonzero
punctured-shell contribution and a quantitative width bound. -/

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

private def shell : Unit → ℝ := fun _ => 0
private noncomputable def nearby : Unit → ℝ := fun _ => 1 / 2
private noncomputable def toyMeasure : Measure (Unit → ℝ) := Measure.dirac shell + Measure.dirac nearby

private theorem shell_excluded (δ : ℝ) : shell ∉ lszPuncturedShell shell δ := by
  simp [lszPuncturedShell]

private theorem nearby_in_shell_iff (δ : ℝ) :
    nearby ∈ lszPuncturedShell shell δ ↔ 1 / 2 < δ := by
  have hNe : nearby ≠ shell := by
    intro h
    have hAt := congrFun h ()
    norm_num [nearby, shell] at hAt
  constructor
  · intro h
    have hAt := h.1 ()
    norm_num [nearby, shell] at hAt ⊢
    exact hAt
  · intro h
    refine ⟨fun _ => ?_, by simpa only [mem_singleton_iff] using hNe⟩
    norm_num [nearby, shell] at h ⊢
    exact h

private theorem toy_near_mass (δ : ℝ) :
    (∫ _ in lszPuncturedShell shell δ, ‖(1 : ℂ)‖ ∂toyMeasure) =
      if 1 / 2 < δ then 1 else 0 := by
  classical
  simp only [toyMeasure, Measure.restrict_add, restrict_dirac, if_neg (shell_excluded δ), zero_add]
  by_cases h : 1 / 2 < δ
  · have hMem := (nearby_in_shell_iff δ).2 h
    rw [if_pos hMem, if_pos h]
    simp [integral_const, Measure.real]
  · have hNotMem := mt (nearby_in_shell_iff δ).1 h
    rw [if_neg hNotMem, if_neg h]
    simp

private theorem toy_total_mass : (∫ _ : Unit → ℝ, ‖(1 : ℂ)‖ ∂toyMeasure) = 2 := by
  rw [toyMeasure, integral_add_measure (integrable_const _) (integrable_const _)]
  norm_num [integral_const, Measure.real]

example : (∫ _ in lszPuncturedShell shell 1, ‖(1 : ℂ)‖ ∂toyMeasure) = 1 := by
  rw [toy_near_mass]
  norm_num

example :
    ‖(∫ s : Unit → ℝ, (1 : ℂ) * ∏ i : Unit, lszShellKernel (shell i) (1 / 16) (s i)
        ∂toyMeasure) - toyMeasure.real {shell} • (1 : ℂ)‖ ≤ 1 := by
  letI : IsFiniteMeasure toyMeasure := by unfold toyMeasure; infer_instance
  have hMass (δ : ℝ) (hδ : 0 < δ) :
      (∫ _ in lszPuncturedShell shell δ, ‖(1 : ℂ)‖ ∂toyMeasure) ≤ 2 * δ := by
    rw [toy_near_mass]
    split_ifs with h <;> linarith
  have hEstimate := lsz_joint_shell_sqrt_rate toyMeasure shell (fun _ => 1 / 16) (fun _ => (1 : ℂ))
    measurable_const (integrable_const _) (C := 2) (εmax := 1 / 16)
    (by norm_num) (fun _ => by norm_num) (fun _ => le_rfl) hMass
  have hRoot : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  rw [toy_total_mass, hRoot] at hEstimate
  norm_num at hEstimate ⊢
  exact hEstimate

end Coelestis.QuantumFieldTheory
