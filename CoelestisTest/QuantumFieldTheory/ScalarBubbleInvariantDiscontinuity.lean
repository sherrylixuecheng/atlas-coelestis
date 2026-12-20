import Coelestis.QuantumFieldTheory.ScalarBubbleInvariantDiscontinuity

set_option autoImplicit false
open Complex Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

#check scalar_bubble_cut_phase_space_positive
#check scalar_bubble_cut_limit_coefficient_ne_zero
#check scalar_bubble_external_cut_nontrivial
#check scalar_bubble_unequal_mass_threshold_assembly
#check scalar_bubble_unequal_mass_above_threshold_nonzero
#check scalar_bubble_equal_mass_unequal_route_agreement
#check scalar_bubble_unequal_mass_disc_eq_cut_density

example :
    Tendsto (fun n => scalarBubbleAnalytic 1 ⟨5, scalarBubbleRegulator n⟩ -
      scalarBubbleAnalytic 1 ⟨5, -scalarBubbleRegulator n⟩)
      atTop (𝓝 (((2 * Real.pi * Real.sqrt (1 - 4 * (1 : ℝ) ^ 2 / 5) : ℝ) : ℂ) * I)) :=
  scalar_bubble_external_invariant_cut 1 5 (by norm_num) (by norm_num) scalarBubbleRegulator
    (fun _ => by unfold scalarBubbleRegulator; positivity) tendsto_one_div_add_atTop_nhds_zero_nat

#check scalar_bubble_unequal_mass_cut_nontrivial

#check scalar_bubble_unequal_mass_cut_density_positive

#check scalar_bubble_unequal_mass_disc_im_negative

#check scalar_bubble_unequal_mass_disc_re_zero

#check scalar_bubble_unequal_mass_disc_pure_negative_imaginary

#check scalar_bubble_unequal_mass_cut_physical_signature

example :
    Tendsto (unequalBubbleJump 1 2 10) (𝓝[>] 0)
      (𝓝 (-(4 : ℂ) * I * (unequalCutDensity 1 2 (Real.sqrt 10) : ℂ))) ∧
      (unequalBubbleDiscLimit 1 2 10).re = 0 ∧
      (unequalBubbleDiscLimit 1 2 10).im < 0 ∧
      unequalBubbleDiscLimit 1 2 10 ≠ 0 := by
  exact scalar_bubble_unequal_mass_cut_physical_signature 1 2 10
    (by norm_num) (by norm_num) (by norm_num)

example :
    Tendsto (unequalBubbleJump 1 2 9) (𝓝[>] 0) (𝓝 0) ∧
      unequalBubbleDiscLimit 1 2 9 = 0 := by
  exact scalar_bubble_unequal_mass_cut_vanishes_at_or_below_threshold 1 2 9
    (by norm_num) (by norm_num) (by norm_num)

end Coelestis.QuantumFieldTheory
