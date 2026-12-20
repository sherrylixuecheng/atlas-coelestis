import Coelestis.GeneralRelativity.NullCutAreaAssembly

set_option autoImplicit false
open MeasureTheory Filter
namespace Coelestis.GeneralRelativity

example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (first later : X → ℝ) (new : Y → ℝ)
    (hf : Integrable first μ) (hl : Integrable later μ) (hn : Integrable new ν)
    (hOld : first ≤ᵐ[μ] later) (hNew : 0 ≤ᵐ[ν] new) :
    (∫ x, first x ∂μ) ≤ (∫ x, later x ∂μ) + (∫ y, new y ∂ν) :=
  (null_cut_restricted_area_assembly μ ν first later new hf hl hn hOld hNew).1

#check null_cut_restricted_area_strict_of_positive_new
#check null_cut_area_assembly_with_new_generators
#check null_cut_area_assembly_rigidity
#check null_cut_chart_area_parent_assembly


#check null_cut_restricted_area_strict_of_positive_old_growth

#check null_cut_restricted_area_strict_of_positive_old_or_new

#check null_cut_chart_area_strict_of_positive_new
#check null_cut_chart_area_parent_strict_of_positive_new
#check null_cut_global_area_monotone_of_clock_transport

example : (1 : ENNReal) < 2 + 1 := by
  apply null_cut_chart_area_strict_of_positive_new 1 2 1 (2 + 1)
  · rfl
  · norm_num
  · norm_num
  · norm_num

example :
    (∫ _ : Unit, (0 : ℝ) ∂(Measure.dirac ())) <
      (∫ _ : Unit, (0 : ℝ) ∂(Measure.dirac ())) +
        (∫ _ : Unit, (1 : ℝ) ∂(Measure.dirac ())) := by
  let μ : Measure Unit := Measure.dirac ()
  let ν : Measure Unit := Measure.dirac ()
  apply null_cut_restricted_area_strict_of_positive_new μ ν
    (fun _ => (0 : ℝ)) (fun _ => 0) (fun _ => 1)
    (integrable_const (0 : ℝ)) (integrable_const (0 : ℝ))
    (integrable_const (1 : ℝ))
    (by filter_upwards with x; rfl)
    (by filter_upwards with x; norm_num)
  simp

end Coelestis.GeneralRelativity
