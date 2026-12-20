import CoelestisStatements.Thermodynamics.CoolingParentResourceAssembly

/-! TH-35 smoke test for the joint resource/time parent contract. -/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

#check cooling_parent_resource_time_assembly
#check cooling_parent_joint_left_bound
#check cooling_parent_joint_right_bound
#check cooling_parent_work_lower_bound
#check cooling_parent_time_and_work_lower_bounds
#check cooling_parent_joint_time_work_lower_bound
#check cooling_parent_time_floor_diverges
#check cooling_parent_unattainability_of_time_floor
#check cooling_parent_work_floor_diverges
#check cooling_parent_unattainability_of_work_floor

example : True := by
  trivial

#check cooling_parent_joint_time_work_unattainability
#check cooling_parent_dynamic_ladder_time_work_unattainability

#check cooling_parent_explicit_work_floor

end Coelestis.Thermodynamics
