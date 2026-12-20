import Coelestis.Thermodynamics.CoolingJointResources
namespace Coelestis.Thermodynamics
set_option autoImplicit false
variable {ι : Type*} [Fintype ι] [Nonempty ι]
/-- The joint cooling resource bound implies each individual resource bound. -/
theorem cooling_joint_resource_bound_left {N : ℕ} (β Δ W J T : ℝ)
    (e : Fin N → ι → ℝ) (lo : Fin N → ℝ) (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT : 0 < T)
    (he : ∀ j i, lo j ≤ e j i ∧ e j i ≤ lo j + J)
    (hP : IsCoolingTransition P)
    (hw : ∀ y x, P y x ≠ 0 → coolingJointEnergy Δ (fun i => ∑ j, e j i) x - coolingJointEnergy Δ (fun i => ∑ j, e j i) y ≤ W)
    (hg : coolingExcitedPopulation β Δ (fun i => ∑ j, e j i) P = Real.exp (-Δ/T) / (1 + Real.exp (-Δ/T))) :
    Δ / T ≤ β * (Δ + N * J) := by
  exact (le_of_lt_or_eq (cooling_joint_resource_bound β Δ W J T e lo P hβ hΔ hT he hP hw hg)).trans
    (min_le_left _ _)
end Coelestis.Thermodynamics
