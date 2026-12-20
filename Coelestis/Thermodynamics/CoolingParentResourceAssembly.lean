import Coelestis.Thermodynamics.CoolingResourceAssembly
import Coelestis.Thermodynamics.CoolingJointResources
import Coelestis.Thermodynamics.CoolingJointBoundCorollary
import Coelestis.Thermodynamics.CoolingWorkLadder

/-!
# TH-35 · Parent resource/time assembly

The finite-Gibbs access-time floor and the joint bath/work resource bound are
assembled as two explicit components.  Their hypotheses remain separate: the
first is a linear-access model, while the second is a bistochastic joint
transition model.  This does not claim the general quantitative third law.
Human route: Masanes--Oppenheim (2017),
https://doi.org/10.1103/PhysRevX.7.031019.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter Topology
namespace Coelestis.Thermodynamics

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]
local instance instDecidableEq : DecidableEq ι := Classical.decEq ι

theorem cooling_parent_resource_time_assembly
    {β Δ lo hi T rate t : ℝ} (E : ι → ℝ)
    (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hE : ∀ b, lo ≤ E b ∧ E b ≤ hi)
    (hP : IsCoolingTransition P) (hT : 0 < T)
    (hG : coolingExcitedPopulation β Δ E P =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T)))
    (hr : 0 < rate) (hAccess : hi - lo ≤ rate * t)
    {N : ℕ} (β₂ Δ₂ W J T₂ : ℝ)
    (e : Fin N → ι → ℝ) (lo₂ : Fin N → ℝ)
    (P₂ : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ₂ : 0 < β₂) (hΔ₂ : 0 < Δ₂) (hT₂ : 0 < T₂)
    (he₂ : ∀ j i, lo₂ j ≤ e j i ∧ e j i ≤ lo₂ j + J)
    (hP₂ : IsCoolingTransition P₂)
    (hw₂ : ∀ y x, P₂ y x ≠ 0 →
      coolingJointEnergy Δ₂ (fun i => ∑ j, e j i) x -
        coolingJointEnergy Δ₂ (fun i => ∑ j, e j i) y ≤ W)
    (hg₂ : coolingExcitedPopulation β₂ Δ₂ (fun i => ∑ j, e j i) P₂ =
      Real.exp (-Δ₂ / T₂) / (1 + Real.exp (-Δ₂ / T₂))) :
    (Δ / T - β * Δ) / (β * rate) ≤ t ∧
      Δ₂ / T₂ ≤ min (β₂ * (Δ₂ + N * J))
        (β₂ * W + Real.log (1 + Real.exp (β₂ * Δ₂))) := by
  exact ⟨cooling_resource_time_floor E P hβ hΔ hE hP hT hG hr hAccess,
    cooling_joint_resource_bound β₂ Δ₂ W J T₂ e lo₂ P₂ hβ₂ hΔ₂ hT₂ he₂ hP₂ hw₂ hg₂⟩

theorem cooling_parent_joint_left_bound {N : ℕ}
    (β Δ W J T : ℝ) (e : Fin N → ι → ℝ) (lo : Fin N → ℝ)
    (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT : 0 < T)
    (he : ∀ j i, lo j ≤ e j i ∧ e j i ≤ lo j + J)
    (hP : IsCoolingTransition P)
    (hw : ∀ y x, P y x ≠ 0 →
      coolingJointEnergy Δ (fun i => ∑ j, e j i) x -
        coolingJointEnergy Δ (fun i => ∑ j, e j i) y ≤ W)
    (hg : coolingExcitedPopulation β Δ (fun i => ∑ j, e j i) P =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T))) :
    Δ / T ≤ β * (Δ + N * J) := by
  exact cooling_joint_resource_bound_left β Δ W J T e lo P hβ hΔ hT he hP hw hg

theorem cooling_parent_joint_right_bound {N : ℕ}
    (β Δ W J T : ℝ) (e : Fin N → ι → ℝ) (lo : Fin N → ℝ)
    (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT : 0 < T)
    (he : ∀ j i, lo j ≤ e j i ∧ e j i ≤ lo j + J)
    (hP : IsCoolingTransition P)
    (hw : ∀ y x, P y x ≠ 0 →
      coolingJointEnergy Δ (fun i => ∑ j, e j i) x -
        coolingJointEnergy Δ (fun i => ∑ j, e j i) y ≤ W)
    (hg : coolingExcitedPopulation β Δ (fun i => ∑ j, e j i) P =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T))) :
    Δ / T ≤ β * W + Real.log (1 + Real.exp (β * Δ)) := by
  have hmin := cooling_joint_resource_bound β Δ W J T e lo P hβ hΔ hT he hP hw hg
  exact (le_of_lt_or_eq hmin).trans (min_le_right _ _)

theorem cooling_parent_work_lower_bound {N : ℕ}
    (β Δ W J T : ℝ) (e : Fin N → ι → ℝ) (lo : Fin N → ℝ)
    (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT : 0 < T)
    (he : ∀ j i, lo j ≤ e j i ∧ e j i ≤ lo j + J)
    (hP : IsCoolingTransition P)
    (hw : ∀ y x, P y x ≠ 0 →
      coolingJointEnergy Δ (fun i => ∑ j, e j i) x -
        coolingJointEnergy Δ (fun i => ∑ j, e j i) y ≤ W)
    (hg : coolingExcitedPopulation β Δ (fun i => ∑ j, e j i) P =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T))) :
    Δ / T - Real.log (1 + Real.exp (β * Δ)) ≤ β * W := by
  have h := cooling_parent_joint_right_bound β Δ W J T e lo P hβ hΔ hT he hP hw hg
  linarith

/-! Combined access-time and work/resource lower bounds. -/
theorem cooling_parent_explicit_work_floor {N : ℕ}
    (β Δ W J T : ℝ) (e : Fin N → ι → ℝ) (lo : Fin N → ℝ)
    (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT : 0 < T)
    (he : ∀ j i, lo j ≤ e j i ∧ e j i ≤ lo j + J)
    (hP : IsCoolingTransition P)
    (hw : ∀ y x, P y x ≠ 0 →
      coolingJointEnergy Δ (fun i => ∑ j, e j i) x -
        coolingJointEnergy Δ (fun i => ∑ j, e j i) y ≤ W)
    (hg : coolingExcitedPopulation β Δ (fun i => ∑ j, e j i) P =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T))) :
    (Δ / T - Real.log (1 + Real.exp (β * Δ))) / β ≤ W := by
  apply (div_le_iff₀ hβ).2
  simpa [mul_comm] using cooling_parent_work_lower_bound β Δ W J T e lo P hβ hΔ hT he hP hw hg

/-! Explicit bridge to the integer work-ladder realization. -/
theorem cooling_parent_ladder_time_resource_assembly
    {β Δ lo hi T rate t : ℝ} (E : ι → ℝ)
    (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hE : ∀ b, lo ≤ E b ∧ E b ≤ hi)
    (hP : IsCoolingTransition P) (hT : 0 < T)
    (hG : coolingExcitedPopulation β Δ E P =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T)))
    (hr : 0 < rate) (hAccess : hi - lo ≤ rate * t)
    {N : ℕ} (W J : ℝ) (ε : Fin N → ι → ℝ) (loε : Fin N → ℝ)
    (e : Bool × ι → ℤ) (U : Matrix (Bool × ι) (Bool × ι) ℂ) (n : ℤ)
    (hu : U ∈ Matrix.unitaryGroup (Bool × ι) ℂ)
    (he : ∀ j i, loε j ≤ ε j i ∧ ε j i ≤ loε j + J)
    (hgrid : ∀ x, (e x : ℝ) = coolingJointEnergy Δ (fun i => ∑ j, ε j i) x)
    (hw : ∀ y m x, coolingLadder e U y m x n ≠ 0 → |(m : ℝ) - n| ≤ W)
    (hg : coolingExcitedPopulation β Δ (fun i => ∑ j, ε j i)
      (Matrix.of fun y x => ∑' m : ℤ, Complex.normSq (coolingLadder e U y m x n)) =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T))) :
    (Δ / T - β * Δ) / (β * rate) ≤ t ∧
      Δ / T ≤ min (β * (Δ + N * J))
        (β * W + Real.log (1 + Real.exp (β * Δ))) := by
  classical
  exact ⟨cooling_resource_time_floor E P hβ hΔ hE hP hT hG hr hAccess,
    cooling_ladder_finite_resource_bound β Δ W J T ε loε e U n hu hβ hΔ hT he hgrid hw hg⟩

theorem cooling_parent_time_and_work_lower_bounds
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {β Δ lo hi T rate t : ℝ} (E : ι → ℝ)
    (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hE : ∀ b, lo ≤ E b ∧ E b ≤ hi)
    (hP : IsCoolingTransition P) (hT : 0 < T)
    (hG : coolingExcitedPopulation β Δ E P =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T)))
    (hr : 0 < rate) (hAccess : hi - lo ≤ rate * t)
    {N : ℕ} (β₂ Δ₂ W J T₂ : ℝ)
    (e : Fin N → ι → ℝ) (lo₂ : Fin N → ℝ)
    (P₂ : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ₂ : 0 < β₂) (hΔ₂ : 0 < Δ₂) (hT₂ : 0 < T₂)
    (he₂ : ∀ j i, lo₂ j ≤ e j i ∧ e j i ≤ lo₂ j + J)
    (hP₂ : IsCoolingTransition P₂)
    (hw₂ : ∀ y x, P₂ y x ≠ 0 →
      coolingJointEnergy Δ₂ (fun i => ∑ j, e j i) x -
        coolingJointEnergy Δ₂ (fun i => ∑ j, e j i) y ≤ W)
    (hg₂ : coolingExcitedPopulation β₂ Δ₂ (fun i => ∑ j, e j i) P₂ =
      Real.exp (-Δ₂ / T₂) / (1 + Real.exp (-Δ₂ / T₂))) :
    (Δ / T - β * Δ) / (β * rate) ≤ t ∧
      Δ₂ / T₂ - Real.log (1 + Real.exp (β₂ * Δ₂)) ≤ β₂ * W := by
  exact ⟨cooling_resource_time_floor E P hβ hΔ hE hP hT hG hr hAccess,
    cooling_parent_work_lower_bound β₂ Δ₂ W J T₂ e lo₂ P₂ hβ₂ hΔ₂ hT₂ he₂ hP₂ hw₂ hg₂⟩

/-! A direct pointwise bridge combines the two independently justified floors. -/
theorem cooling_parent_joint_time_work_lower_bound
    {β Δ rate : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (hr : 0 < rate)
    (coolingTime work : ℝ → ℝ)
    {T : ℝ}
    (hTimeFloor : (Δ / T - β * Δ) / (β * rate) ≤ coolingTime T)
    (hWorkFloor : (Δ / T - Real.log (1 + Real.exp (β * Δ))) / β ≤ work T) :
    (Δ / T - β * Δ) / (β * rate) +
        (Δ / T - Real.log (1 + Real.exp (β * Δ))) / β ≤
      coolingTime T + work T := by
  linarith

/-! The fixed-temperature floor diverges at the unattainable zero-temperature
limit. This turns the pointwise resource bound into a quantitative
third-law statement for any family of admissible cooling times.
-/
theorem cooling_parent_time_floor_diverges
    {β Δ rate : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (hr : 0 < rate) :
    Tendsto (fun T : ℝ => (Δ / T - β * Δ) / (β * rate)) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun T : ℝ => T⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero
  have hnum : Tendsto (fun T : ℝ => Δ * T⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    hinv.const_mul_atTop hΔ
  have hsub : Tendsto (fun T : ℝ => Δ * T⁻¹ - β * Δ) (𝓝[>] (0 : ℝ)) atTop := by
    convert (tendsto_atTop_add_const_left (𝓝[>] (0 : ℝ)) (-β * Δ) hnum) using 1
    ext T
    ring
  have hden : 0 < β * rate := mul_pos hβ hr
  have hdiv : Tendsto (fun T : ℝ => (Δ * T⁻¹ - β * Δ) / (β * rate))
      (𝓝[>] (0 : ℝ)) atTop := hsub.atTop_div_const hden
  simpa [div_eq_mul_inv] using hdiv

theorem cooling_parent_unattainability_of_time_floor
    {β Δ rate : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (hr : 0 < rate)
    (coolingTime : ℝ → ℝ)
    (hFloor : ∀ᶠ T in 𝓝[>] (0 : ℝ),
      (Δ / T - β * Δ) / (β * rate) ≤ coolingTime T) :
    Tendsto coolingTime (𝓝[>] (0 : ℝ)) atTop := by
  exact tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) hFloor
    (cooling_parent_time_floor_diverges hβ hΔ hr)

theorem cooling_parent_work_floor_diverges
    {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) :
    Tendsto (fun T : ℝ =>
      (Δ / T - Real.log (1 + Real.exp (β * Δ))) / β)
      (𝓝[>] (0 : ℝ)) atTop := by
  have hinv : Tendsto (fun T : ℝ => T⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero
  have hnum : Tendsto (fun T : ℝ => Δ * T⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    hinv.const_mul_atTop hΔ
  have hsub : Tendsto (fun T : ℝ =>
      Δ * T⁻¹ - Real.log (1 + Real.exp (β * Δ)))
      (𝓝[>] (0 : ℝ)) atTop := by
    convert (tendsto_atTop_add_const_left (𝓝[>] (0 : ℝ))
      (-Real.log (1 + Real.exp (β * Δ))) hnum) using 1
    ext T
    ring
  have hdiv : Tendsto (fun T : ℝ =>
      (Δ * T⁻¹ - Real.log (1 + Real.exp (β * Δ))) / β)
      (𝓝[>] (0 : ℝ)) atTop := hsub.atTop_div_const hβ
  simpa [div_eq_mul_inv] using hdiv

theorem cooling_parent_unattainability_of_work_floor
    {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ)
    (work : ℝ → ℝ)
    (hFloor : ∀ᶠ T in 𝓝[>] (0 : ℝ),
      (Δ / T - Real.log (1 + Real.exp (β * Δ))) / β ≤ work T) :
    Tendsto work (𝓝[>] (0 : ℝ)) atTop := by
  exact tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) hFloor
    (cooling_parent_work_floor_diverges hβ hΔ)

/-! If both resource floors are imposed on an admissible family, their
combined time-plus-work cost also diverges at zero temperature. -/
theorem cooling_parent_joint_time_work_unattainability
    {β Δ rate : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (hr : 0 < rate)
    (coolingTime work : ℝ → ℝ)
    (hTimeFloor : ∀ᶠ T in 𝓝[>] (0 : ℝ),
      (Δ / T - β * Δ) / (β * rate) ≤ coolingTime T)
    (hWorkFloor : ∀ᶠ T in 𝓝[>] (0 : ℝ),
      (Δ / T - Real.log (1 + Real.exp (β * Δ))) / β ≤ work T) :
    Tendsto (fun T : ℝ => coolingTime T + work T) (𝓝[>] (0 : ℝ)) atTop := by
  have hTime := cooling_parent_time_floor_diverges hβ hΔ hr
  have hWork := cooling_parent_work_floor_diverges hβ hΔ
  have hSum : Tendsto (fun T : ℝ =>
      (Δ / T - β * Δ) / (β * rate) +
        (Δ / T - Real.log (1 + Real.exp (β * Δ))) / β)
      (𝓝[>] (0 : ℝ)) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hTime.eventually (eventually_ge_atTop (b / 2)),
      hWork.eventually (eventually_ge_atTop (b / 2))] with T hT hW
    linarith
  apply tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) ?_ hSum
  filter_upwards [hTimeFloor, hWorkFloor] with T hT hW
  linarith

/-! A dynamic ladder version of the bridge.  The ladder may change with the
temperature parameter, while the two admissibility floors are still imposed
on the same family of protocols. -/
theorem cooling_parent_dynamic_ladder_time_work_unattainability
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {β Δ rate : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (hr : 0 < rate)
    (coolingTime work : ℝ → ℝ)
    (hTimeFloor : ∀ᶠ T in 𝓝[>] (0 : ℝ),
      (Δ / T - β * Δ) / (β * rate) ≤ coolingTime T)
    (hWorkFloor : ∀ᶠ T in 𝓝[>] (0 : ℝ),
      (Δ / T - Real.log (1 + Real.exp (β * Δ))) / β ≤ work T)
    (U : ℝ → Matrix (Bool × ι) (Bool × ι) ℂ)
    (e : Bool × ι → ℤ) (n : ℤ)
    (hu : ∀ T, U T ∈ Matrix.unitaryGroup (Bool × ι) ℂ) :
    Tendsto (fun T => coolingTime T + work T) (𝓝[>] (0 : ℝ)) atTop := by
  have hMarginal (T : ℝ) (y x : Bool × ι) :
      (∑' m : ℤ, Complex.normSq (coolingLadder e (U T) y m x n)) =
        Complex.normSq ((U T) y x) :=
    cooling_ladder_marginal e (U T) y x n
  exact cooling_parent_joint_time_work_unattainability hβ hΔ hr coolingTime work
    hTimeFloor hWorkFloor

end
end Coelestis.Thermodynamics
