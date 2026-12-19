import CoelestisStatements.Thermodynamics.CoolingBandwidth

/-!
# TH-23 · A work and volume constraint for finite Gibbs cooling

For a bistochastic transition of the joint system and bath, a bound W
on the energy lost by each populated input-output transition gives a
Gibbs-weight comparison separately for every excited output row.
This loss is the energy gained by an ideal work register. An absolute
work cap is sufficient, whereas a cap on supplied work alone is not
the hypothesis used here. The second bound adds local bath energy
ranges. Neither argument uses a bound on the bath Hilbert dimension.
-/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

variable {ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable def coolingJointEnergy (Δ : ℝ) (E : ι → ℝ) (x : Bool × ι) : ℝ :=
  (if x.1 then Δ else 0) + E x.2

theorem cooling_work_population (β Δ W : ℝ) (E : ι → ℝ)
    (P : Matrix (Bool × ι) (Bool × ι) ℝ) (hβ : 0 < β)
    (hP : IsCoolingTransition P)
    (hw : ∀ y x, P y x ≠ 0 → coolingJointEnergy Δ E x - coolingJointEnergy Δ E y ≤ W) :
    Real.exp (-(β*W)) * (1 / (1 + Real.exp (β*Δ))) ≤ coolingExcitedPopulation β Δ E P := by
  sorry

/-- A Gibbs target needs both enough bath energy range and enough allowed
energy exchange. Each of the N energy terms ranges over at most J. -/
theorem cooling_joint_resource_bound {N : ℕ} (β Δ W J T : ℝ)
    (e : Fin N → ι → ℝ) (lo : Fin N → ℝ) (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT : 0 < T)
    (he : ∀ j i, lo j ≤ e j i ∧ e j i ≤ lo j + J)
    (hP : IsCoolingTransition P)
    (hw : ∀ y x, P y x ≠ 0 →
      coolingJointEnergy Δ (fun i => ∑ j, e j i) x -
      coolingJointEnergy Δ (fun i => ∑ j, e j i) y ≤ W)
    (hg : coolingExcitedPopulation β Δ (fun i => ∑ j, e j i) P =
      Real.exp (-Δ/T) / (1 + Real.exp (-Δ/T))) :
    Δ / T ≤ min (β * (Δ + N*J)) (β*W + Real.log (1 + Real.exp (β*Δ))) := by
  sorry

end Coelestis.Thermodynamics
