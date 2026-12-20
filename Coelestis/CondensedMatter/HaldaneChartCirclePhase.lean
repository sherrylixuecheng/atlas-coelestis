import Coelestis.CondensedMatter.HaldaneChartTransitionNorm

/-!
# CD-14 · Explicit transition phase on the equatorial circle

On the equator of the Pauli sphere the north-to-south chart transition is the
unit complex phase `cos θ - i sin θ`.  This is the elementary circle carrying
the chart winding used by the valley-flux argument.  The statements here keep
the phase explicit rather than assuming a winding number.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

noncomputable def haldaneEquatorTransitionPhase (θ : ℝ) : ℂ :=
  (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I

theorem haldane_equator_transition_phase_nonzero (θ : ℝ) :
    haldaneEquatorTransitionPhase θ ≠ 0 := by
  intro h
  have hs : (Real.sin θ : ℂ) = 0 := by
    have hi := congrArg Complex.im h
    simp [haldaneEquatorTransitionPhase] at hi
    exact_mod_cast hi
  have hc : (Real.cos θ : ℂ) = 0 := by
    have hr := congrArg Complex.re h
    simp [haldaneEquatorTransitionPhase] at hr
    exact_mod_cast hr
  have hs' : Real.sin θ = 0 := by exact_mod_cast hs
  have hc' : Real.cos θ = 0 := by exact_mod_cast hc
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem haldane_equator_transition_phase_norm_sq (θ : ℝ) :
    Complex.normSq (haldaneEquatorTransitionPhase θ) = 1 := by
  rw [Complex.normSq_apply]
  simp [haldaneEquatorTransitionPhase]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem haldane_equator_transition_phase_periodic :
    haldaneEquatorTransitionPhase (2 * Real.pi) = haldaneEquatorTransitionPhase 0 := by
  simp [haldaneEquatorTransitionPhase]

theorem haldane_equator_transition_phase_at_zero :
    haldaneEquatorTransitionPhase 0 = 1 := by
  simp [haldaneEquatorTransitionPhase]

/-! A real lift of the circle phase records the chart winding without
introducing a topological degree API.  The lift decreases by one turn when
the equator is traversed once in the positive `θ` coordinate. -/

noncomputable def haldaneEquatorPhaseLift (θ : ℝ) : ℝ := -θ

theorem haldane_equator_phase_lift_increment (θ δ : ℝ) :
    haldaneEquatorPhaseLift (θ + δ) - haldaneEquatorPhaseLift θ = -δ := by
  simp [haldaneEquatorPhaseLift]

theorem haldane_equator_phase_lift_one_turn :
    (haldaneEquatorPhaseLift (2 * Real.pi) -
      haldaneEquatorPhaseLift 0) / (2 * Real.pi) = -1 := by
  have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  simp [haldaneEquatorPhaseLift]

theorem haldane_equator_transition_phase_add (θ δ : ℝ) :
    haldaneEquatorTransitionPhase (θ + δ) =
      haldaneEquatorTransitionPhase θ * haldaneEquatorTransitionPhase δ := by
  simp [haldaneEquatorTransitionPhase, Real.cos_add, Real.sin_add]
  ring

end Coelestis.CondensedMatter
