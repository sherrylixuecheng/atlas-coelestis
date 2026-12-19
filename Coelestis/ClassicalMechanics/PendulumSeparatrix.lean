import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic

/-!
# Nonlinear pendulum separatrix (CM-42)

For ω > 0, the increasing separatrix through zero in a real lift of the angle is
2 arctan(sinh(ωt)). Its derivative is 2ω/cosh(ωt); differentiating again verifies
the nonlinear equation. As time tends to either infinity, the lifted angle approaches
the two adjacent representatives of the upright equilibrium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Filter
open scoped Topology

set_option maxHeartbeats 800000 in
/-- The explicit orbit satisfies the nonlinear pendulum equation for every ω. -/
theorem pendulum_separatrix_ode (ω t : ℝ) :
    let θ := fun s : ℝ => 2 * Real.arctan (Real.sinh (ω * s))
    deriv θ t = 2 * ω / Real.cosh (ω * t) ∧
      deriv (deriv θ) t + ω ^ 2 * Real.sin (θ t) = 0 := by
  let θ := fun s : ℝ => 2 * Real.arctan (Real.sinh (ω * s))
  let v := fun s : ℝ => 2 * ω / Real.cosh (ω * s)
  have hv (s : ℝ) : HasDerivAt θ (v s) s := by
    have hω := (hasDerivAt_id' s).const_mul ω
    have hSinh := (Real.hasDerivAt_sinh (ω * s)).comp s hω
    have hAtan := (Real.hasDerivAt_arctan (Real.sinh (ω * s))).comp s hSinh
    refine (hAtan.const_mul 2).congr_deriv ?_
    dsimp [v]
    rw [add_comm 1, ← Real.cosh_sq]
    field_simp [(Real.cosh_pos _).ne']
  change deriv θ t = v t ∧ deriv (deriv θ) t + ω ^ 2 * Real.sin (θ t) = 0
  refine ⟨(hv t).deriv, ?_⟩
  rw [show deriv θ = v from funext fun s => (hv s).deriv]
  have hω := (hasDerivAt_id' t).const_mul ω
  have hCosh := (Real.hasDerivAt_cosh (ω * t)).comp t hω
  have hAcc := (hasDerivAt_const t (2 * ω)).div hCosh (Real.cosh_pos _).ne'
  rw [show deriv v t = _ from hAcc.deriv]
  dsimp [θ]
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan,
    add_comm 1, ← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos _).le]
  field_simp [(Real.cosh_pos _).ne']
  ring

/-- For positive frequency the separatrix joins the upright equilibria at −π and +π. -/
theorem pendulum_separatrix_limits {ω : ℝ} (hω : 0 < ω) :
    let θ := fun s : ℝ => 2 * Real.arctan (Real.sinh (ω * s))
    Tendsto θ atBot (𝓝 (-Real.pi)) ∧ Tendsto θ atTop (𝓝 Real.pi) := by
  have hBot : Tendsto (fun t : ℝ => ω * t) atBot atBot :=
    (tendsto_const_mul_atBot_of_pos hω).mpr tendsto_id
  have hTop : Tendsto (fun t : ℝ => ω * t) atTop atTop :=
    tendsto_id.const_mul_atTop hω
  have hb := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    (Real.sinhOrderIso.tendsto_atBot.comp hBot)).const_mul (2 : ℝ)
  have ht := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (Real.sinhOrderIso.tendsto_atTop.comp hTop)).const_mul (2 : ℝ)
  refine ⟨?_, ?_⟩
  · rw [show -Real.pi = 2 * -(Real.pi / 2) by ring]
    exact hb
  · rw [show 2 * (Real.pi / 2) = Real.pi by ring] at ht
    exact ht

end Coelestis.ClassicalMechanics
