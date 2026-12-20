import Mathlib

/-!
# QD-11 · A logarithm obstruction at the half-turn in a triangular system

In an upper-triangular two-state generator with eigenvalues iθ and −iθ,
the upper off-diagonal variation of its exponential is its coupling
times the time integral of the relative phase. At θ = π this integral
vanishes, so no triangular logarithm with these fixed diagonal values
can produce a nonzero off-diagonal entry via that variation formula.
The variation formula is expressed as an explicit scalar integral.
Linking branch selection to the full Magnus convergence theorem is separate.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

/-- Relative-phase integral arising in the off-diagonal triangular propagation. -/
noncomputable def magnusRelativePhaseIntegral (θ : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, Complex.exp ((2 * (θ : ℂ) * Complex.I) * (t : ℂ))
/-- At a nonzero integral winding the relative-phase contribution vanishes. -/
theorem magnus_phase_resonance (k : ℤ) (hk : k ≠ 0) :
    magnusRelativePhaseIntegral ((k : ℝ) * Real.pi) = 0 := by
  let c : ℂ := 2 * ((k : ℂ) * (Real.pi : ℂ)) * Complex.I
  have hc : c ≠ 0 := by
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (mul_ne_zero hk' (by exact_mod_cast Real.pi_ne_zero))) Complex.I_ne_zero
  have hPhase : Complex.exp c = 1 := by
    rw [show c = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by dsimp [c]; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have hDeriv (t : ℝ) :
      HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
        (Complex.exp (c * (t : ℂ))) t := by
    convert (((hasDerivAt_id' t).ofReal_comp.const_mul c).cexp.div_const c) using 1
    simp [hc]
  have hCont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) := by fun_prop
  unfold magnusRelativePhaseIntegral
  push_cast
  change (∫ t in (0 : ℝ)..1, Complex.exp (c * (t : ℂ))) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t)
    (hCont.intervalIntegrable _ _)]
  simp [hPhase]

/-- No finite triangular coupling yields the prescribed nonzero resonant entry. -/
theorem magnus_resonant_entry_obstruction (w : ℂ) (hw : w ≠ 0) :
    ¬ ∃ b : ℂ, b * magnusRelativePhaseIntegral Real.pi = w := by
  rintro ⟨b, hb⟩
  have hz : magnusRelativePhaseIntegral Real.pi = 0 := by
    simpa using magnus_phase_resonance 1 (by decide)
  exact hw (by simpa [hz] using hb.symm)

end Coelestis.QuantumDynamics
