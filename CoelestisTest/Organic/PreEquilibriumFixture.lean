import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A shared two-conformer pre-equilibrium trajectory for the kinetic regression tests. -/

namespace CoelestisTest.Organic.PreEquilibriumFixture

open Real

/-- Conformer `A` along the pre-equilibrium trajectory. -/
noncomputable def A₀ (t : ℝ) : ℝ := exp (-(7 / 3) * t)
/-- Conformer `B = 2 A`. -/
noncomputable def B₀ (t : ℝ) : ℝ := 2 * exp (-(7 / 3) * t)
theorem hasDerivAt_decay (x : ℝ) :
    HasDerivAt (fun s => exp (-(7 / 3) * s)) (exp (-(7 / 3) * x) * (-(7 / 3))) x := by
  simpa using ((hasDerivAt_id x).const_mul (-(7 / 3) : ℝ)).exp

theorem pre : ∀ t, B₀ t = 2 * A₀ t := fun _ => rfl

theorem mass : ∀ t, HasDerivAt (fun s => A₀ s + B₀ s) (-(1 * A₀ t + 3 * B₀ t)) t := by
  intro t
  have h : HasDerivAt (fun s => A₀ s + B₀ s) _ t :=
    (hasDerivAt_decay t).add ((hasDerivAt_decay t).const_mul 2)
  convert h using 1
  simp only [A₀, B₀]; ring

end CoelestisTest.Organic.PreEquilibriumFixture
