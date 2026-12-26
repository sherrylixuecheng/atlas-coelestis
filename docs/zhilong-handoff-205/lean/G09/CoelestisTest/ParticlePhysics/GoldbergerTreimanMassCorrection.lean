import Coelestis.ParticlePhysics.GoldbergerTreimanMassCorrection

/-! PP-18 draft tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.ParticlePhysics.Test

-- Known answer: G(t) = 98 + 2t, M = 1 gives G(0)/G(1) = 98/100, a discrepancy of 2 percent.
example : 1 - (1 : ℝ) * 98 / (1 * (98 + 2 * 1 ^ 2)) = 1 - (98 + 2 * 0) / (98 + 2 * 1 ^ 2) :=
  goldberger_treiman_discrepancy 1 1 1 (fun _ => 98) (fun _ => 0)
    (fun t => 98 + 2 * t) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : 1 - ((98 : ℝ) + 2 * 0) / (98 + 2 * 1 ^ 2) = 1 / 50 := by norm_num

-- The counterexample produces an explicit violation.
example : ∃ (mN fPi gPiNN : ℝ) (gA : ℝ → ℝ), mN * gA 0 ≠ fPi * gPiNN := by
  obtain ⟨mN, fPi, gPiNN, gA, _, _, _, _, _, hNe⟩ := goldberger_treiman_requires_regular
  exact ⟨mN, fPi, gPiNN, gA, hNe⟩

end Coelestis.ParticlePhysics.Test
