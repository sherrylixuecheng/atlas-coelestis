import CoelestisStatements.ParticlePhysics.GoldbergerTreiman

import Mathlib.Tactic

/-!
# PP-18 · Goldberger–Treiman relation at finite pion mass

The chiral relation `m_N g_A(0) = f_π g_πNN` assumes a massless pole and a regular remainder.
* `goldberger_treiman_requires_regular`: without continuity of the remainder the conclusion fails.
* `goldberger_treiman_pcac_zero`: the finite-mass reduced Ward identity
  `2 m_N g_A(t) + t g_P(t) = 2 M² f_π G(t)/(M² − t)` gives exactly `m_N g_A(0) = f_π G(0)`.
* `goldberger_treiman_discrepancy`: the discrepancy defined with the on-shell coupling `G(M²)` is
  `1 − G(0)/G(M²)`.

Assumptions: the reduced identity and the smooth pion–nucleon form factor `G` are inputs.
Proof sketch: evaluate the identity at zero transfer, where the pseudoscalar term drops out.

Catalogue id: PP-18. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.ParticlePhysics

/-- Counterexample to the chiral relation when the remainder may be singular at zero. -/
theorem goldberger_treiman_requires_regular :
    ∃ (mN fPi gPiNN : ℝ) (gA gP regular : ℝ → ℝ),
      ContinuousWithinAt gA (Set.Iio 0) 0 ∧
      (∀ᶠ t in 𝓝[<] (0 : ℝ), 2 * mN * gA t + t * gP t = 0) ∧
      (∀ᶠ t in 𝓝[<] (0 : ℝ), gP t = -(2 * fPi * gPiNN) / t + regular t) ∧
      mN * gA 0 ≠ fPi * gPiNN := by
  sorry

/-- The finite-mass identity fixes the axial coupling by the form factor at zero transfer. -/
theorem goldberger_treiman_pcac_zero (mN fPi M : ℝ) (gA gP G : ℝ → ℝ) (hMass : M ≠ 0)
    (hWard : 2 * mN * gA 0 + 0 * gP 0 = 2 * M ^ 2 * fPi * G 0 / (M ^ 2 - 0)) :
    mN * gA 0 = fPi * G 0 := by
  sorry

/-- The on-shell discrepancy measures only the variation of the form factor. -/
theorem goldberger_treiman_discrepancy (mN fPi M : ℝ) (gA gP G : ℝ → ℝ) (hMass : M ≠ 0)
    (hDecay : fPi ≠ 0) (hCoupling : G (M ^ 2) ≠ 0)
    (hWard : 2 * mN * gA 0 + 0 * gP 0 = 2 * M ^ 2 * fPi * G 0 / (M ^ 2 - 0)) :
    1 - mN * gA 0 / (fPi * G (M ^ 2)) = 1 - G 0 / G (M ^ 2) := by
  sorry

end Coelestis.ParticlePhysics
