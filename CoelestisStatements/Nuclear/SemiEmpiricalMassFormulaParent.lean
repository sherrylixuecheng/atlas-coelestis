import CoelestisStatements.Nuclear.LiquidDropMassPairing

/-!
# Five-term semi-empirical atomic mass and its paired isobars (NR-04)

Use the atomic mass in energy units, approximating the constituent masses by atomic hydrogen
and neutron masses. The model uses the `Z^2 A^(-1/3)` Coulomb convention and the signed
pairing contribution `σ aP / √A` to mass. Nucleon counts are natural numbers with `A = Z + N > 0`.
Positive Coulomb and asymmetry coefficients give strictly positive quadratic coefficient `q`.

Completing the square gives the absolute mass on each pairing branch, including the volume
and surface contributions. On each branch, mass ordering is exactly ordering by distance
from the smooth center. Along a single beta step the pairing sign reverses, giving a lower
and an upper bound on the offset from that center. Each bound applies only when the
corresponding daughter has nonnegative nucleon counts. Equality allows a zero energy release.

The model neglects electronic binding corrections and treats electron capture via the
neutral-atom mass comparison. Empirical coefficient fits, decay rates and other decay channels
are outside the model. Catalogue id: NR-04. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Nuclear

open ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability

/-- The absolute five-term model mass, in completed-square form on each paired isobar. -/
theorem paired_liquid_drop_mass_eq_parabola (aV aS aC aA aP mH mn : ℝ)
    (hC : 0 < aC) (hAsym : 0 < aA) (Z N : ℕ) (hCount : 0 < Z + N) :
    let A : ℝ := (Z + N : ℕ)
    let q := 4 * aA / A + aC * A ^ (-(1 / 3 : ℝ))
    let center := betaStableZ A aC aA mH mn
    pairedLiquidDropMass aV aS aC aA aP mH mn Z N =
      (aA + mn - aV) * A + aS * A ^ (2 / 3 : ℝ) - q * center ^ 2 +
        q * ((Z : ℝ) - center) ^ 2 + liquidDropMassPairing Z N * (aP / Real.sqrt A) := by
  sorry

/-- On a fixed pairing branch, lighter isobars are exactly those nearer the smooth center. -/
theorem paired_liquid_drop_same_branch_le_iff (aV aS aC aA aP mH mn : ℝ)
    (hC : 0 < aC) (hAsym : 0 < aA) (Z N Z' N' : ℕ) (hCount : 0 < Z + N)
    (hIsobar : Z + N = Z' + N') (hBranch : liquidDropMassPairing Z N = liquidDropMassPairing Z' N') :
    let A : ℝ := (Z + N : ℕ)
    let center := betaStableZ A aC aA mH mn
    pairedLiquidDropMass aV aS aC aA aP mH mn Z N ≤ pairedLiquidDropMass aV aS aC aA aP mH mn Z' N' ↔
      |(Z : ℝ) - center| ≤ |(Z' : ℝ) - center| := by
  sorry

/-- Single-beta stability against all feasible adjacent isobars, including at `Z = 0` or `N = 0`. -/
theorem paired_liquid_drop_beta_stability_iff (aV aS aC aA aP mH mn : ℝ)
    (hC : 0 < aC) (hAsym : 0 < aA) (Z N : ℕ) (hCount : 0 < Z + N) :
    let A : ℝ := (Z + N : ℕ)
    let q := 4 * aA / A + aC * A ^ (-(1 / 3 : ℝ))
    let x := (Z : ℝ) - betaStableZ A aC aA mH mn
    let shift := liquidDropMassPairing Z N * (aP / Real.sqrt A) / q
    ((0 < N → pairedLiquidDropMass aV aS aC aA aP mH mn Z N ≤
      pairedLiquidDropMass aV aS aC aA aP mH mn (Z + 1) (N - 1)) ∧
      (0 < Z → pairedLiquidDropMass aV aS aC aA aP mH mn Z N ≤
      pairedLiquidDropMass aV aS aC aA aP mH mn (Z - 1) (N + 1))) ↔
      ((0 < N → -(1 / 2) + shift ≤ x) ∧ (0 < Z → x ≤ 1 / 2 - shift)) := by
  sorry

end Coelestis.Nuclear
