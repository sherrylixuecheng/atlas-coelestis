import CoelestisStatements.Nuclear.LiquidDropMassPairing

/-!
# Single beta stability along an isobar of the liquid-drop mass (NR-04)

Theory. Semi-empirical mass formula with the `Z^2 A^(-1/3)` Coulomb term, the asymmetry term and
the usual pairing term. For fixed mass number the mass is a parabola in the charge, shifted up or
down by pairing.

Setting. The middle nuclide has `Z + 1` protons and `N + 1` neutrons, so that both isobaric
neighbours `(Z + 2, N)` and `(Z, N + 2)` exist. `IsobarBetaStable` says that the atomic mass of
the middle nuclide does not exceed either neighbour's: neither beta-minus decay nor electron
capture to an adjacent isobar releases energy.

Assumptions. `0 < aC`, `0 < aA`. No sign is assumed for the pairing coefficient.

Main result. With curvature `q = 4 aA / A + aC A^(-1/3)`, pairing sign `σ ∈ {-1, 0, 1}` of the
middle nuclide and `δ = aP / √A`, single beta stability is exactly
`|Z + 1 - Z*| ≤ 1/2 - σ δ / q`. Hence no odd-odd isobar is stable when `q < 2 δ`. On a single
isobar the volume and surface coefficients cannot be separated.

Proof sketch. Completing the square gives neighbour differences `q (1 ± 2 x) - 2 σ δ`. Both are
nonnegative exactly when `|x| ≤ 1/2 - σ δ / q`.

Not covered: double beta decay, alpha decay, fission, `Z = 0` or `N = 0`, the fit of the
coefficients to measured masses.

Catalogue id: NR-04. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Nuclear

open ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability

/-- Curvature of the isobaric mass parabola at mass number `A`. -/
noncomputable def isobarCurvature (A aC aA : ℝ) : ℝ :=
  4 * aA / A + aC * A ^ (-(1 / 3 : ℝ))

/-- Neither adjacent isobar of `(Z + 1, N + 1)` is lighter. -/
def IsobarBetaStable (aV aS aC aA aP mH mn : ℝ) (Z N : ℕ) : Prop :=
  pairedLiquidDropMass aV aS aC aA aP mH mn (Z + 1) (N + 1) ≤
      pairedLiquidDropMass aV aS aC aA aP mH mn (Z + 2) N ∧
    pairedLiquidDropMass aV aS aC aA aP mH mn (Z + 1) (N + 1) ≤
      pairedLiquidDropMass aV aS aC aA aP mH mn Z (N + 2)

/-- The two neighbour inequalities of a shifted parabola are one bound on the offset. -/
theorem neighbour_inequalities_iff {q x s : ℝ} (hq : 0 < q) :
    (0 ≤ q * (1 + 2 * x) + s ∧ 0 ≤ q * (1 - 2 * x) + s) ↔ |x| ≤ 1 / 2 + s / (2 * q) := by
  sorry

/-- One beta step flips the pairing sign (zero stays zero). -/
theorem pairing_of_neighbours (Z N : ℕ) :
    liquidDropMassPairing (Z + 2) N = -liquidDropMassPairing (Z + 1) (N + 1) ∧
      liquidDropMassPairing Z (N + 2) = -liquidDropMassPairing (Z + 1) (N + 1) := by
  sorry

/-- **Single beta stability window.** -/
theorem isobar_beta_stable_iff (aV aS aC aA aP mH mn : ℝ) (hC : 0 < aC) (ha : 0 < aA) (Z N : ℕ) :
    let A := ((Z + 1 + (N + 1) : ℕ) : ℝ)
    IsobarBetaStable aV aS aC aA aP mH mn Z N ↔
      |((Z + 1 : ℕ) : ℝ) - betaStableZ A aC aA mH mn| ≤
        1 / 2 - liquidDropMassPairing (Z + 1) (N + 1) * (aP / Real.sqrt A) /
          isobarCurvature A aC aA := by
  sorry

/-- When pairing exceeds half the curvature, no odd-odd nuclide is stable against single beta
decay, whatever the charge. -/
theorem no_beta_stable_odd_odd (aV aS aC aA aP mH mn : ℝ) (hC : 0 < aC) (ha : 0 < aA) (Z N : ℕ)
    (hZ : Odd (Z + 1)) (hN : Odd (N + 1))
    (hPair : isobarCurvature ((Z + 1 + (N + 1) : ℕ) : ℝ) aC aA <
      2 * (aP / Real.sqrt ((Z + 1 + (N + 1) : ℕ) : ℝ))) :
    ¬ IsobarBetaStable aV aS aC aA aP mH mn Z N := by
  sorry

/-- On one isobar a change of the volume coefficient is absorbed by the surface coefficient, so
the two are not identifiable from isobaric data. -/
theorem volume_surface_not_identifiable (aV aS aC aA aP mH mn c : ℝ) (Z N : ℕ)
    (hA : 0 < Z + N) :
    pairedLiquidDropMass (aV + c) (aS + c * ((Z + N : ℕ) : ℝ) ^ (1 / 3 : ℝ)) aC aA aP mH mn Z N =
      pairedLiquidDropMass aV aS aC aA aP mH mn Z N := by
  sorry

end Coelestis.Nuclear
