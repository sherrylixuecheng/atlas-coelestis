import Coelestis.Nuclear.LiquidDropMassPairing
import Mathlib.Tactic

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

Catalogue id: NR-04. Proof by GPT-6.2 Sol medium.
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
  have h₂ : 0 < 2 * q := by positivity
  have hRewrite : 1 / 2 + s / (2 * q) = (q + s) / (2 * q) := by
    field_simp [hq.ne'] <;> ring
  rw [hRewrite, abs_le, ← neg_div, div_le_iff₀ h₂, le_div_iff₀ h₂]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- One beta step flips the pairing sign (zero stays zero). -/
theorem pairing_of_neighbours (Z N : ℕ) :
    liquidDropMassPairing (Z + 2) N = -liquidDropMassPairing (Z + 1) (N + 1) ∧
      liquidDropMassPairing Z (N + 2) = -liquidDropMassPairing (Z + 1) (N + 1) := by
  have parity (n : ℕ) : (Even (n + 2) ↔ Even n) ∧ (Even (n + 1) ↔ ¬ Even n) := by
    simp only [Nat.even_iff]
    omega
  simp only [liquidDropMassPairing, (parity Z).1, (parity N).1, (parity Z).2, (parity N).2]
  by_cases hZ : Even Z <;> by_cases hN : Even N <;> norm_num [hZ, hN]

/-- **Single beta stability window.** -/
theorem isobar_beta_stable_iff (aV aS aC aA aP mH mn : ℝ) (hC : 0 < aC) (ha : 0 < aA) (Z N : ℕ) :
    let A := ((Z + 1 + (N + 1) : ℕ) : ℝ)
    IsobarBetaStable aV aS aC aA aP mH mn Z N ↔
      |((Z + 1 : ℕ) : ℝ) - betaStableZ A aC aA mH mn| ≤
        1 / 2 - liquidDropMassPairing (Z + 1) (N + 1) * (aP / Real.sqrt A) /
          isobarCurvature A aC aA := by
  intro A
  let q := isobarCurvature A aC aA
  let center := betaStableZ A aC aA mH mn
  let σ := liquidDropMassPairing (Z + 1) (N + 1)
  let δ := aP / Real.sqrt A
  let x := ((Z + 1 : ℕ) : ℝ) - center
  have hA : 0 < A := by dsimp [A]; positivity
  have hq : 0 < q := by dsimp [q, isobarCurvature]; positivity
  have hPair := pairing_of_neighbours Z N
  have hSquare (z : ℝ) :
      bwMass A aC aA mH mn z - bwMass A aC aA mH mn center = q * (z - center) ^ 2 :=
    bwMass_sub_betaStableZ hA hC ha z
  have hR := liquid_drop_isobar_mass_difference aV aS aC aA aP mH mn (Z + 2) N
    (Z + 1) (N + 1) (by omega)
  have hL := liquid_drop_isobar_mass_difference aV aS aC aA aP mH mn Z (N + 2)
    (Z + 1) (N + 1) (by omega)
  dsimp only at hR hL
  rw [show Z + 2 + N = Z + 1 + (N + 1) by omega, hPair.1] at hR
  rw [show Z + (N + 2) = Z + 1 + (N + 1) by omega, hPair.2] at hL
  have hCastA : ((Z + 1 + (N + 1) : ℕ) : ℝ) = A := rfl
  rw [hCastA] at hR hL
  push_cast at hR hL
  have hRight : pairedLiquidDropMass aV aS aC aA aP mH mn (Z + 2) N -
      pairedLiquidDropMass aV aS aC aA aP mH mn (Z + 1) (N + 1) = q * (1 + 2 * x) - 2 * σ * δ := by
    rw [hR]
    dsimp [x, σ, δ]
    push_cast
    have h₁ := hSquare ((Z : ℝ) + 2)
    have h₂ := hSquare ((Z : ℝ) + 1)
    linear_combination h₁ - h₂
  have hLeft : pairedLiquidDropMass aV aS aC aA aP mH mn Z (N + 2) -
      pairedLiquidDropMass aV aS aC aA aP mH mn (Z + 1) (N + 1) = q * (1 - 2 * x) - 2 * σ * δ := by
    rw [hL]
    dsimp [x, σ, δ]
    push_cast
    have h₁ := hSquare (Z : ℝ)
    have h₂ := hSquare ((Z : ℝ) + 1)
    linear_combination h₁ - h₂
  let core := pairedLiquidDropMass aV aS aC aA aP mH mn (Z + 1) (N + 1)
  let right := pairedLiquidDropMass aV aS aC aA aP mH mn (Z + 2) N
  let left := pairedLiquidDropMass aV aS aC aA aP mH mn Z (N + 2)
  have hRightLe : core ≤ right ↔ 0 ≤ q * (1 + 2 * x) + -(2 * σ * δ) := by
    change right - core = _ at hRight
    rw [← sub_eq_add_neg, ← hRight]
    exact sub_nonneg.symm
  have hLeftLe : core ≤ left ↔ 0 ≤ q * (1 - 2 * x) + -(2 * σ * δ) := by
    change left - core = _ at hLeft
    rw [← sub_eq_add_neg, ← hLeft]
    exact sub_nonneg.symm
  change core ≤ right ∧ core ≤ left ↔ _
  rw [hRightLe, hLeftLe, neighbour_inequalities_iff hq]
  change |x| ≤ 1 / 2 + -(2 * σ * δ) / (2 * q) ↔ |x| ≤ 1 / 2 - σ * δ / q
  have hShift : -(2 * σ * δ) / (2 * q) = -(σ * δ / q) := by
    field_simp [hq.ne'] <;> ring
  rw [hShift, sub_eq_add_neg]

/-- When pairing exceeds half the curvature, no odd-odd nuclide is stable against single beta
decay, whatever the charge. -/
theorem no_beta_stable_odd_odd (aV aS aC aA aP mH mn : ℝ) (hC : 0 < aC) (ha : 0 < aA) (Z N : ℕ)
    (hZ : Odd (Z + 1)) (hN : Odd (N + 1))
    (hPair : isobarCurvature ((Z + 1 + (N + 1) : ℕ) : ℝ) aC aA <
      2 * (aP / Real.sqrt ((Z + 1 + (N + 1) : ℕ) : ℝ))) :
    ¬ IsobarBetaStable aV aS aC aA aP mH mn Z N := by
  intro h
  let A := ((Z + 1 + (N + 1) : ℕ) : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hq : 0 < isobarCurvature A aC aA := by unfold isobarCurvature; positivity
  have hBound := (isobar_beta_stable_iff aV aS aC aA aP mH mn hC ha Z N).mp h
  have hSign : liquidDropMassPairing (Z + 1) (N + 1) = 1 := by
    have hnZ : ¬ Even (Z + 1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at hZ; omega
    have hnN : ¬ Even (N + 1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at hN; omega
    simp [liquidDropMassPairing, hnZ, hnN]
  rw [hSign, one_mul] at hBound
  have hDiv : (aP / Real.sqrt A) / isobarCurvature A aC aA ≤ 1 / 2 := by
    linarith [abs_nonneg (((Z + 1 : ℕ) : ℝ) - betaStableZ A aC aA mH mn)]
  have hLe := (div_le_iff₀ hq).mp hDiv
  change isobarCurvature A aC aA < 2 * (aP / Real.sqrt A) at hPair
  linarith

/-- On one isobar a change of the volume coefficient is absorbed by the surface coefficient, so
the two are not identifiable from isobaric data. -/
theorem volume_surface_not_identifiable (aV aS aC aA aP mH mn c : ℝ) (Z N : ℕ)
    (hA : 0 < Z + N) :
    pairedLiquidDropMass (aV + c) (aS + c * ((Z + N : ℕ) : ℝ) ^ (1 / 3 : ℝ)) aC aA aP mH mn Z N =
      pairedLiquidDropMass aV aS aC aA aP mH mn Z N := by
  let A : ℝ := (Z + N : ℕ)
  have hPos : 0 < A := by
    dsimp only [A]
    exact_mod_cast hA
  have hPower : A ^ (1 / 3 : ℝ) * A ^ (2 / 3 : ℝ) = A := by
    rw [← Real.rpow_add hPos, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num,
      Real.rpow_one]
  unfold pairedLiquidDropMass
  change _ - (aV + c) * A + (aS + c * A ^ (1 / 3 : ℝ)) * A ^ (2 / 3 : ℝ) + _ =
    _ - aV * A + aS * A ^ (2 / 3 : ℝ) + _
  linear_combination c * hPower

end Coelestis.Nuclear
