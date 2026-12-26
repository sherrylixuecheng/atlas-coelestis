import Coelestis.Nuclear.LiquidDropMassPairing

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
  obtain ⟨t, rfl⟩ : ∃ t, s = q * (2 * t) := ⟨s / (2 * q), by field_simp⟩
  have hQuot : q * (2 * t) / (2 * q) = t := by field_simp
  have hPlus : q * (1 + 2 * x) + q * (2 * t) = q * (1 + 2 * x + 2 * t) := by ring
  have hMinus : q * (1 - 2 * x) + q * (2 * t) = q * (1 - 2 * x + 2 * t) := by ring
  rw [hQuot, hPlus, hMinus, mul_nonneg_iff_of_pos_left hq, mul_nonneg_iff_of_pos_left hq, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- One beta step flips the pairing sign (zero stays zero). -/
theorem pairing_of_neighbours (Z N : ℕ) :
    liquidDropMassPairing (Z + 2) N = -liquidDropMassPairing (Z + 1) (N + 1) ∧
      liquidDropMassPairing Z (N + 2) = -liquidDropMassPairing (Z + 1) (N + 1) := by
  by_cases hZ : Even Z <;> by_cases hN : Even N <;>
    simp [liquidDropMassPairing, Nat.even_add, hZ, hN]

/-- **Single beta stability window.** -/
theorem isobar_beta_stable_iff (aV aS aC aA aP mH mn : ℝ) (hC : 0 < aC) (ha : 0 < aA) (Z N : ℕ) :
    let A := ((Z + 1 + (N + 1) : ℕ) : ℝ)
    IsobarBetaStable aV aS aC aA aP mH mn Z N ↔
      |((Z + 1 : ℕ) : ℝ) - betaStableZ A aC aA mH mn| ≤
        1 / 2 - liquidDropMassPairing (Z + 1) (N + 1) * (aP / Real.sqrt A) /
          isobarCurvature A aC aA := by
  intro A
  have hA : 0 < A := by
    change (0 : ℝ) < ((Z + 1 + (N + 1) : ℕ) : ℝ)
    exact Nat.cast_pos.mpr (by omega)
  have hq : 0 < isobarCurvature A aC aA := by
    unfold isobarCurvature
    exact add_pos (div_pos (mul_pos (by norm_num) ha) hA) (mul_pos hC (Real.rpow_pos_of_pos hA _))
  have hUp := liquid_drop_isobar_mass_difference aV aS aC aA aP mH mn (Z + 1) (N + 1) (Z + 2) N
    (by omega)
  have hDown := liquid_drop_isobar_mass_difference aV aS aC aA aP mH mn (Z + 1) (N + 1) Z (N + 2)
    (by omega)
  dsimp only at hUp hDown
  change _ = bwMass A aC aA mH mn _ - bwMass A aC aA mH mn _ + _ * (aP / Real.sqrt A) at hUp
  change _ = bwMass A aC aA mH mn _ - bwMass A aC aA mH mn _ + _ * (aP / Real.sqrt A) at hDown
  rw [(pairing_of_neighbours Z N).1] at hUp
  rw [(pairing_of_neighbours Z N).2] at hDown
  have h0 := bwMass_sub_betaStableZ (mH := mH) (mn := mn) hA hC ha ((Z + 1 : ℕ) : ℝ)
  have h1 := bwMass_sub_betaStableZ (mH := mH) (mn := mn) hA hC ha ((Z + 2 : ℕ) : ℝ)
  have h2 := bwMass_sub_betaStableZ (mH := mH) (mn := mn) hA hC ha ((Z : ℕ) : ℝ)
  have hc1 : ((Z + 2 : ℕ) : ℝ) = ((Z + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hc2 : ((Z : ℕ) : ℝ) = ((Z + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
  rw [hc1] at h1 hUp
  rw [hc2] at h2 hDown
  change _ = isobarCurvature A aC aA * _ at h0
  change _ = isobarCurvature A aC aA * _ at h1
  change _ = isobarCurvature A aC aA * _ at h2
  set q := isobarCurvature A aC aA
  set σ := liquidDropMassPairing (Z + 1) (N + 1)
  set δ := aP / Real.sqrt A
  set W := betaStableZ A aC aA mH mn
  set z := ((Z + 1 : ℕ) : ℝ)
  have hWindow := neighbour_inequalities_iff (q := q) (x := z - W) (s := -(2 * (σ * δ))) hq
  have hBound : 1 / 2 + -(2 * (σ * δ)) / (2 * q) = 1 / 2 - σ * δ / q := by
    ring
  rw [hBound] at hWindow
  rw [← hWindow]
  unfold IsobarBetaStable
  constructor
  · rintro ⟨hs1, hs2⟩
    constructor <;> nlinarith
  · rintro ⟨hs1, hs2⟩
    constructor <;> nlinarith

/-- When pairing exceeds half the curvature, no odd-odd nuclide is stable against single beta
decay, whatever the charge. -/
theorem no_beta_stable_odd_odd (aV aS aC aA aP mH mn : ℝ) (hC : 0 < aC) (ha : 0 < aA) (Z N : ℕ)
    (hZ : Odd (Z + 1)) (hN : Odd (N + 1))
    (hPair : isobarCurvature ((Z + 1 + (N + 1) : ℕ) : ℝ) aC aA <
      2 * (aP / Real.sqrt ((Z + 1 + (N + 1) : ℕ) : ℝ))) :
    ¬ IsobarBetaStable aV aS aC aA aP mH mn Z N := by
  intro hStable
  have hBound := (isobar_beta_stable_iff aV aS aC aA aP mH mn hC ha Z N).mp hStable
  have hσ : liquidDropMassPairing (Z + 1) (N + 1) = 1 := by
    simp only [liquidDropMassPairing, Nat.not_even_iff_odd.mpr hZ, Nat.not_even_iff_odd.mpr hN,
      if_false]
  have hA : (0 : ℝ) < ((Z + 1 + (N + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 0 < isobarCurvature ((Z + 1 + (N + 1) : ℕ) : ℝ) aC aA := by
    unfold isobarCurvature
    exact add_pos (div_pos (mul_pos (by norm_num) ha) hA) (mul_pos hC (Real.rpow_pos_of_pos hA _))
  rw [hσ, one_mul] at hBound
  have hBig : 1 / 2 < aP / Real.sqrt ((Z + 1 + (N + 1) : ℕ) : ℝ) /
      isobarCurvature ((Z + 1 + (N + 1) : ℕ) : ℝ) aC aA := by
    rw [lt_div_iff₀ hq]
    linarith
  have hNonneg := (abs_nonneg _).trans hBound
  linarith

/-- On one isobar a change of the volume coefficient is absorbed by the surface coefficient, so
the two are not identifiable from isobaric data. -/
theorem volume_surface_not_identifiable (aV aS aC aA aP mH mn c : ℝ) (Z N : ℕ)
    (hA : 0 < Z + N) :
    pairedLiquidDropMass (aV + c) (aS + c * ((Z + N : ℕ) : ℝ) ^ (1 / 3 : ℝ)) aC aA aP mH mn Z N =
      pairedLiquidDropMass aV aS aC aA aP mH mn Z N := by
  have hApos : (0 : ℝ) < ((Z + N : ℕ) : ℝ) := Nat.cast_pos.mpr hA
  have hPow : ((Z + N : ℕ) : ℝ) ^ (1 / 3 : ℝ) * ((Z + N : ℕ) : ℝ) ^ (2 / 3 : ℝ) =
      ((Z + N : ℕ) : ℝ) := by
    rw [← Real.rpow_add hApos]
    norm_num
  dsimp only [pairedLiquidDropMass]
  linear_combination c * hPow

end Coelestis.Nuclear
