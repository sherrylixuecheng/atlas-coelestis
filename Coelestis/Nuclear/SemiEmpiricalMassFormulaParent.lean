import Coelestis.Nuclear.LiquidDropMassPairing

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
  intro A q center
  have hA : 0 < A := by dsimp only [A]; exact_mod_cast hCount
  have hMass := bwMass_sub_betaStableZ (mH := mH) (mn := mn) hA hC hAsym (Z : ℝ)
  have hZero := bwMass_sub_betaStableZ (mH := mH) (mn := mn) hA hC hAsym 0
  have hAtZero : bwMass A aC aA mH mn 0 = (aA + mn) * A := by
    rw [bwMass_eq_quadratic hA]
    ring
  rw [hAtZero] at hZero
  change bwMass A aC aA mH mn Z - aV * A + aS * A ^ (2 / 3 : ℝ) +
    liquidDropMassPairing Z N * (aP / Real.sqrt A) = _
  change _ = q * ((Z : ℝ) - center) ^ 2 at hMass
  change _ = q * (0 - center) ^ 2 at hZero
  linear_combination hMass - hZero

/-- On a fixed pairing branch, lighter isobars are exactly those nearer the smooth center. -/
theorem paired_liquid_drop_same_branch_le_iff (aV aS aC aA aP mH mn : ℝ)
    (hC : 0 < aC) (hAsym : 0 < aA) (Z N Z' N' : ℕ) (hCount : 0 < Z + N)
    (hIsobar : Z + N = Z' + N') (hBranch : liquidDropMassPairing Z N = liquidDropMassPairing Z' N') :
    let A : ℝ := (Z + N : ℕ)
    let center := betaStableZ A aC aA mH mn
    pairedLiquidDropMass aV aS aC aA aP mH mn Z N ≤ pairedLiquidDropMass aV aS aC aA aP mH mn Z' N' ↔
      |(Z : ℝ) - center| ≤ |(Z' : ℝ) - center| := by
  intro A center
  have hA : 0 < A := by dsimp only [A]; exact_mod_cast hCount
  let q := 4 * aA / A + aC * A ^ (-(1 / 3 : ℝ))
  have hq : 0 < q := by dsimp only [q]; positivity
  have hDiff := liquid_drop_isobar_mass_difference aV aS aC aA aP mH mn Z N Z' N' hIsobar
  dsimp only at hDiff
  rw [hBranch, sub_self, zero_mul, add_zero] at hDiff
  change _ = bwMass A aC aA mH mn Z - bwMass A aC aA mH mn Z' at hDiff
  have hMass (z : ℝ) :
      bwMass A aC aA mH mn z - bwMass A aC aA mH mn center = q * (z - center) ^ 2 :=
    bwMass_sub_betaStableZ hA hC hAsym z
  have hSquareDiff :
      pairedLiquidDropMass aV aS aC aA aP mH mn Z N -
        pairedLiquidDropMass aV aS aC aA aP mH mn Z' N' =
        q * ((Z : ℝ) - center) ^ 2 - q * ((Z' : ℝ) - center) ^ 2 := by
    linear_combination hDiff + hMass Z - hMass Z'
  rw [← sub_nonpos, hSquareDiff, sub_nonpos, ← sq_le_sq]
  exact ⟨fun h ↦ le_of_mul_le_mul_left h hq, fun h ↦ mul_le_mul_of_nonneg_left h hq.le⟩

/-- Exchanging a neutron for a proton reverses the sign of the pairing term. -/
private theorem liquid_drop_pairing_adjacent (Z N : ℕ) :
    liquidDropMassPairing (Z + 1) N = -liquidDropMassPairing Z (N + 1) := by
  have parity (n : ℕ) : Even (n + 1) ↔ ¬ Even n := by
    simp only [Nat.even_iff]
    omega
  simp only [liquidDropMassPairing, parity]
  by_cases hZ : Even Z <;> by_cases hN : Even N <;> norm_num [hZ, hN]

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
  intro A q x shift
  let center := betaStableZ A aC aA mH mn
  let σ := liquidDropMassPairing Z N
  let δ := aP / Real.sqrt A
  have hA : 0 < A := by dsimp only [A]; exact_mod_cast hCount
  have hq : 0 < q := by dsimp only [q]; positivity
  have hq₂ : 0 < 2 * q := by positivity
  have hMass (z n : ℕ) (hIsobar : z + n = Z + N) :
      pairedLiquidDropMass aV aS aC aA aP mH mn z n =
        (aA + mn - aV) * A + aS * A ^ (2 / 3 : ℝ) - q * center ^ 2 +
          q * ((z : ℝ) - center) ^ 2 + liquidDropMassPairing z n * δ := by
    have hCount' : 0 < z + n := by rwa [hIsobar]
    have h := paired_liquid_drop_mass_eq_parabola aV aS aC aA aP mH mn hC hAsym z n hCount'
    dsimp only at h
    rw [hIsobar] at h
    exact h
  have hMid := hMass Z N rfl
  change _ = _ + q * x ^ 2 + σ * δ at hMid
  have hShift : shift = σ * δ / q := rfl
  refine and_congr (forall_congr' ?_) (forall_congr' ?_)
  · intro hN
    have hPair := liquid_drop_pairing_adjacent Z (N - 1)
    rw [show N - 1 + 1 = N by omega] at hPair
    have hRight := hMass (Z + 1) (N - 1) (by omega)
    have hOffset : ((Z + 1 : ℕ) : ℝ) - center = x + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      change (Z : ℝ) + 1 - center = (Z : ℝ) - center + 1
      ring
    rw [hPair, hOffset] at hRight
    change _ = _ + q * (x + 1) ^ 2 + (-σ) * δ at hRight
    have hDiff :
        pairedLiquidDropMass aV aS aC aA aP mH mn (Z + 1) (N - 1) -
          pairedLiquidDropMass aV aS aC aA aP mH mn Z N =
          q * (1 + 2 * x) - 2 * σ * δ := by
      linear_combination hRight - hMid
    have hBound : -(1 / 2) + shift = (-q + 2 * σ * δ) / (2 * q) := by
      rw [hShift]
      field_simp [hq.ne']
    rw [← sub_nonneg, hDiff, hBound, div_le_iff₀ hq₂]
    constructor <;> intro h <;> linarith only [h]
  · intro hZ
    have hPair := liquid_drop_pairing_adjacent (Z - 1) N
    rw [show Z - 1 + 1 = Z by omega] at hPair
    have hPair' : liquidDropMassPairing (Z - 1) (N + 1) = -σ := by
      change _ = -liquidDropMassPairing Z N
      linarith only [hPair]
    have hLeft := hMass (Z - 1) (N + 1) (by omega)
    have hOffset : ((Z - 1 : ℕ) : ℝ) - center = x - 1 := by
      rw [Nat.cast_sub (show 1 ≤ Z by omega), Nat.cast_one]
      change (Z : ℝ) - 1 - center = (Z : ℝ) - center - 1
      ring
    rw [hPair', hOffset] at hLeft
    change _ = _ + q * (x - 1) ^ 2 + (-σ) * δ at hLeft
    have hDiff :
        pairedLiquidDropMass aV aS aC aA aP mH mn (Z - 1) (N + 1) -
          pairedLiquidDropMass aV aS aC aA aP mH mn Z N =
          q * (1 - 2 * x) - 2 * σ * δ := by
      linear_combination hLeft - hMid
    have hBound : 1 / 2 - shift = (q - 2 * σ * δ) / (2 * q) := by
      rw [hShift]
      field_simp [hq.ne']
    rw [← sub_nonneg, hDiff, hBound, le_div_iff₀ hq₂]
    constructor <;> intro h <;> linarith only [h]

end Coelestis.Nuclear
