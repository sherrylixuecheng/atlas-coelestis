import Coelestis.Spectroscopy.HarmonicReferenceFiniteMomentumSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# SP-06 · Thermal plane-wave density response of the native harmonic oscillator

A normalized Gibbs mixture at inverse temperature β > 0 weights every native
one-dimensional oscillator eigenstate. The exp(i q x) momentum kick has wave number q
and transfers momentum ℏq. Its energy-transfer measure includes all upward, downward and
elastic lines. Swapping the native initial and final states gives detailed balance as an
equality of measures. A per-state absolute energy-transfer bound and the finite Gibbs
mean excitation justify the signed first moment ℏ²q²/(2m).

The oscillator is a single continuum degree of freedom. The result concerns the density
response at arbitrary real wave number and positive inverse temperature.

Catalogue id: SP-06. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open QuantumMechanics.OneDimension Constants MeasureTheory
open scoped ENNReal

namespace Coelestis.Spectroscopy

/-- Gibbs partition sum over the actual native energies, including zero-point energy. -/
def harmonicThermalPartition (Q : HarmonicOscillator) (β : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-β * Q.eigenValue n)

/-- Gibbs probability of native initial level n. -/
def harmonicThermalOccupation (Q : HarmonicOscillator) (β : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-β * Q.eigenValue n) / harmonicThermalPartition Q β

/-- Gibbs-weighted transition probability for the native plane-wave matrix element. -/
def harmonicThermalKickWeight (Q : HarmonicOscillator) (β q : ℝ) (n k : ℕ) : ℝ :=
  harmonicThermalOccupation Q β n * harmonicReferenceKickProbability Q q n k

/-- The full countable distribution of signed energy transfers from the Gibbs mixture. -/
def harmonicThermalDensityResponse (Q : HarmonicOscillator) (β q : ℝ) : Measure ℝ :=
  Measure.sum fun p : ℕ × ℕ =>
    ENNReal.ofReal (harmonicThermalKickWeight Q β q p.1 p.2) •
      Measure.dirac (Q.eigenValue p.2 - Q.eigenValue p.1)

private theorem harmonicThermal_energy_diff (Q : HarmonicOscillator) (n k : ℕ) :
    Q.eigenValue k - Q.eigenValue n = ((ℏ : ℝ) * Q.ω) * ((k : ℝ) - n) := by
  unfold HarmonicOscillator.eigenValue
  ring

private theorem harmonicThermal_occupation_nonneg (Q : HarmonicOscillator) (β : ℝ) (n : ℕ) :
    0 ≤ harmonicThermalOccupation Q β n :=
  div_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => (Real.exp_pos _).le)

private theorem harmonicThermal_weight_nonneg (Q : HarmonicOscillator) (β q : ℝ) (n k : ℕ) :
    0 ≤ harmonicThermalKickWeight Q β q n k :=
  mul_nonneg (harmonicThermal_occupation_nonneg Q β n) (sq_nonneg _)

/-- The actual partition sum is finite, with normalized geometric occupations and
a finite mean excitation number. -/
theorem harmonic_thermal_gibbs_weights (Q : HarmonicOscillator) (β : ℝ) (hβ : 0 < β) :
    let r := Real.exp (-β * ((ℏ : ℝ) * Q.ω))
    HasSum (fun n : ℕ => Real.exp (-β * Q.eigenValue n))
      (Real.exp (-β * Q.eigenValue 0) / (1 - r)) ∧
    (∀ n : ℕ, harmonicThermalOccupation Q β n = (1 - r) * r ^ n) ∧
    HasSum (harmonicThermalOccupation Q β) 1 ∧
    Summable (fun n : ℕ => (n : ℝ) * harmonicThermalOccupation Q β n) := by
  let r := Real.exp (-β * ((ℏ : ℝ) * Q.ω))
  let c := Real.exp (-β * Q.eigenValue 0)
  have hc : 0 < c := Real.exp_pos _
  have hr : 0 < r := Real.exp_pos _
  have hrOne : r < 1 := by
    rw [show r = Real.exp (-β * ((ℏ : ℝ) * Q.ω)) from rfl, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) (mul_pos ℏ_pos Q.hω)
  have hTerm (n : ℕ) : Real.exp (-β * Q.eigenValue n) = c * r ^ n := by
    have hE := harmonicThermal_energy_diff Q 0 n
    simp only [Nat.cast_zero, sub_zero] at hE
    have hArg : -β * Q.eigenValue n =
        -β * Q.eigenValue 0 + (n : ℝ) * (-β * ((ℏ : ℝ) * Q.ω)) := by
      linear_combination -β * hE
    rw [hArg, Real.exp_add, Real.exp_natCast_mul]
  have hG := hasSum_geometric_of_lt_one hr.le hrOne
  have hp : HasSum (fun n : ℕ => Real.exp (-β * Q.eigenValue n)) (c / (1 - r)) := by
    simpa only [div_eq_mul_inv, ← hTerm] using hG.mul_left c
  have hOcc (n : ℕ) : harmonicThermalOccupation Q β n = (1 - r) * r ^ n := by
    unfold harmonicThermalOccupation harmonicThermalPartition
    rw [hp.tsum_eq, hTerm]
    field_simp [hc.ne', (sub_pos.mpr hrOne).ne']
    <;> ring
  have hSum : HasSum (harmonicThermalOccupation Q β) 1 := by
    have h := hG.mul_left (1 - r)
    rw [mul_inv_cancel₀ (sub_pos.mpr hrOne).ne'] at h
    simpa only [← hOcc] using h
  have hNorm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_pos hr] using hrOne
  have hn : Summable (fun n : ℕ => (n : ℝ) ^ 1 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hNorm
  refine ⟨hp, hOcc, hSum, ?_⟩
  simpa only [hOcc, pow_one, mul_left_comm] using hn.mul_left (1 - r)

/-- The fixed-q spatial matrix element itself is symmetric upon exchanging real Hermite states. -/
theorem harmonic_thermal_kick_reversal (Q : HarmonicOscillator) (q : ℝ) (n k : ℕ) :
    harmonicReferenceKickFormFactor Q q n k = harmonicReferenceKickFormFactor Q q k n := by
  unfold harmonicReferenceKickFormFactor
  apply integral_congr_ae
  filter_upwards with x
  rw [Q.eigenfunction_conj, Q.eigenfunction_conj]
  ring

/-- The exact all-reference recoil controls the absolute transition energy by at most
twice the available initial excitation energy above the ground state. -/
theorem harmonic_thermal_absolute_transfer_bound (Q : HarmonicOscillator) (q : ℝ) (n : ℕ) :
    Summable (fun k : ℕ =>
      |Q.eigenValue k - Q.eigenValue n| * harmonicReferenceKickProbability Q q n k) ∧
    (∑' k : ℕ, |Q.eigenValue k - Q.eigenValue n| * harmonicReferenceKickProbability Q q n k) ≤
      ((ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m)) + 2 * (Q.eigenValue n - Q.eigenValue 0) := by
  let P := harmonicReferenceKickProbability Q q n
  let E (k : ℕ) := Q.eigenValue k - Q.eigenValue n
  let d := 2 * (Q.eigenValue n - Q.eigenValue 0)
  let R := (ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m)
  have hP (k : ℕ) : 0 ≤ P k := sq_nonneg _
  have hExc (k : ℕ) : 0 ≤ Q.eigenValue k - Q.eigenValue 0 := by
    rw [harmonicThermal_energy_diff Q 0 k, Nat.cast_zero, sub_zero]
    exact mul_nonneg (mul_pos ℏ_pos Q.hω).le (Nat.cast_nonneg k)
  have hBound (k : ℕ) : |E k| * P k ≤ (E k + d) * P k := by
    apply mul_le_mul_of_nonneg_right _ (hP k)
    rw [abs_le]
    dsimp [E, d]
    constructor <;> linarith [hExc n, hExc k]
  obtain ⟨hTotal, hMoment⟩ := harmonic_reference_kick_spectral_f_sum Q q n
  have hMajor : HasSum (fun k => (E k + d) * P k) (R + d) := by
    simpa only [← add_mul, mul_one] using hMoment.add (hTotal.mul_left d)
  have hAbs := hMajor.summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (hP k)) hBound
  refine ⟨hAbs, ?_⟩
  exact (hAbs.tsum_le_tsum hBound hMajor.summable).trans_eq hMajor.tsum_eq

private theorem harmonicThermal_weight_reverse (Q : HarmonicOscillator) (β q : ℝ) (n k : ℕ) :
    harmonicThermalKickWeight Q β q k n =
      Real.exp (-β * (Q.eigenValue k - Q.eigenValue n)) * harmonicThermalKickWeight Q β q n k := by
  have hOcc : harmonicThermalOccupation Q β k =
      Real.exp (-β * (Q.eigenValue k - Q.eigenValue n)) * harmonicThermalOccupation Q β n := by
    unfold harmonicThermalOccupation
    rw [← mul_div_assoc, ← Real.exp_add]
    rw [show -β * (Q.eigenValue k - Q.eigenValue n) + -β * Q.eigenValue n =
      -β * Q.eigenValue k by ring]
  have hKick : harmonicReferenceKickProbability Q q k n = harmonicReferenceKickProbability Q q n k :=
    congrArg (fun z : ℂ => ‖z‖ ^ 2) (harmonic_thermal_kick_reversal Q q k n)
  rw [harmonicThermalKickWeight, harmonicThermalKickWeight, hOcc, hKick, mul_assoc]

/-- Reflection of the entire signed energy measure is its Gibbs exponential tilt. -/
theorem harmonic_thermal_density_detailed_balance (Q : HarmonicOscillator) (β q : ℝ)
    (hβ : 0 < β) :
    let μ := harmonicThermalDensityResponse Q β q
    Measure.map (fun E : ℝ => -E) μ = μ.withDensity (fun E : ℝ => ENNReal.ofReal (Real.exp (-β * E))) := by
  let D (p : ℕ × ℕ) := Q.eigenValue p.2 - Q.eigenValue p.1
  let C (p : ℕ × ℕ) := ENNReal.ofReal (harmonicThermalKickWeight Q β q p.1 p.2)
  let F (E : ℝ) := ENNReal.ofReal (Real.exp (-β * E))
  have hNeg : Measurable (fun E : ℝ => -E) := measurable_neg
  let A (p : ℕ × ℕ) : Measure ℝ := C p • Measure.dirac (-D p)
  let B (p : ℕ × ℕ) : Measure ℝ := (C p * F (D p)) • Measure.dirac (D p)
  have hMap :
      Measure.map (fun E : ℝ => -E) (harmonicThermalDensityResponse Q β q) = Measure.sum A := by
    unfold harmonicThermalDensityResponse
    rw [Measure.map_sum hNeg.aemeasurable]
    congr 1
    funext p
    rw [Measure.map_smul _ hNeg.aemeasurable, Measure.map_dirac' hNeg]
  have hTilt : (harmonicThermalDensityResponse Q β q).withDensity F = Measure.sum B := by
    unfold harmonicThermalDensityResponse
    rw [withDensity_sum]
    congr 1
    funext p
    rw [withDensity_smul_measure, dirac_withDensity, smul_smul]
  change Measure.map (fun E : ℝ => -E) (harmonicThermalDensityResponse Q β q) =
    (harmonicThermalDensityResponse Q β q).withDensity F
  rw [hMap, hTilt]
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  let swap := Equiv.prodComm ℕ ℕ
  calc
    (∑' p, A p s) = ∑' p, A (swap p) s := (swap.tsum_eq (fun p => A p s)).symm
    _ = ∑' p, B p s := by
      refine tsum_congr fun p => ?_
      have hD : -D (swap p) = D p := by dsimp [D, swap]; ring
      have hC : C (swap p) = C p * F (D p) := by
        dsimp [C, F, D, swap]
        rw [harmonicThermal_weight_reverse Q β q p.1 p.2,
          ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
      dsimp only [A, B]
      rw [hD, hC]

/-- The actual thermal line measure is normalized, has an integrable energy transfer,
and its signed mean energy equals the physical recoil. -/
theorem harmonic_thermal_density_f_sum (Q : HarmonicOscillator) (β q : ℝ) (hβ : 0 < β) :
    let μ := harmonicThermalDensityResponse Q β q
    μ Set.univ = 1 ∧ Integrable (fun E : ℝ => E) μ ∧
      (∫ E : ℝ, E ∂μ) = (ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m) := by
  let w := harmonicThermalOccupation Q β
  let W (p : ℕ × ℕ) := harmonicThermalKickWeight Q β q p.1 p.2
  let D (p : ℕ × ℕ) := Q.eigenValue p.2 - Q.eigenValue p.1
  let μ := harmonicThermalDensityResponse Q β q
  let R := (ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m)
  have hw (n : ℕ) : 0 ≤ w n := harmonicThermal_occupation_nonneg Q β n
  have hW (p : ℕ × ℕ) : 0 ≤ W p := harmonicThermal_weight_nonneg Q β q p.1 p.2
  obtain ⟨_, _, hGibbs, hLevel⟩ := harmonic_thermal_gibbs_weights Q β hβ
  have hRow (n : ℕ) : HasSum (fun k => W (n, k)) (w n) := by
    simpa only [W, w, harmonicThermalKickWeight, mul_one] using
      (harmonic_reference_kick_spectral_f_sum Q q n).1.mul_left (w n)
  have hMass : Summable W := (summable_prod_of_nonneg hW).2
    ⟨fun n => (hRow n).summable, by simpa only [(hRow _).tsum_eq] using hGibbs.summable⟩
  have hAbsRow (n : ℕ) : Summable (fun k => W (n, k) * |D (n, k)|) := by
    simpa only [W, D, harmonicThermalKickWeight, mul_assoc, mul_comm, mul_left_comm] using
      (harmonic_thermal_absolute_transfer_bound Q q n).1.mul_left (w n)
  have hDom : Summable (fun n : ℕ => w n * (R + 2 * (Q.eigenValue n - Q.eigenValue 0))) := by
    have h := (hGibbs.summable.mul_left R).add (hLevel.mul_left (2 * ((ℏ : ℝ) * Q.ω)))
    refine h.congr fun n => ?_
    simp only [w, harmonicThermal_energy_diff, Nat.cast_zero, sub_zero]
    ring
  have hAbs : Summable (fun p => W p * |D p|) := by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (hW p) (abs_nonneg _))).2
      ⟨hAbsRow, hDom.of_nonneg_of_le (fun n => tsum_nonneg fun k =>
        mul_nonneg (hW (n, k)) (abs_nonneg _)) ?_⟩
    intro n
    calc
      (∑' k, W (n, k) * |D (n, k)|) =
          w n * ∑' k, |D (n, k)| * harmonicReferenceKickProbability Q q n k := by
        rw [← tsum_mul_left]
        exact tsum_congr fun k => by dsimp [w, W, harmonicThermalKickWeight]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_thermal_absolute_transfer_bound Q q n).2 (hw n)
  have hSigned : Summable (fun p => W p * D p) := by
    apply Summable.of_norm
    simpa only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hW _)] using hAbs
  have hRowSigned (n : ℕ) : HasSum (fun k => W (n, k) * D (n, k)) (w n * R) := by
    simpa only [W, D, R, harmonicThermalKickWeight, mul_assoc, mul_comm, mul_left_comm] using
      (harmonic_reference_kick_spectral_f_sum Q q n).2.mul_left (w n)
  change μ Set.univ = 1 ∧ Integrable (fun E : ℝ => E) μ ∧ (∫ E, E ∂μ) = R
  refine ⟨?_, ?_, ?_⟩
  · change Measure.sum (fun p => ENNReal.ofReal (W p) • Measure.dirac (D p)) Set.univ = 1
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hW hMass, hMass.tsum_prod]
    simp_rw [(hRow _).tsum_eq]
    rw [hGibbs.tsum_eq, ENNReal.ofReal_one]
  · change Integrable (fun E : ℝ => E)
      (Measure.sum (fun p => ENNReal.ofReal (W p) • Measure.dirac (D p)))
    refine integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top) ?_
    simpa only [ENNReal.toReal_ofReal (hW _), Real.norm_eq_abs] using hAbs
  · change (∫ x, x ∂Measure.sum (fun p => ENNReal.ofReal (W p) • Measure.dirac (D p))) = R
    rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (hW _), smul_eq_mul]
    rw [hSigned.tsum_prod]
    simp_rw [(hRowSigned _).tsum_eq]
    rw [tsum_mul_right, hGibbs.tsum_eq, one_mul]

/-- A zero wave number leaves only the elastic line for every positive temperature. -/
theorem harmonic_thermal_density_zero_wave (Q : HarmonicOscillator) (β : ℝ) (hβ : 0 < β) :
    harmonicThermalDensityResponse Q β 0 = Measure.dirac (0 : ℝ) := by
  classical
  have hEntry (n k : ℕ) : harmonicReferenceKickFormFactor Q 0 n k =
      if k = n then (1 : ℂ) else 0 := by
    have hInner := (orthonormal_iff_ite.mp Q.eigenfunction_orthonormal) k n
    rw [QuantumMechanics.OneDimension.HilbertSpace.inner_mk_mk] at hInner
    simpa [harmonicReferenceKickFormFactor] using hInner
  have hProb (n k : ℕ) : harmonicReferenceKickProbability Q 0 n k = if k = n then 1 else 0 := by
    rw [harmonicReferenceKickProbability, hEntry]
    split_ifs <;> simp
  have hGibbs := (harmonic_thermal_gibbs_weights Q β hβ).2.2.1
  ext s hs
  rw [harmonicThermalDensityResponse, Measure.sum_apply _ hs, tsum_prod']
  have hLine (n : ℕ) :
      (∑' k : ℕ, (ENNReal.ofReal (harmonicThermalKickWeight Q β 0 n k) •
          Measure.dirac (Q.eigenValue k - Q.eigenValue n)) s) =
        ENNReal.ofReal (harmonicThermalOccupation Q β n) * Measure.dirac (0 : ℝ) s := by
    simp only [Measure.smul_apply, smul_eq_mul, harmonicThermalKickWeight, hProb]
    have hTerm (k : ℕ) :
        ENNReal.ofReal (harmonicThermalOccupation Q β n * (if k = n then 1 else 0)) *
          Measure.dirac (Q.eigenValue k - Q.eigenValue n) s =
        if k = n then ENNReal.ofReal (harmonicThermalOccupation Q β n) *
          Measure.dirac (0 : ℝ) s else 0 := by
      by_cases hk : k = n <;> simp [hk]
    simp_rw [hTerm]
    exact tsum_ite_eq n (fun _ : ℕ =>
      ENNReal.ofReal (harmonicThermalOccupation Q β n) * Measure.dirac (0 : ℝ) s)
  simp_rw [hLine]
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
    (harmonicThermal_occupation_nonneg Q β) hGibbs.summable, hGibbs.tsum_eq, ENNReal.ofReal_one, one_mul]

end Coelestis.Spectroscopy
