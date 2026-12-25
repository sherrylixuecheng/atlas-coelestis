import Coelestis.PhaseTransformations.BeckerDoringZeldovichLimit

/-!
# Tests for PT-06 · Zeldovich limit of the Becker–Döring steady flux

1. **Known answers for the definitions**: `E(0) = 3`, `E(1) = 0`; for `σ = 3`, `Δμ = 1` the
   critical size is `n* = 8`, the free energy there evaluated directly is
   `−8 + 3·8^{2/3} = 4`, and with `kT = 1` the Zeldovich factor is `√(1/(48π))`.
2. **The hypotheses can hold together**: with `Δμ = kT = N₁ = β* = 1`, the sink
   `M(σ) = ⌈2n*⌉₊`, the detachment coefficients fixed by detailed balance, the Szilard profile of
   PT-17 and its flux, every hypothesis of `beckerDoring_flux_zeldovich_limit` holds, so the
   exact flux of this family is asymptotic to the Zeldovich rate.
3. **Size-dependent attachment**: the surface-limited law `β_n = (n/n*)^{2/3}` has the known value
   `(1/8)^{2/3} = 1/4`, and the same family with this attachment, `α` fixed by detailed balance and
   the PT-17 Szilard profile satisfies every hypothesis of
   `beckerDoring_flux_zeldovich_limit_surfaceAttachment`.
-/

namespace Coelestis.PhaseTransformations.Test

open Coelestis.PhaseTransformations Finset Filter Topology Real

/-- Known answer: `E(0) = 3`. -/
example : nucleationShape 0 = 3 := by
  simp [nucleationShape]

/-- Known answer: `E(1) = 0` (the profile vanishes at the critical size). -/
example : nucleationShape 1 = 0 := by
  simp [nucleationShape]; norm_num

/-- Known answer: `n* = (2·3/(3·1))³ = 8`. -/
example : clusterCriticalSize 3 1 = 8 := by
  norm_num [clusterCriticalSize]

/-- Known answer by direct evaluation: `ΔG(8) = −8 + 3·8^{2/3} = 4` for `σ = 3`, `Δμ = 1`,
matching the barrier `4σ³/(27Δμ²) = 4`. -/
example : clusterFreeEnergy 3 1 8 = 4 ∧ 4 * (3 : ℝ) ^ 3 / (27 * 1 ^ 2) = 4 := by
  have h8 : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  refine ⟨?_, by norm_num⟩
  rw [clusterFreeEnergy, h8]; norm_num

/-- Known answer: for `σ = 3`, `Δμ = 1`, `kT = 1`, `|ΔG″(n*)| = 1/24` and
`Z = √(1/(48π))`. -/
example : zeldovichFactor 1 3 1 = √(1 / (48 * π)) := by
  rw [zeldovichFactor, deriv_deriv_clusterFreeEnergy_criticalSize (by norm_num) (by norm_num)]
  have h : clusterCriticalSize 3 1 = 8 := by norm_num [clusterCriticalSize]
  rw [h]
  congr 1
  rw [show -(1 : ℝ) / (3 * 8) = -(1 / 24) by norm_num, abs_neg, abs_of_pos (by norm_num)]
  field_simp
  ring

/-- Equilibrium densities of the witness family (`Δμ = kT = N₁ = 1`). -/
private noncomputable def fW (σ : ℝ) : ℕ → ℝ := clusterEquilibrium 1 1 σ 1

/-- Sink of the witness family: `M(σ) = ⌈2n*⌉₊`. -/
private noncomputable def MW (σ : ℝ) : ℕ := ⌈2 * clusterCriticalSize σ 1⌉₊

/-- Detachment coefficients fixed by detailed balance with `β* = 1`. -/
private noncomputable def αW (σ : ℝ) (k : ℕ) : ℝ := fW σ (k - 1) / fW σ k

private theorem fW_pos (σ : ℝ) (n : ℕ) : 0 < fW σ n := by
  rw [fW, clusterEquilibrium]; positivity

private theorem MW_gt_one : ∀ᶠ σ in atTop, 1 < MW σ := by
  filter_upwards [eventually_ge_atTop (3 / 2 : ℝ)] with σ hσ
  have h1 : 1 ≤ 2 * σ / (3 * 1) := by rw [le_div_iff₀ (by norm_num)]; linarith
  have h3 : 1 ≤ clusterCriticalSize σ 1 := by
    rw [clusterCriticalSize]; exact one_le_pow₀ h1
  have hc : 2 * clusterCriticalSize σ 1 ≤ (MW σ : ℝ) := Nat.le_ceil _
  have : (1 : ℝ) < MW σ := by linarith
  exact_mod_cast this

private theorem detailedW (σ : ℝ) : ∀ n ∈ Ico 1 (MW σ),
    (fun _ => (1 : ℝ)) n * fW σ n = αW σ (n + 1) * fW σ (n + 1) := by
  intro n _
  rw [αW, Nat.add_sub_cancel]
  have := fW_pos σ (n + 1)
  field_simp

/-- Non-vacuity witness: the hypotheses of `beckerDoring_flux_zeldovich_limit` hold together for
the Szilard steady states of the family, whose flux is therefore asymptotic to the Zeldovich
rate. -/
example : Tendsto (fun σ => (1 / ∑ k ∈ Ico 1 (MW σ), 1 / (1 * fW σ k)) /
    zeldovichRate 1 1 1 σ 1) atTop (𝓝 1) := by
  have hpos : ∀ σ, ∀ n ∈ Icc 1 (MW σ), 0 < fW σ n := fun σ n _ => fW_pos σ n
  have hprof : ∀ᶠ σ in atTop,
      beckerDoringSteadyProfile (fun _ => (1 : ℝ)) (fW σ) (MW σ) 1 = fW σ 1 ∧
      beckerDoringSteadyProfile (fun _ => (1 : ℝ)) (fW σ) (MW σ) (MW σ) = 0 ∧
      ∀ n ∈ Ico 1 (MW σ), beckerDoringFlux (fun _ => (1 : ℝ)) (αW σ)
        (beckerDoringSteadyProfile (fun _ => (1 : ℝ)) (fW σ) (MW σ)) n =
          1 / ∑ k ∈ Ico 1 (MW σ), 1 / ((fun _ => (1 : ℝ)) k * fW σ k) := by
    filter_upwards [MW_gt_one] with σ hσ
    exact beckerDoring_steadyProfile hσ (fun _ _ => one_pos) (hpos σ) (detailedW σ)
  exact beckerDoring_flux_zeldovich_limit (Δμ := 1) (kT := 1) (N₁ := 1) (β := 1) (c := 2)
    one_pos one_pos one_pos one_pos one_lt_two (M := MW)
    (Eventually.of_forall fun σ => Nat.le_ceil _)
    (α := αW) (conc := fun σ => beckerDoringSteadyProfile (fun _ => (1 : ℝ)) (fW σ) (MW σ))
    (Eventually.of_forall fun σ => detailedW σ)
    (hprof.mono fun σ h => h.2.2) (hprof.mono fun σ h => h.1) (hprof.mono fun σ h => h.2.1)

/-- Known answer for the surface-limited attachment law: `(1/8)^{2/3} = 1/4`. -/
example : ((1 : ℝ) / 8) ^ ((2 : ℝ) / 3) = 1 / 4 := by
  rw [show (1 : ℝ) / 8 = (1 / 2) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
  norm_num

/-- Surface-limited attachment coefficients of the witness family. -/
private noncomputable def βS (σ : ℝ) (k : ℕ) : ℝ :=
  1 * ((k : ℝ) / clusterCriticalSize σ 1) ^ ((2 : ℝ) / 3)

/-- Detachment coefficients fixed by detailed balance for `βS`. -/
private noncomputable def αS (σ : ℝ) (k : ℕ) : ℝ := βS σ (k - 1) * fW σ (k - 1) / fW σ k

private theorem βS_pos : ∀ᶠ σ in atTop, ∀ n ∈ Ico 1 (MW σ), 0 < βS σ n := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
  have hν : 0 < clusterCriticalSize σ 1 := by rw [clusterCriticalSize]; positivity
  rw [βS, one_mul]
  exact Real.rpow_pos_of_pos (div_pos (by linarith) hν) _

private theorem detailedS (σ : ℝ) : ∀ n ∈ Ico 1 (MW σ),
    βS σ n * fW σ n = αS σ (n + 1) * fW σ (n + 1) := by
  intro n _
  rw [αS, Nat.add_sub_cancel]
  have := fW_pos σ (n + 1)
  field_simp

/-- Non-vacuity witness for surface-limited attachment `β_n = (n/n*)^{2/3}`. -/
example : Tendsto (fun σ => (1 / ∑ k ∈ Ico 1 (MW σ), 1 / (βS σ k * fW σ k)) /
    zeldovichRate 1 1 1 σ 1) atTop (𝓝 1) := by
  have hpos : ∀ σ, ∀ n ∈ Icc 1 (MW σ), 0 < fW σ n := fun σ n _ => fW_pos σ n
  have hprof : ∀ᶠ σ in atTop,
      beckerDoringSteadyProfile (βS σ) (fW σ) (MW σ) 1 = fW σ 1 ∧
      beckerDoringSteadyProfile (βS σ) (fW σ) (MW σ) (MW σ) = 0 ∧
      ∀ n ∈ Ico 1 (MW σ), beckerDoringFlux (βS σ) (αS σ)
        (beckerDoringSteadyProfile (βS σ) (fW σ) (MW σ)) n =
          1 / ∑ k ∈ Ico 1 (MW σ), 1 / (βS σ k * fW σ k) := by
    filter_upwards [MW_gt_one, βS_pos] with σ hσ hβ
    exact beckerDoring_steadyProfile hσ hβ (hpos σ) (detailedS σ)
  exact beckerDoring_flux_zeldovich_limit_surfaceAttachment (Δμ := 1) (kT := 1) (N₁ := 1)
    (βstar := 1) (c := 2) one_pos one_pos one_pos one_pos one_lt_two (M := MW)
    (Eventually.of_forall fun σ => Nat.le_ceil _)
    (α := αS) (conc := fun σ => beckerDoringSteadyProfile (βS σ) (fW σ) (MW σ))
    (Eventually.of_forall fun σ => detailedS σ)
    (hprof.mono fun σ h => h.2.2) (hprof.mono fun σ h => h.1) (hprof.mono fun σ h => h.2.1)

end Coelestis.PhaseTransformations.Test
