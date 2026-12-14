import Coelestis.SolidElectronic.KdotP

/-!
# Tests for BS-08 · k·p effective-mass tensor

1. **The hypotheses can hold together** (the statements are not vacuous): a two-band model with
   gap `Δ > 0` (`E₀ = 0`, `E₁ = Δ`) has a strict lowest band (hence a non-degenerate one), and the
   interband momentum `P = [[0, p], [conj p, 0]]` is Hermitian for every complex `p`.
2. **Known answer** (one dimension): for this two-band model the lower band has
   `1/m* = 1 − 2|p|²/Δ` and the upper band `1/m* = 1 + 2|p|²/Δ` — the textbook two-band k·p result
   that a small gap and a strong interband coupling make the conduction band light and the valence
   band heavy (or hole-like). For the lower band the exact energy has second difference tending to
   `1 − 2|p|²/Δ` (BS-08.7).
3. **Definition check**: at `k = 0` the k·p Hamiltonian is `diagonal E` and the second-order energy
   is `E_n`.
-/

namespace Coelestis.SolidElectronic.Test

open Matrix Filter
open scoped Topology

/-- Two bands with energies `0` and `Δ` at `k = 0`. -/
def twoBandEnergies (Δ : ℝ) : Fin 2 → ℝ := ![0, Δ]

/-- One direction; interband momentum `⟨0|p̂|1⟩ = p`, no intraband momentum. -/
def twoBandMomentum (p : ℂ) : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun _ => !![0, p; (starRingEnd ℂ) p, 0]

theorem twoBand_ground {Δ : ℝ} (hΔ : 0 < Δ) :
    Coelestis.Response.IsSimpleGround (twoBandEnergies Δ) 0 := by
  intro n hn
  fin_cases n
  · exact absurd rfl hn
  · simpa [twoBandEnergies] using hΔ

theorem twoBand_hermitian (p : ℂ) (a : Fin 1) : (twoBandMomentum p a).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoBandMomentum, conjTranspose_apply]

/-- Test 1: the hypotheses of BS-08.5–BS-08.7 are satisfiable together. -/
example : ∃ (e : Fin 2 → ℝ) (P : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ),
    Coelestis.Response.IsSimpleGround e 0 ∧
      FQChem.StatePrep.PerturbationTheory.Nondegenerate e 0 ∧ ∀ a, (P a).IsHermitian :=
  ⟨twoBandEnergies 1, twoBandMomentum 1, twoBand_ground one_pos,
    fun n hn => (twoBand_ground one_pos n hn).ne', twoBand_hermitian 1⟩

/-- Test 2a: lower band, `1/m* = 1 − 2|p|²/Δ`. -/
theorem twoBand_lower (Δ : ℝ) (p : ℂ) (a b : Fin 1) :
    inverseEffectiveMass (twoBandEnergies Δ) (twoBandMomentum p) 0 a b =
      1 - 2 * Complex.normSq p / Δ := by
  have huniv : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have hab : a = b := Subsingleton.elim a b
  subst hab
  simp only [inverseEffectiveMass, of_apply, huniv, Finset.sum_singleton, twoBandMomentum,
    twoBandEnergies, Matrix.one_apply_eq]
  simp [Complex.mul_conj]
  ring

/-- Test 2b: upper band, `1/m* = 1 + 2|p|²/Δ`. -/
theorem twoBand_upper (Δ : ℝ) (p : ℂ) (a b : Fin 1) :
    inverseEffectiveMass (twoBandEnergies Δ) (twoBandMomentum p) 1 a b =
      1 + 2 * Complex.normSq p / Δ := by
  have huniv : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hab : a = b := Subsingleton.elim a b
  subst hab
  simp only [inverseEffectiveMass, of_apply, huniv, Finset.sum_singleton, twoBandMomentum,
    twoBandEnergies, Matrix.one_apply_eq]
  simp [Complex.mul_conj, mul_comm]
  ring

/-- Test 2c: the second-order lower-band energy is `k²/2 · (1 − 2|p|²/Δ)` (BS-08.2). -/
example (Δ : ℝ) (p : ℂ) (k : Fin 1 → ℝ) :
    kpSecondOrderEnergy (twoBandEnergies Δ) (twoBandMomentum p) 0 k =
      (1 / 2) * (1 - 2 * Complex.normSq p / Δ) * k 0 ^ 2 := by
  rw [kpSecondOrderEnergy_eq _ _ _ (twoBand_hermitian p)]
  simp only [dotProduct, mulVec, Fin.sum_univ_one, twoBand_lower]
  simp [bandMomentum, twoBandMomentum, twoBandEnergies]
  ring

/-- Test 2d: for `Δ > 0` the exact lower band has second difference tending to `1 − 2|p|²/Δ`
along the unit direction (BS-08.7). -/
example (Δ : ℝ) (hΔ : 0 < Δ) (p : ℂ) :
    Tendsto (fun h : ℝ =>
        (lowestBandEnergy (twoBandEnergies Δ) (twoBandMomentum p) (h • fun _ => 1) -
          2 * lowestBandEnergy (twoBandEnergies Δ) (twoBandMomentum p) 0 +
          lowestBandEnergy (twoBandEnergies Δ) (twoBandMomentum p) ((-h) • fun _ => 1)) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (1 - 2 * Complex.normSq p / Δ)) := by
  have h := tendsto_secondDifference_lowestBand (twoBandEnergies Δ) (twoBandMomentum p) 0
    (twoBand_hermitian p) (twoBand_ground hΔ) (fun _ => 1)
  simpa [dotProduct, mulVec, twoBand_lower] using h

/-- Test 3a: at `k = 0` the k·p Hamiltonian is `diagonal E`. -/
example {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (e : ι → ℝ)
    (P : κ → Matrix ι ι ℂ) :
    kpHamiltonian e P 0 = Matrix.diagonal (fun m => (e m : ℂ)) := by
  simp [kpHamiltonian, kpCoupling]

/-- Test 3b: at `k = 0` the second-order energy is the band energy `E_n`. -/
example {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (e : ι → ℝ)
    (P : κ → Matrix ι ι ℂ) (n : ι) :
    kpSecondOrderEnergy e P n 0 = e n := by
  rw [kpSecondOrderEnergy_eq_sum]
  simp

end Coelestis.SolidElectronic.Test
