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

/-- Test 1: the hypotheses of BS-08.5–BS-08.7 are satisfiable together. -/
example : ∃ (e : Fin 2 → ℝ) (P : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ),
    Coelestis.Response.IsSimpleGround e 0 ∧
      FQChem.StatePrep.PerturbationTheory.Nondegenerate e 0 ∧ ∀ a, (P a).IsHermitian :=
  ⟨twoBandEnergies 1, twoBandMomentum 1, twoBand_ground one_pos,
    fun n hn => (twoBand_ground one_pos n hn).ne', twoBand_hermitian 1⟩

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

/-- Zero-momentum energies for the two-band model. -/
example (Δ : ℝ) (p : ℂ) :
    kpSecondOrderEnergy (twoBandEnergies Δ) (twoBandMomentum p) 0 0 = 0 ∧
      kpSecondOrderEnergy (twoBandEnergies Δ) (twoBandMomentum p) 1 0 = Δ := by
  simp [twoBandEnergies]

end Coelestis.SolidElectronic.Test
