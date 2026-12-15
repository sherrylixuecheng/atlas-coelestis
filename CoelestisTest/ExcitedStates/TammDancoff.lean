import Coelestis.ExcitedStates.TammDancoff

/-!
# Tests for ES-10 · Tamm–Dancoff approximation

In a two-spin-orbital one-electron model, the occupied orbital has energy 1 and the
virtual orbital has energy 0. The stationary reference has a negative CIS gap of −1.
A separate one-mode block check retains the negative-frequency partner.
-/

set_option autoImplicit false

namespace Coelestis.ExcitedStates.Test

open Matrix QM.ManyBody

private abbrev reference : Finset (Fin 2) := {0}

private noncomputable def h : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1

private def single : SingleConfiguration reference :=
  ⟨⟨{1}, by simp [reference]⟩, 0, by simp [reference], 1, by decide, by simp [reference]⟩

private theorem hHerm : (ham h 0).IsHermitian := by
  have hHam : ham h 0 = cre (0 : Fin 2) * ann 0 := by
    simp [ham, twoBody, h, oneBody_single]
  rw [hHam, ann]
  exact isHermitian_mul_conjTranspose_self _

example : (ham h 0).IsHermitian ∧ HFStationary h 0 1 reference := by
  refine ⟨hHerm, (hfStationary_iff_singleCouplings_zero h 0 (one_mem _)
    reference hHerm).mpr ?_⟩
  intro i hi a ha
  rw [slaterState_one, slaterState_one, slaterCondon_single _ _ hi ha]
  have hi0 : i = 0 := Finset.mem_singleton.mp hi
  have ha0 : a ≠ 0 := fun e => ha (Finset.mem_singleton.mpr e)
  simp [h, hi0, Ne.symm ha0]

example : tdhfResonantBlock reference 1 (ham h 0) single single = -1 := by
  rw [tdhfResonantBlock_eq_cisExcitationMatrix]
  have hRef : referenceEnergy reference 1 (ham h 0) = 1 := by
    change inner ℂ (slaterState 1 reference) (toFockCLM (ham h 0) (slaterState 1 reference)) = 1
    rw [slaterState_one, slaterCondon_diag]
    simp [reference, h]
  have hSingle : cisMatrix reference 1 (ham h 0) single single = 0 := by
    change inner ℂ (slaterState 1 ({1} : Finset (Fin 2)))
      (toFockCLM (ham h 0) (slaterState 1 ({1} : Finset (Fin 2)))) = 0
    rw [slaterState_one, slaterCondon_diag]
    norm_num [h, Matrix.single]
  simp [cisExcitationMatrix, hRef, hSingle]

example :
    fromBlocks (!![(2 : ℂ)]) 0 0 (!![-2]) *ᵥ Sum.elim (0 : Fin 1 → ℂ) (fun _ => 1) =
      (-2 : ℂ) • Sum.elim (0 : Fin 1 → ℂ) (fun _ => 1) := by
  rw [fromBlocks_mulVec]
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [dotProduct, Function.comp_def]

end Coelestis.ExcitedStates.Test
