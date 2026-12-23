import Coelestis.PhaseTransformations.BeckerDoringSteadyFlux

/-!
# Tests for PT-17 · Becker–Döring steady flux on a finite chain

1. **The hypotheses can hold together**: for the chain `N = 3` with `β = α = f = 1`, the Szilard
   profile satisfies every hypothesis of `beckerDoring_steady_flux` (detailed balance, constant
   flux, `c 1 = f 1`, `c N = 0`).
2. **Known answers**: the resistance `∑_{n=1}^{2} 1/(1·1)` is `2`, so the flux is `1/2`, and the
   profile takes the values `c 1 = 1`, `c 2 = 1/2`, `c 3 = 0`.
3. **Known answer with non-uniform data**: `β = (·, 1, 2)`, `f = (·, 1, 1/2)` on `N = 3` gives the
   resistance `1/(1·1) + 1/(2·(1/2)) = 2`.
-/

namespace Coelestis.PhaseTransformations.Test

open Coelestis.PhaseTransformations Finset

private theorem one_pos_Ico : ∀ n ∈ Ico 1 3, (0 : ℝ) < (fun _ => (1 : ℝ)) n :=
  fun _ _ => one_pos

private theorem one_pos_Icc : ∀ n ∈ Icc 1 3, (0 : ℝ) < (fun _ => (1 : ℝ)) n :=
  fun _ _ => one_pos

private theorem one_detailed : ∀ n ∈ Ico 1 3,
    (fun _ => (1 : ℝ)) n * (fun _ => (1 : ℝ)) n =
      (fun _ => (1 : ℝ)) (n + 1) * (fun _ => (1 : ℝ)) (n + 1) :=
  fun _ _ => rfl

/-- Test 1: all hypotheses of the flux theorem hold for the Szilard profile with `N = 3`. -/
private theorem hypotheses_hold :
    let c := beckerDoringSteadyProfile (fun _ => (1 : ℝ)) (fun _ => 1) 3
    (∀ n ∈ Ico 1 3, beckerDoringFlux (fun _ => 1) (fun _ => 1) c n =
        1 / ∑ k ∈ Ico 1 3, 1 / ((fun _ => (1 : ℝ)) k * (fun _ => (1 : ℝ)) k)) ∧
      c 1 = 1 ∧ c 3 = 0 := by
  obtain ⟨h1, h3, hflux⟩ :=
    beckerDoring_steadyProfile (α := fun _ => (1 : ℝ)) (by norm_num) one_pos_Ico one_pos_Icc
      one_detailed
  exact ⟨hflux, h1, h3⟩

/-- Test 2a: the flux theorem applied to the witness gives `J = 1/2`. -/
private theorem flux_value :
    beckerDoringFlux (fun _ => (1 : ℝ)) (fun _ => 1)
      (beckerDoringSteadyProfile (fun _ => 1) (fun _ => 1) 3) 1 = 1 / 2 := by
  obtain ⟨h1, h3, hflux⟩ :=
    beckerDoring_steadyProfile (α := fun _ => (1 : ℝ)) (by norm_num) one_pos_Ico one_pos_Icc
      one_detailed
  have hJ := beckerDoring_steady_flux (by norm_num) one_pos_Ico one_pos_Icc one_detailed
    hflux h1 h3
  rw [hflux 1 (by decide), ← hJ]
  simp

/-- Test 2b: the profile value at the middle size is `1/2`. -/
private theorem profile_middle :
    beckerDoringSteadyProfile (fun _ => (1 : ℝ)) (fun _ => 1) 3 2 = 1 / 2 := by
  simp [beckerDoringSteadyProfile, beckerDoringResistance]

/-- Test 3: non-uniform resistance `1/(1·1) + 1/(2·(1/2)) = 2`. -/
private theorem resistance_nonuniform :
    beckerDoringResistance (fun n => (n : ℝ)) (fun n => 1 / (n : ℝ)) 1 3 = 2 := by
  simp [beckerDoringResistance, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
  norm_num

end Coelestis.PhaseTransformations.Test
