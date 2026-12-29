import Mathlib

/-!
# CP-22 · Winding and energy on one planar XY plaquette

Represent the four vertex angles in turns and use the orientation
0 → 1 → 2 → 3 → 0. The principal edge differences lie in [−1/2, 1/2).
Their sum is an integer because the differences of the chosen angle
representatives telescope. Changing representatives by integer turns
does not change the winding. The sum of the four cosine energy costs
is at least twice the winding squared. This is a deterministic
single-plaquette estimate, with the half-turn branch fixed as stated.
-/

set_option autoImplicit false
open Set
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

/-- Principal oriented edge increment measured in turns. -/
noncomputable def planarXYPlaquetteIncrement (θ : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  toIcoMod (by norm_num : (0 : ℝ) < 1) (-(1 / 2)) (θ (i + 1) - θ i)

/-- Integer winding defined from the corrections to the chosen angle representatives. -/
noncomputable def planarXYPlaquetteWinding (θ : Fin 4 → ℝ) : ℤ :=
  -(∑ i : Fin 4, toIcoDiv (by norm_num : (0 : ℝ) < 1) (-(1 / 2)) (θ (i + 1) - θ i))

/-- Unit-coupling cosine energy cost on the four oriented edges. -/
noncomputable def planarXYPlaquetteEnergy (θ : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, (1 - Real.cos (2 * Real.pi * (θ (i + 1) - θ i)))

/-- The sum of the principal edge increments is exactly the integer winding. -/
theorem planarXY_plaquette_increment_sum (θ : Fin 4 → ℝ) :
    (∑ i : Fin 4, planarXYPlaquetteIncrement θ i) = (planarXYPlaquetteWinding θ : ℝ) := by
  have hZero : (∑ i : Fin 4, (θ (i + 1) - θ i)) = 0 := by
    rw [Fin.sum_univ_four]
    change θ 1 - θ 0 + (θ 2 - θ 1) + (θ 3 - θ 2) + (θ 0 - θ 3) = 0
    ring
  unfold planarXYPlaquetteIncrement planarXYPlaquetteWinding
  simp_rw [← self_sub_toIcoDiv_mul, mul_one]
  rw [Finset.sum_sub_distrib, hZero, zero_sub, Int.cast_neg, Int.cast_sum]

/-- Shifting the angle representatives by integer turns leaves the winding unchanged. -/
theorem planarXY_plaquette_winding_add_int (θ : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    planarXYPlaquetteWinding (fun i => θ i + (k i : ℝ)) = planarXYPlaquetteWinding θ := by
  have hInc (i : Fin 4) : planarXYPlaquetteIncrement (fun j => θ j + (k j : ℝ)) i =
      planarXYPlaquetteIncrement θ i := by
    unfold planarXYPlaquetteIncrement
    have hShift : θ (i + 1) + (k (i + 1) : ℝ) - (θ i + (k i : ℝ)) =
        (θ (i + 1) - θ i) + ((k (i + 1) - k i : ℤ) : ℝ) * 1 := by
      push_cast
      ring
    rw [hShift, toIcoMod_add_intCast_mul]
  have hSum : (planarXYPlaquetteWinding (fun i => θ i + (k i : ℝ)) : ℝ) =
      (planarXYPlaquetteWinding θ : ℝ) := by
    simp only [← planarXY_plaquette_increment_sum, hInc]
  exact_mod_cast hSum

/-- A nonzero plaquette winding costs energy, quantified by a winding-squared bound. -/
theorem planarXY_plaquette_energy_lower (θ : Fin 4 → ℝ) :
    2 * ((planarXYPlaquetteWinding θ : ℝ) ^ 2) ≤ planarXYPlaquetteEnergy θ := by
  let d := planarXYPlaquetteIncrement θ
  have hBond (i : Fin 4) :
      8 * d i ^ 2 ≤ 1 - Real.cos (2 * Real.pi * (θ (i + 1) - θ i)) := by
    let k := toIcoDiv (by norm_num : (0 : ℝ) < 1) (-(1 / 2)) (θ (i + 1) - θ i)
    have hLift : d i + (k : ℝ) = θ (i + 1) - θ i := by
      simpa [d, k, planarXYPlaquetteIncrement] using
        toIcoMod_add_toIcoDiv_mul (by norm_num : (0 : ℝ) < 1)
          (-(1 / 2)) (θ (i + 1) - θ i)
    have hWrapped : d i ∈ Ico (-(1 / 2 : ℝ)) ((1 : ℝ) / 2) := by
      have h := toIcoMod_mem_Ico (by norm_num : (0 : ℝ) < 1)
        (-(1 / 2)) (θ (i + 1) - θ i)
      convert h using 2 <;> norm_num [d, planarXYPlaquetteIncrement]
    have hAbs : |2 * Real.pi * d i| ≤ Real.pi := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      have hd : |d i| ≤ 1 / 2 := abs_le.mpr ⟨hWrapped.1, hWrapped.2.le⟩
      calc
        _ ≤ (2 * Real.pi) * (1 / 2) := mul_le_mul_of_nonneg_left hd (by positivity)
        _ = _ := by ring
    have hCos := Real.cos_le_one_sub_mul_cos_sq hAbs
    have hScale : 2 / Real.pi ^ 2 * (2 * Real.pi * d i) ^ 2 = 8 * d i ^ 2 := by
      field_simp [Real.pi_ne_zero] <;> ring
    rw [hScale] at hCos
    rw [← hLift, show 2 * Real.pi * (d i + (k : ℝ)) =
      2 * Real.pi * d i + (k : ℝ) * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
    linarith only [hCos]
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hBond i)
  rw [← Finset.mul_sum] at hSum
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
    (fun _ => (1 : ℝ)) d
  have hQuad : (∑ i : Fin 4, d i) ^ 2 ≤ 4 * ∑ i : Fin 4, d i ^ 2 := by
    simpa using hCS
  change (∑ i : Fin 4, planarXYPlaquetteIncrement θ i) ^ 2 ≤ _ at hQuad
  rw [planarXY_plaquette_increment_sum] at hQuad
  unfold planarXYPlaquetteEnergy
  linarith only [hQuad, hSum]

end Coelestis.CriticalPhenomena
