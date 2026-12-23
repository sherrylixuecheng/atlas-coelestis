import Coelestis.MaterialsResponse.LandauDevonshire

/-!
# Tests for MR-31 · Landau–Devonshire ferroelectric susceptibility

1. **The hypotheses can hold together**: for `a = 1`, `T₀ = 0`, `b = c = 0`, `T = 1` the free
   energy is `P²/2 − EP`, whose global minimizer is `P_eq(E) = E`; this branch is continuous, so the
   susceptibility theorem applies and gives `χ = 1`.
2. **Known answer, second order**: `a = 1`, `T₀ = 2`, `b = 1`, `c = 0`. At `T = 1` the spontaneous
   polarization is `P_s = √(1·1/1) = 1` and `χ⁻¹ = −1 + 3 = 2 = 2a(T₀ − T)`; at `T = 3`,
   `χ⁻¹(0) = 1 = a(T − T₀)`: ratio `2`. The below-transition field branches have slopes `1/2` and reach `±2` at fields `±6`.
3. **Known answer, first order**: `a = 1`, `T₀ = 0`, `b = −4`, `c = 3`. Then
   `T_c = 3·16/(16·3) = 1`, the jump is `√(−3b/(4c)) = √1 = 1`, `F(1) = 1/2 − 1 + 1/2 = 0 = F(0)` at
   `T_c`, and `χ⁻¹(0) = 1`, `χ⁻¹(1) = 1 − 12 + 15 = 4` at `T_c`.
-/

namespace Coelestis.MaterialsResponse.Test

open Real Set Filter Topology
open Coelestis.MaterialsResponse

/-- Test 1: `P_eq(E) = E` is a global minimizer of `P²/2 − EP` for every `E`. -/
private theorem linear_isMinOn (E : ℝ) :
    IsMinOn (landauDevonshireFreeEnergy 1 0 0 0 E 1) univ E := by
  intro x _
  simp only [mem_ofPred_eq, landauDevonshireFreeEnergy]
  nlinarith [sq_nonneg (x - E)]

/-- Test 1: the susceptibility theorem applies to this branch (non-vacuity) and gives `χ = 1`. -/
private theorem linear_susceptibility : HasDerivAt (fun E : ℝ => E) 1 0 := by
  have h := hasDerivAt_equilibriumPolarization (a := 1) (T₀ := 0) (b := 0) (c := 0) (T := 1)
    (Peq := fun E => E) linear_isMinOn continuousAt_id
    (by norm_num [landauDevonshireInvSusceptibility])
  simpa [landauDevonshireInvSusceptibility] using h

/-- Test 2: the spontaneous polarization at `T = 1` is `1`. -/
private theorem secondOrder_isMinOn_one : IsMinOn (landauDevonshireFreeEnergy 1 2 1 0 0 1) univ 1 :=
  (landauDevonshire_isMinOn_iff_of_lt one_pos one_pos (by norm_num)).mpr (Or.inl (by norm_num))

/-- Test 2: `χ⁻¹ = 2` below `T₀` and `1` above. -/
example : landauDevonshireInvSusceptibility 1 2 1 0 1 1 = 2 := by
  norm_num [landauDevonshireInvSusceptibility]

example : landauDevonshireInvSusceptibility 1 2 1 0 1 1 = 2 * 1 * (2 - 1) :=
  landauDevonshire_invSusceptibility_of_isMinOn_lt one_pos one_pos (by norm_num)
    secondOrder_isMinOn_one

example : landauDevonshireInvSusceptibility 1 2 1 0 3 0 = 1 := by
  norm_num [landauDevonshireInvSusceptibility]

/-- In the broken-symmetry quartic model the two field branches start at ±1, have slopes 1/2,
and reach the global equilibria ±2 at field ±6. -/
example : ∃ Pplus Pminus : ℝ → ℝ,
    Pplus 0 = 1 ∧ Pminus 0 = -1 ∧
    (∀ E, 0 ≤ E → IsMinOn (landauDevonshireFreeEnergy 1 2 1 0 E 1) univ (Pplus E)) ∧
    (∀ E, E ≤ 0 → IsMinOn (landauDevonshireFreeEnergy 1 2 1 0 E 1) univ (Pminus E)) ∧
    HasDerivWithinAt Pplus (1 / 2) (Ici 0) 0 ∧
    HasDerivWithinAt Pminus (1 / 2) (Iic 0) 0 ∧ Pplus 6 = 2 ∧ Pminus (-6) = -2 := by
  obtain ⟨Pplus, Pminus, hplus0, hminus0, hminPlus, hminMinus, hderivPlus, hderivMinus⟩ :=
    susceptibility_landauDevonshire_below (a := 1) (T₀ := 2) (b := 1) (T := 1)
      one_pos one_pos (by norm_num)
  norm_num at hplus0 hminus0 hderivPlus hderivMinus
  refine ⟨Pplus, Pminus, hplus0, hminus0, hminPlus, hminMinus,
    by norm_num; exact hderivPlus, by norm_num; exact hderivMinus, ?_, ?_⟩
  · have hstate := landauDevonshireField_eq_of_isMinOn (hminPlus 6 (by norm_num))
    have hfactor : (Pplus 6 - 2) * ((Pplus 6 + 1)^2 + 2) = 0 := by
      unfold landauDevonshireField at hstate
      linear_combination hstate
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right (by positivity))
  · have hstate := landauDevonshireField_eq_of_isMinOn (hminMinus (-6) (by norm_num))
    have hfactor : (Pminus (-6) + 2) * ((Pminus (-6) - 1)^2 + 2) = 0 := by
      unfold landauDevonshireField at hstate
      linear_combination hstate
    have := (mul_eq_zero.mp hfactor).resolve_right (by positivity)
    linarith

/-- The two half-line branches give a global selection that jumps at zero field. -/
example : ∃ P : ℝ → ℝ, P 0 = 1 ∧
    (∀ E, IsMinOn (landauDevonshireFreeEnergy 1 2 1 0 E 1) univ (P E)) ∧
    ¬ ContinuousAt P 0 := by
  obtain ⟨Pplus, Pminus, hplus0, -, hminPlus, hminMinus, -, -⟩ :=
    susceptibility_landauDevonshire_below (a := 1) (T₀ := 2) (b := 1) (T := 1)
      one_pos one_pos (by norm_num)
  let P (E : ℝ) := if 0 ≤ E then Pplus E else Pminus E
  have hmin (E : ℝ) : IsMinOn (landauDevonshireFreeEnergy 1 2 1 0 E 1) univ (P E) := by
    by_cases hE : 0 ≤ E
    · simpa [P, hE] using hminPlus E hE
    · simpa [P, hE] using hminMinus E (le_of_lt (lt_of_not_ge hE))
  refine ⟨P, ?_, hmin, no_continuous_global_quartic_selection one_pos one_pos (by norm_num) P hmin⟩
  norm_num [P] at hplus0 ⊢
  exact hplus0

/-- Test 3: `T_c = 1`. -/
private theorem tc_eq_one : landauDevonshireTc 1 0 (-4) 3 = 1 := by
  norm_num [landauDevonshireTc]

/-- Test 3: at `T_c = 1`, `P = 1` is a zero-field equilibrium. -/
private theorem firstOrder_isMinOn_one : IsMinOn (landauDevonshireFreeEnergy 1 0 (-4) 3 0 1) univ 1 := by
  have h := (landauDevonshire_firstOrder_isMinOn_iff_at_Tc (a := 1) (T₀ := 0) (b := -4) (c := 3)
    (P := 1) one_pos (by norm_num) (by norm_num)).mpr (Or.inr (Or.inl (by norm_num)))
  rwa [tc_eq_one] at h

/-- Test 3: equal free energies `F(1) = F(0) = 0` at `T_c`. -/
example : landauDevonshireFreeEnergy 1 0 (-4) 3 0 1 1 = 0 ∧
    landauDevonshireFreeEnergy 1 0 (-4) 3 0 1 0 = 0 := by
  constructor <;> norm_num [landauDevonshireFreeEnergy]

/-- Test 3: `χ⁻¹(0) = 1` and `χ⁻¹(1) = 4` at `T_c`. -/
example : landauDevonshireInvSusceptibility 1 0 (-4) 3 1 0 = 1 ∧
    landauDevonshireInvSusceptibility 1 0 (-4) 3 1 1 = 4 := by
  constructor <;> norm_num [landauDevonshireInvSusceptibility]

/-- Test 3: the closed form `3b²/(16c)` agrees. -/
example : landauDevonshireInvSusceptibility 1 0 (-4) 3 (landauDevonshireTc 1 0 (-4) 3) 0 = 1 := by
  rw [landauDevonshire_invSusceptibility_zero_at_Tc (T₀ := 0) (b := -4) (c := 3) one_pos
    (by norm_num)]
  norm_num

end Coelestis.MaterialsResponse.Test
