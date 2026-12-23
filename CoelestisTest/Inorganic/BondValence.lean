import Coelestis.Inorganic.BondValence
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum

/-!
# IC-12 known answers

A two-bond periodic incidence quotient has one cation and one anion, with
two distinct bonds between their representatives. Each bond carries 1/2
valence unit in the exact model, giving charge magnitudes 1 on both sides.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

private def endIon (_ : Fin 2) : Unit := ()

private theorem halfValenceSum (a : Unit) :
    bondValenceSum endIon (fun _ => (1 / 2 : ℝ)) a = 1 := by
  cases a
  norm_num [bondValenceSum, endIon]

example (e : Fin 2) : paulingBondStrength endIon (fun _ => 1) e = 1 / 2 := by
  norm_num [paulingBondStrength, endIon]

example (r₀ b : ℝ) : exponentialBondValence r₀ b r₀ = 1 := by
  simp [exponentialBondValence]

example : ∀ a, bondValenceSum endIon (paulingBondStrength endIon (fun _ => 1)) a = 1 :=
  (bondValenceSums_pauling_iff endIon endIon (fun _ => 1 / 2)
    (fun _ => 1) (fun _ => 1) (fun _ => 1 / 2) (fun _ => rfl) halfValenceSum).mp
    halfValenceSum


/-! A heterogeneous quotient: three bonds, two cations of charges `2` and `3`, and two
anions. Cation `0` has two bonds (strength `1` each), cation `1` has one bond (strength `3`);
anion `0` receives bonds `0` and `2` (valence sum `4`), anion `1` receives bond `1` (sum `1`). -/

private def cat3 : Fin 3 → Fin 2 := ![0, 0, 1]
private def an3 : Fin 3 → Fin 2 := ![0, 1, 0]
private noncomputable def w3 : Fin 3 → ℝ := ![1, 1, 3]
private noncomputable def zC3 : Fin 2 → ℝ := ![2, 3]
private noncomputable def zA3 : Fin 2 → ℝ := ![4, 1]
private noncomputable def s3 : Fin 2 → ℝ := ![1, 3]

private theorem cat3_sums : ∀ c, bondValenceSum cat3 w3 c = zC3 c := by
  intro c
  rw [bondValenceSum, Finset.sum_filter, Fin.sum_univ_three]
  fin_cases c <;> simp [cat3, w3, zC3] <;> norm_num

private theorem an3_sums : ∀ a, bondValenceSum an3 w3 a = zA3 a := by
  intro a
  rw [bondValenceSum, Finset.sum_filter, Fin.sum_univ_three]
  fin_cases a <;> simp [an3, w3, zA3] <;> norm_num

/-- Known answers: Pauling's rule holds for the anions with strengths `1, 1, 3`, and the
total charges agree, `2 + 3 = 4 + 1`. -/
example : (∀ a, bondValenceSum an3 (paulingBondStrength cat3 zC3) a = zA3 a) ∧
    (∑ c, zC3 c) = ∑ a, zA3 a :=
  ⟨(bondValenceSums_pauling_iff cat3 an3 w3 zC3 zA3 s3
      (fun e => by fin_cases e <;> simp [w3, s3, cat3]) cat3_sums).mp an3_sums,
    bondValenceSums_electroneutral cat3 an3 w3 zC3 zA3 cat3_sums an3_sums⟩

/-- Pauling strength of the single bond of the trivalent cation is `3 / 1 = 3`. -/
example : paulingBondStrength cat3 zC3 2 = 3 := by
  have hCard : (Finset.univ.filter fun f : Fin 3 => cat3 f = cat3 2).card = 1 := by decide
  rw [paulingBondStrength, hCard]
  simp [cat3, zC3]

/-- Brown–Altermatt valence at `r₀ = 2`, `b = 1/2`: `s(5/2) = e⁻¹`, and a shorter bond
`r = 3/2` carries strictly more valence (`e`). -/
example : exponentialBondValence 2 (1 / 2) (5 / 2) = Real.exp (-1) ∧
    exponentialBondValence 2 (1 / 2) (5 / 2) < exponentialBondValence 2 (1 / 2) (3 / 2) := by
  refine ⟨by norm_num [exponentialBondValence], ?_⟩
  exact exponentialBondValence_strictAnti 2 (1 / 2) (by norm_num) (by norm_num)

end Coelestis.Inorganic
