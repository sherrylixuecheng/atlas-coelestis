import Coelestis.CriticalPhenomena.SimonLiebArticulation

/-! CP-96 tests: articulation factorization for two-spin sides with nonsymmetric weights.

Each side is `Fin 2` with spin `±1` and global flip `swap 0 1`. The conditional weights
`3, 1` (left) and `2, 1` (right) for articulation spin up are mirrored for spin down. The
correlations are `⟨AB⟩ = 1/6`, `⟨AM⟩ = 1/2` and `⟨MB⟩ = 1/3`. -/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example (x : Bool) : (if !x then (1 : ℝ) else -1) = -(if x then 1 else -1) := by
  cases x <;> norm_num

example : (∑ b : Bool, (1 : ℝ)) = 2 := by simp

private def flipTwo : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

private def spinU (x : Fin 2) : ℝ := if x = 0 then 1 else -1

private def weightL (b : Bool) (x : Fin 2) : ℝ :=
  if b then (if x = 0 then 3 else 1) else (if x = 0 then 1 else 3)

private def weightR (b : Bool) (y : Fin 2) : ℝ :=
  if b then (if y = 0 then 2 else 1) else (if y = 0 then 1 else 2)

private lemma weightL_flip (x : Fin 2) : weightL false x = weightL true (flipTwo x) := by
  fin_cases x <;> simp [weightL, flipTwo]

private lemma weightR_flip (y : Fin 2) : weightR false y = weightR true (flipTwo y) := by
  fin_cases y <;> simp [weightR, flipTwo]

private lemma spinU_flip (x : Fin 2) : spinU (flipTwo x) = -spinU x := by
  fin_cases x <;> simp [spinU, flipTwo]

private lemma weightL_sum_ne : ∑ x, weightL true x ≠ 0 := by
  norm_num [weightL, Fin.sum_univ_two]

private lemma weightR_sum_ne : ∑ y, weightR true y ≠ 0 := by
  norm_num [weightR, Fin.sum_univ_two]

/-- Known answer: `⟨AB⟩ = (2·1 + (-2)·(-1)) / (4·3 + 4·3) = 1/6`. -/
example : (∑ b : Bool, (∑ x, weightL b x * spinU x) * (∑ y, weightR b y * spinU y)) /
    (∑ b : Bool, (∑ x, weightL b x) * (∑ y, weightR b y)) = 1 / 6 := by
  norm_num [weightL, weightR, spinU, Fin.sum_univ_two, Fintype.sum_bool]

/-- Known answer: `⟨AM⟩ = 12/24 = 1/2`. -/
example : (∑ b : Bool, (if b then (1 : ℝ) else -1) * (∑ x, weightL b x * spinU x) *
      ∑ y, weightR b y) / (∑ b : Bool, (∑ x, weightL b x) * (∑ y, weightR b y)) = 1 / 2 := by
  norm_num [weightL, weightR, spinU, Fin.sum_univ_two, Fintype.sum_bool]

/-- Non-vacuity witness: every hypothesis of `simon_lieb_articulation_factorization` holds for
the two-spin sides above. -/
example :
    let Z := ∑ b : Bool, (∑ x, weightL b x) * (∑ y, weightR b y)
    let AB := (∑ b : Bool, (∑ x, weightL b x * spinU x) * (∑ y, weightR b y * spinU y)) / Z
    let AM := (∑ b : Bool, (if b then 1 else -1) *
      (∑ x, weightL b x * spinU x) * ∑ y, weightR b y) / Z
    let MB := (∑ b : Bool, (if b then 1 else -1) *
      (∑ x, weightL b x) * ∑ y, weightR b y * spinU y) / Z
    AB = AM * MB :=
  simon_lieb_articulation_factorization flipTwo flipTwo spinU spinU weightL weightR
    weightL_flip weightR_flip spinU_flip spinU_flip weightL_sum_ne weightR_sum_ne

end Coelestis.CriticalPhenomena
