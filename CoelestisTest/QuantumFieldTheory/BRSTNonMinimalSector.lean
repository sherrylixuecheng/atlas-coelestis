import Coelestis.QuantumFieldTheory.BRSTNonMinimalSector

/-! QF-27 · Tests for the non-minimal BRST sector.

Witness: on `2 × 2` rational matrices graded by diagonal (even) and off-diagonal
(odd) parts, `s` is the graded commutator with the odd nilpotent `E₂₁`. Then
`A = 1`, `b = 0`, `c = E₂₁`, `c̄ = E₁₂` and `n = 1` satisfy every hypothesis, with
the antighost variation `s c̄ = 1` nonzero. -/

set_option autoImplicit false

open scoped Matrix

namespace Coelestis.QuantumFieldTheory

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

private def parity (p : Bool) : Set Mat :=
  {m | ∀ i j, (i = j ↔ p = true) → m i j = 0}

/-- Graded commutator with `E₂₁`, written out entrywise. -/
private def sFun (x : Mat) : Mat := !![x 0 1, 0; x 0 0 - x 1 1, x 0 1]

private def sTest : Mat →+ Mat :=
  AddMonoidHom.mk' sFun (by
    intro x y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sFun] <;> ring)

private def antighost : Mat := !![0, 1; 0, 0]

private def ghost : Mat := !![0, 0; 1, 0]

private theorem sTest_degree (p : Bool) {x : Mat} (hx : x ∈ parity p) :
    sTest x ∈ parity (!p) := by
  intro i j hij
  cases p
  · have h01 : x 0 1 = 0 := hx 0 1 (by simp)
    fin_cases i <;> fin_cases j <;> simp [sTest, sFun, h01] at hij ⊢
  · have h00 : x 0 0 = 0 := hx 0 0 (by simp)
    have h11 : x 1 1 = 0 := hx 1 1 (by simp)
    fin_cases i <;> fin_cases j <;> simp [sTest, sFun, h00, h11] at hij ⊢

private theorem sTest_leibniz (p : Bool) {x : Mat} (hx : x ∈ parity p) (y : Mat) :
    sTest (x * y) = if p then sTest x * y - x * sTest y else sTest x * y + x * sTest y := by
  cases p
  · have h01 : x 0 1 = 0 := hx 0 1 (by simp)
    have h10 : x 1 0 = 0 := hx 1 0 (by simp)
    rw [if_neg Bool.false_ne_true]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sTest, sFun, Matrix.mul_apply, Fin.sum_univ_two, h01, h10] <;> ring
  · have h00 : x 0 0 = 0 := hx 0 0 (by simp)
    have h11 : x 1 1 = 0 := hx 1 1 (by simp)
    rw [if_pos rfl]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sTest, sFun, Matrix.mul_apply, Fin.sum_univ_two, h00, h11] <;> ring

private theorem one_even : (1 : Mat) ∈ parity false := by
  intro i j hij
  have hne : i ≠ j := by simpa using hij
  simp [Matrix.one_apply, hne]

private theorem zero_odd : (0 : Mat) ∈ parity true := by
  intro i j _
  simp

private theorem antighost_odd : antighost ∈ parity true := by
  intro i j hij
  have he : i = j := hij.mpr rfl
  subst j
  fin_cases i <;> simp [antighost]

private theorem ghost_odd : ghost ∈ parity true := by
  intro i j hij
  have he : i = j := hij.mpr rfl
  subst j
  fin_cases i <;> simp [ghost]

/-- Known answer: the antighost variation is the auxiliary field `1`, not zero. -/
private theorem sTest_antighost : sTest antighost = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sTest, sFun, antighost]

private theorem sTest_one : sTest 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sTest, sFun]

private theorem sTest_ghost : sTest ghost = -(ghost * ghost) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sTest, sFun, ghost, Matrix.mul_apply, Fin.sum_univ_two]

private theorem sTest_gauge : sTest 1 = -0 - (ghost * 1 - 1 * ghost) := by
  rw [sTest_one]
  simp

private theorem sTest_zero_law : sTest 0 = -(0 * ghost + ghost * 0) := by
  simp

example : sTest antighost ≠ 0 := by
  rw [sTest_antighost]
  exact one_ne_zero

/-- Known answer on a word: `s (c̄ c) = c`, so `s` is nonzero there while `s²` vanishes. -/
example : sTest (antighost * ghost) = ghost := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sTest, sFun, antighost, ghost, Matrix.mul_apply, Fin.sum_univ_two]

/-- Non-vacuity: all hypotheses of the word theorem hold together in the witness. -/
example : sTest (sTest ([antighost, ghost] : List Mat).prod) = 0 :=
  brst_nonminimal_word_square sTest parity sTest_degree sTest_leibniz
    1 0 ghost antighost 1 one_even zero_odd ghost_odd antighost_odd one_even
    sTest_gauge sTest_zero_law sTest_ghost sTest_antighost sTest_one sTest_one
    [antighost, ghost] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl h)))

end Coelestis.QuantumFieldTheory
