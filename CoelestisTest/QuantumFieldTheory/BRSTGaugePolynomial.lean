import Coelestis.QuantumFieldTheory.BRSTGaugePolynomial

/-! QF-27 · A nonzero odd matrix ghost with a vanishing square. -/

set_option autoImplicit false

open scoped Matrix

namespace Coelestis.QuantumFieldTheory

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

private def matrixDegree (p : Bool) : Set Mat :=
  {m | ∀ i j, (i = j ↔ p = true) → m i j = 0}

private def nilGhost : Mat := !![0, 1; 0, 0]

private theorem nilGhost_odd : nilGhost ∈ matrixDegree true := by
  intro i j hij
  have he : i = j := hij.mpr rfl
  subst j
  fin_cases i <;> norm_num [nilGhost]

private theorem nilGhost_sq : nilGhost * nilGhost = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [nilGhost, Matrix.mul_apply, Fin.sum_univ_two]

example : ([1, nilGhost, 1] : List Mat).prod ≠ 0 := by
  simp only [List.prod_cons, List.prod_nil, mul_one, one_mul]
  intro h
  have hEntry := congrArg (fun m : Mat => m 0 1) h
  norm_num [nilGhost] at hEntry

example : (0 : Mat →+ Mat) ((0 : Mat →+ Mat) ([1, nilGhost, 1] : List Mat).prod) = 0 := by
  refine brst_gauge_word_square (s := (0 : Mat →+ Mat)) (graded := matrixDegree)
    (a := 1) (b := 0) (c := nilGhost) (word := [1, nilGhost, 1])
    (hDegree := ?degree) (hLeibniz := ?leibniz) (ha := ?evenOne) (hb := ?oddZero)
    (hc := nilGhost_odd) (hA := by simp) (hB := by simp) (hC := by simp [nilGhost_sq])
    (hUnit := rfl) (hWord := ?letters)
  case degree =>
    intro p x hx i j hij
    change (0 : Mat) i j = 0
    simp
  case leibniz =>
    intro p x hx y
    cases p <;> simp
  case evenOne =>
    intro i j hij
    have hne : i ≠ j := by simpa using hij
    simp [Matrix.one_apply, hne]
  case oddZero =>
    intro i j _
    simp
  case letters =>
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h

end Coelestis.QuantumFieldTheory
