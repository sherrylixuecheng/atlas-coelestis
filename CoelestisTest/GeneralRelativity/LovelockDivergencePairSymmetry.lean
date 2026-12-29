import Coelestis.GeneralRelativity.LovelockDivergencePairSymmetry

/-!
GR-15 tests for pair-interchange symmetry from the divergence identity.

The witness is the first-order (`m = 1`, three pairs `ij|ab|cd`) coefficient
spanned by Kronecker contractions,
`Z = −4 δ_ij δ_ab δ_cd + 2(δ_ij δ_ac δ_bd + δ_ij δ_ad δ_bc + δ_ia δ_jb δ_cd
  + δ_ib δ_ja δ_cd + δ_ic δ_jd δ_ab + δ_id δ_jc δ_ab) − (the other eight
  complete contractions)`.
It is the unique (up to scale) contraction satisfying within-pair symmetry, the
normal cyclic identity across `ab|cd` and the divergence identity across
`ij|cd` (checked numerically, in agreement with Navarro–Navarro Lemma 2.2,
`dim (Div^1)^O = 1` for `n ≥ 3`). In three coordinates it is nonzero,
`Z(00|11|22) = −4`; in two coordinates the cutoff `n < 3` applies.
-/

namespace Coelestis.GeneralRelativity

private def kdZ {n : ℕ} (i j : Fin n) : ℤ := if i = j then 1 else 0

private def wZ {n : ℕ} (i j a b c d : Fin n) : ℤ :=
  -4 * kdZ i j * kdZ a b * kdZ c d +
    2 * (kdZ i j * kdZ a c * kdZ b d + kdZ i j * kdZ a d * kdZ b c +
      kdZ i a * kdZ j b * kdZ c d + kdZ i b * kdZ j a * kdZ c d +
      kdZ i c * kdZ j d * kdZ a b + kdZ i d * kdZ j c * kdZ a b) -
    (kdZ i a * kdZ j c * kdZ b d + kdZ i a * kdZ j d * kdZ b c +
      kdZ i b * kdZ j c * kdZ a d + kdZ i b * kdZ j d * kdZ a c +
      kdZ i c * kdZ j a * kdZ b d + kdZ i c * kdZ j b * kdZ a d +
      kdZ i d * kdZ j a * kdZ b c + kdZ i d * kdZ j b * kdZ a c)

private def wC {n : ℕ} (x : Fin (1 * 2 + 1) → Fin n × Fin n) : ℝ :=
  (wZ (x 0).1 (x 0).2 (x 1).1 (x 1).2 (x 2).1 (x 2).2 : ℤ)

private theorem slot00 : lovelockBlockSlot (0 : Fin 1) 0 = 1 := by decide
private theorem slot01 : lovelockBlockSlot (0 : Fin 1) 1 = 2 := by decide

private theorem wC_swap {n : ℕ}
    (h0 : ∀ i j a b c d : Fin n, wZ i j a b c d = wZ j i a b c d)
    (h1 : ∀ i j a b c d : Fin n, wZ i j a b c d = wZ i j b a c d)
    (h2 : ∀ i j a b c d : Fin n, wZ i j a b c d = wZ i j a b d c)
    (x : Fin (1 * 2 + 1) → Fin n × Fin n) (r : Fin (1 * 2 + 1)) :
    wC (Function.update x r (x r).swap) = wC x := by
  fin_cases r <;> simp [wC]
  · rw [h0]
  · rw [h1]
  · rw [h2]

private theorem wC_block {n : ℕ} (h l : Fin 1) (x : Fin (1 * 2 + 1) → Fin n × Fin n) :
    wC (x ∘ lovelockBlockSwap h l) = wC x := by
  have hl : h = l := Subsingleton.elim _ _
  subst hl
  simp [lovelockBlockSwap]

private theorem wC_normal {n : ℕ}
    (hN : ∀ i j a b c d : Fin n, wZ i j a b c d + wZ i j a c d b + wZ i j a d b c = 0)
    : LovelockPairCyclic (wC (n := n)) (lovelockBlockSlot 0 0) (lovelockBlockSlot 0 1) := by
  rw [slot00, slot01]
  intro x
  simp only [wC, Function.update_apply]
  simp
  exact_mod_cast hN _ _ _ _ _ _

private theorem wC_div {n : ℕ}
    (hD : ∀ i j a b c d : Fin n, wZ i j a b c d + wZ i c a b d j + wZ i d a b j c = 0)
    : LovelockPairCyclic (wC (n := n)) 0 (lovelockBlockSlot 0 1) := by
  rw [slot01]
  intro x
  simp only [wC, Function.update_apply]
  simp
  exact_mod_cast hD _ _ _ _ _ _

private theorem z3_0 : ∀ i j a b c d : Fin 3, wZ i j a b c d = wZ j i a b c d := by decide
private theorem z3_1 : ∀ i j a b c d : Fin 3, wZ i j a b c d = wZ i j b a c d := by decide
private theorem z3_2 : ∀ i j a b c d : Fin 3, wZ i j a b c d = wZ i j a b d c := by decide
private theorem z3_N : ∀ i j a b c d : Fin 3,
    wZ i j a b c d + wZ i j a c d b + wZ i j a d b c = 0 := by decide
private theorem z3_D : ∀ i j a b c d : Fin 3,
    wZ i j a b c d + wZ i c a b d j + wZ i d a b j c = 0 := by decide

/-- Non-vacuity: all hypotheses hold for a coefficient with value `−4`. -/
example : wC (n := 3) ![(0, 0), (1, 1), (2, 2)] = -4 := by
  norm_num [wC, wZ, kdZ]

/-- Known answer from `lovelockBlock_perm`: interchanging the free pair with the
pair `cd` leaves the coefficient unchanged, and both sides equal `−1`. -/
example : wC (n := 3) (![(0, 1), (0, 2), (1, 2)] ∘ Equiv.swap 0 2) = -1 := by
  rw [lovelockBlock_perm wC (wC_swap z3_0 z3_1 z3_2) wC_block 0 (wC_normal z3_N)
    (wC_div z3_D)]
  norm_num [wC, wZ, kdZ]

private theorem z2_0 : ∀ i j a b c d : Fin 2, wZ i j a b c d = wZ j i a b c d := by decide
private theorem z2_1 : ∀ i j a b c d : Fin 2, wZ i j a b c d = wZ i j b a c d := by decide
private theorem z2_2 : ∀ i j a b c d : Fin 2, wZ i j a b c d = wZ i j a b d c := by decide
private theorem z2_N : ∀ i j a b c d : Fin 2,
    wZ i j a b c d + wZ i j a c d b + wZ i j a d b c = 0 := by decide
private theorem z2_D : ∀ i j a b c d : Fin 2,
    wZ i j a b c d + wZ i c a b d j + wZ i d a b j c = 0 := by decide

/-- Known answer from `lovelockBlock_dimension_cutoff`: in two coordinates the
same contraction vanishes; the direct value agrees. -/
example : wC (n := 2) ![(0, 0), (1, 1), (1, 1)] = 0 :=
  lovelockBlock_dimension_cutoff (by decide) wC (wC_swap z2_0 z2_1 z2_2) wC_block 0
    (wC_normal z2_N) (wC_div z2_D) _

example : wC (n := 2) ![(0, 0), (1, 1), (1, 1)] = 0 := by
  norm_num [wC, wZ, kdZ]

end Coelestis.GeneralRelativity
