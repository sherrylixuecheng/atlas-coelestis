import Coelestis.QuantumFieldTheory.BRSTGaugePolynomial
import Mathlib

/-!
# QF-27 · BRST nilpotency on the non-minimal sector: antighost and auxiliary field

Setting. As in `BRSTGaugePolynomial` (QF-109), `R` is an associative ring with a
supplied `ℤ/2` grading (`graded false` even, `graded true` odd) and `s : R →+ R` is an
odd additive operator obeying the signed Leibniz rule on homogeneous left factors.
The minimal sector consists of the even gauge potential `A`, the odd ghost `c` and the
odd derivative `b` of `c` in one direction, with
`s c = −c²`, `s b = −(bc + cb)`, `s A = −b − (cA − Ac)`.
Faddeev–Popov gauge fixing adds the non-minimal (trivial) pair: an odd antighost `c̄`
and an even auxiliary (Nakanishi–Lautrup) field `n`, with `s c̄ = n` and `s n = 0`.
All of these laws and the grading are explicit hypotheses; the unit is BRST closed.

Results.
* `brst_nonminimal_generators_square`: `s² = 0` on the antighost and the auxiliary field.
* `brst_nonminimal_word_square`: `s² = 0` on every word in `A, b, c, c̄, n`.
* `brst_nonminimal_polynomial_square`: `s² = 0` on every integer combination of such
  words, i.e. on the whole polynomial sector they generate.
* `brst_gauge_fixed_action_invariant`: if the classical action `S` is BRST closed,
  the gauge-fixed action `S + s Ψ` with any gauge-fixing fermion `Ψ` in that sector
  is BRST closed.

Proof sketch. The square of the signed Leibniz rule is the ordinary Leibniz rule
(`brst_square_mul`), so `s²` vanishes on words once it vanishes on the generators; on
`c̄` it is `s n = 0`, on `n` it is `s 0 = 0`, and on `A, b, c` it is QF-109.

Not covered: the Faddeev–Popov determinant and the ghost Berezin integral, the gauge
independence of the functional integral, the construction of the grading and of `s`
from a gauge theory, field-dependent spacetime structure beyond one derivative, and
continuum Yang–Mills renormalization.

Catalogue id: QF-27 (proposed propositions; builds on QF-109).
Written by Claude Opus 5.5 medium; imports the QF-109 module by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

section

variable {R : Type*} [Ring R]
variable (s : R →+ R) (graded : Bool → Set R)
variable (hDegree : ∀ (p : Bool) {x : R}, x ∈ graded p → s x ∈ graded (!p))
variable (hLeibniz : ∀ (p : Bool) {x : R}, x ∈ graded p → ∀ y : R,
  s (x * y) = if p then s x * y - x * s y else s x * y + x * s y)

/-- The antighost and the auxiliary field have zero BRST square. -/
theorem brst_nonminimal_generators_square (cbar n : R)
    (hCbar : s cbar = n) (hN : s n = 0) :
    s (s cbar) = 0 ∧ s (s n) = 0 := by
  exact ⟨by rw [hCbar, hN], by rw [hN, map_zero]⟩

include hDegree hLeibniz in
/-- The square is zero on words of all lengths in the gauge, ghost, antighost and
auxiliary generators. -/
theorem brst_nonminimal_word_square (a b c cbar n : R)
    (ha : a ∈ graded false) (hb : b ∈ graded true) (hc : c ∈ graded true)
    (hcbar : cbar ∈ graded true) (hn : n ∈ graded false)
    (hA : s a = -b - (c * a - a * c))
    (hB : s b = -(b * c + c * b))
    (hC : s c = -(c * c))
    (hCbar : s cbar = n) (hN : s n = 0) (hUnit : s 1 = 0)
    (word : List R)
    (hWord : ∀ x ∈ word, x = a ∨ x = b ∨ x = c ∨ x = cbar ∨ x = n) :
    s (s word.prod) = 0 := by
  obtain ⟨hA₂, hB₂, hC₂⟩ := brst_gauge_generators_square s graded hLeibniz
    a b c ha hb hc hA hB hC
  obtain ⟨hCbar₂, hN₂⟩ := brst_nonminimal_generators_square s cbar n hCbar hN
  induction word with
  | nil => simp [hUnit]
  | cons x rest ih =>
    have hRest := ih (fun y hy => hWord y (List.mem_cons_of_mem _ hy))
    rcases hWord x List.mem_cons_self with rfl | rfl | rfl | rfl | rfl
    · rw [List.prod_cons, brst_square_mul s graded hDegree hLeibniz false ha]
      simp [hA₂, hRest]
    · rw [List.prod_cons, brst_square_mul s graded hDegree hLeibniz true hb]
      simp [hB₂, hRest]
    · rw [List.prod_cons, brst_square_mul s graded hDegree hLeibniz true hc]
      simp [hC₂, hRest]
    · rw [List.prod_cons, brst_square_mul s graded hDegree hLeibniz true hcbar]
      simp [hCbar₂, hRest]
    · rw [List.prod_cons, brst_square_mul s graded hDegree hLeibniz false hn]
      simp [hN₂, hRest]

include hDegree hLeibniz in
/-- Integer linear combinations of such words: the whole generated polynomial sector,
including the gauge-fixing fermions. -/
theorem brst_nonminimal_polynomial_square {ι : Type*} (terms : Finset ι)
    (words : ι → List R) (coeff : ι → ℤ) (a b c cbar n : R)
    (ha : a ∈ graded false) (hb : b ∈ graded true) (hc : c ∈ graded true)
    (hcbar : cbar ∈ graded true) (hn : n ∈ graded false)
    (hA : s a = -b - (c * a - a * c))
    (hB : s b = -(b * c + c * b))
    (hC : s c = -(c * c))
    (hCbar : s cbar = n) (hN : s n = 0) (hUnit : s 1 = 0)
    (hWords : ∀ i ∈ terms, ∀ x ∈ words i,
      x = a ∨ x = b ∨ x = c ∨ x = cbar ∨ x = n) :
    s (s (∑ i ∈ terms, coeff i • (words i).prod)) = 0 := by
  simp only [map_sum, map_zsmul]
  apply Finset.sum_eq_zero
  intro i hi
  rw [brst_nonminimal_word_square s graded hDegree hLeibniz a b c cbar n ha hb hc hcbar hn
    hA hB hC hCbar hN hUnit (words i) (hWords i hi), smul_zero]

include hDegree hLeibniz in
/-- A BRST-closed action stays closed after adding the BRST variation of a gauge-fixing
fermion from the generated sector. -/
theorem brst_gauge_fixed_action_invariant {ι : Type*} (terms : Finset ι)
    (words : ι → List R) (coeff : ι → ℤ) (a b c cbar n S : R)
    (ha : a ∈ graded false) (hb : b ∈ graded true) (hc : c ∈ graded true)
    (hcbar : cbar ∈ graded true) (hn : n ∈ graded false)
    (hA : s a = -b - (c * a - a * c))
    (hB : s b = -(b * c + c * b))
    (hC : s c = -(c * c))
    (hCbar : s cbar = n) (hN : s n = 0) (hUnit : s 1 = 0)
    (hWords : ∀ i ∈ terms, ∀ x ∈ words i,
      x = a ∨ x = b ∨ x = c ∨ x = cbar ∨ x = n)
    (hClosed : s S = 0) :
    s (S + s (∑ i ∈ terms, coeff i • (words i).prod)) = 0 := by
  rw [map_add, hClosed, brst_nonminimal_polynomial_square s graded hDegree hLeibniz terms
    words coeff a b c cbar n ha hb hc hcbar hn hA hB hC hCbar hN hUnit hWords, zero_add]

end

end Coelestis.QuantumFieldTheory
