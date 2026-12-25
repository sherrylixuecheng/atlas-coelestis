import Coelestis.ManyBody.WickFourOperator

/-!
# MB-26 · Four-operator fermionic Wick normal ordering (fully normal-ordered form)

Theory: Wick's theorem for fermions, in its operator form, for the four-letter word
`aᵢ aⱼ c†ₖ c†ₗ`. The word equals its normal-ordered product `c†ₖ c†ₗ aᵢ aⱼ`, plus the four
single contractions, each multiplying a normal-ordered pair `c† a`, plus the two full
contractions `δⱼₖ δᵢₗ − δᵢₖ δⱼₗ`, with the fermionic signs. Taking the vacuum expectation
leaves only the full contractions.

Setting: the finite fermionic Fock space on `M` modes from the vendored `lean_dft` library
(`QM.ManyBody.Fock`), with creation `cre` and annihilation `ann` as `2ᴹ × 2ᴹ` complex
matrices satisfying the canonical anticommutation relations. The contraction
`wickContraction i j` is the scalar matrix `δᵢⱼ · 1` (imported from
`Coelestis.ManyBody.WickFourOperator`). The vacuum is the empty configuration `∅`.

Assumptions: none beyond the CAR representation; the result is an operator identity and needs
no Gaussian or quasi-free state.

Proof sketch: anticommute each annihilator past each creator with `{aᵢ, c†ⱼ} = δᵢⱼ`, using that
the scalar contractions commute with every operator. The vacuum statement follows because
every normal-ordered term ends in an annihilator, which kills `∅`.

Not covered: Wick's theorem for words of arbitrary length, time-ordered products, Gaussian
(quasi-free) states other than the vacuum, and infinitely many modes.

This module corrects MB-26.1 (`wick_four_normal_order` in `ManyBody/WickFourOperator`), whose
right-hand side was not normal ordered: its term `aᵢ δⱼₖ c†ₗ` is anti-normal ordered and hides
the double contraction `δⱼₖ δᵢₗ`. Statement corrected 2026-12-24 by owner direction; new human
review pending.

Catalogue id: MB-26. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ManyBody

open QM.ManyBody Matrix

/-- Four-letter fermionic Wick identity, fully normal ordered:
`aᵢ aⱼ c†ₖ c†ₗ = c†ₖ c†ₗ aᵢ aⱼ − δⱼₖ c†ₗ aᵢ + δᵢₖ c†ₗ aⱼ + δⱼₗ c†ₖ aᵢ − δᵢₗ c†ₖ aⱼ
  + δⱼₖ δᵢₗ − δᵢₖ δⱼₗ`. -/
theorem wick_four_normal_order_full {M : ℕ} (i j k l : Fin M) :
    ann i * ann j * cre k * cre l =
      cre k * cre l * ann i * ann j
      - wickContraction j k * cre l * ann i + wickContraction i k * cre l * ann j
      + wickContraction j l * cre k * ann i - wickContraction i l * cre k * ann j
      + wickContraction j k * wickContraction i l
      - wickContraction i k * wickContraction j l := by
  have hComm : ∀ (S : FockOp M) (p q : Fin M),
      wickContraction p q * S = S * wickContraction p q := by
    intro S p q
    unfold wickContraction
    split_ifs <;> simp
  have had : ann i * cre l = wickContraction i l - cre l * ann i :=
    eq_sub_of_add_eq (ann_mul_cre_add i l)
  have h1 : ann i * wickContraction j k * cre l =
      wickContraction j k * wickContraction i l - wickContraction j k * cre l * ann i := by
    rw [← hComm (ann i), mul_assoc, had]
    noncomm_ring
  have h2 : cre k * ann i * wickContraction j l = wickContraction j l * cre k * ann i := by
    rw [← hComm (cre k * ann i), mul_assoc]
  have h3 : cre k * wickContraction i l * ann j = wickContraction i l * cre k * ann j := by
    rw [← hComm (cre k)]
  rw [wick_four_normal_order, h1, h2, h3]
  noncomm_ring

private lemma mul_ann_vacuum {M : ℕ} (A : FockOp M) (i : Fin M) :
    (A * ann i) ∅ ∅ = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hNe : (∅ : Finset (Fin M)) ≠ insert i u := fun hEq =>
    (Finset.insert_nonempty i u).ne_empty hEq.symm
  simp [ann_apply, hNe]

/-- Vacuum expectation of the four-letter word:
`⟨0| aᵢ aⱼ c†ₖ c†ₗ |0⟩ = δⱼₖ δᵢₗ − δᵢₖ δⱼₗ`. -/
theorem wick_four_vacuum_expectation {M : ℕ} (i j k l : Fin M) :
    (ann i * ann j * cre k * cre l) ∅ ∅ =
      (if j = k then 1 else 0) * (if i = l then 1 else 0)
      - (if i = k then 1 else 0) * (if j = l then 1 else 0) := by
  rw [wick_four_normal_order_full]
  simp only [Matrix.add_apply, Matrix.sub_apply, mul_ann_vacuum, sub_zero, add_zero, zero_add]
  unfold wickContraction
  split_ifs <;> simp

end Coelestis.ManyBody
