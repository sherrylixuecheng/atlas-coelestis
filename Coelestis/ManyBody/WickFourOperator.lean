import QM.ManyBody.Fock
import Mathlib.Tactic.NoncommRing

/-!
# MB-26 · A four-operator Wick normal-ordering identity

On the finite CAR Fock representation, moving two annihilators through
two creators yields the normal-ordered word, four single-contraction
terms and the two double contractions with their fermionic signs.
This is an operator identity, so it applies before taking any
expectation and requires no Gaussian state.
-/
namespace Coelestis.ManyBody

open QM.ManyBody Matrix

/-- The vacuum contraction of a finite annihilator-creator pair as a scalar matrix. -/
def wickContraction {M : ℕ} (i j : Fin M) : FockOp M :=
  if i = j then 1 else 0

/-- Four-letter operator Wick identity in the order aᵢ aⱼ c†ₖ c†ₗ. -/
theorem wick_four_normal_order {M : ℕ} (i j k l : Fin M) :
    ann i * ann j * cre k * cre l =
      cre k * cre l * ann i * ann j +
      ann i * wickContraction j k * cre l + wickContraction i k * cre l * ann j +
      cre k * ann i * wickContraction j l - cre k * wickContraction i l * ann j -
      wickContraction i k * wickContraction j l := by
  let a := ann i
  let b := ann j
  let c := cre k
  let d := cre l
  let U := wickContraction j k
  let V := wickContraction i k
  let W := wickContraction j l
  let X := wickContraction i l
  have hbc : b * c = U - c * b :=
    eq_sub_of_add_eq (ann_mul_cre_add j k)
  have hac : a * c = V - c * a :=
    eq_sub_of_add_eq (ann_mul_cre_add i k)
  have hbd : b * d = W - d * b :=
    eq_sub_of_add_eq (ann_mul_cre_add j l)
  have had : a * d = X - d * a :=
    eq_sub_of_add_eq (ann_mul_cre_add i l)
  change a * b * c * d =
    c * d * a * b + a * U * d + V * d * b + c * a * W - c * X * b - V * W
  calc
    a * b * c * d = a * (U - c * b) * d := by rw [← hbc]; noncomm_ring
    _ = a * U * d - (V - c * a) * b * d := by rw [← hac]; noncomm_ring
    _ = a * U * d - V * (W - d * b) + c * a * (W - d * b) := by rw [← hbd]; noncomm_ring
    _ = a * U * d - V * (W - d * b) + c * a * W - c * (a * d) * b := by
      noncomm_ring
    _ = _ := by rw [had]; noncomm_ring

end Coelestis.ManyBody
