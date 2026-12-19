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
  sorry

end Coelestis.ManyBody
