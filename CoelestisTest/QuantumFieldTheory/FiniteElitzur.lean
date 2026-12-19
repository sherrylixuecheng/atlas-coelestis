import Coelestis.QuantumFieldTheory.FiniteElitzur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
The two possible configurations of a single ℤ₂ link are acted on by a local gauge
transformation at one endpoint. With equal positive weights, the signed link
observable has zero orbit average and expectation, while its translate by a constant
keeps precisely that constant in the expectation.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

private abbrev Link := Multiplicative (ZMod 2)

local instance : Fintype Link := inferInstanceAs (Fintype (Fin 2))

private noncomputable def linkSign (x : Link) : ℝ :=
  if (show Fin 2 from x) = (0 : Fin 2) then 1 else -1

private theorem linkSign_average (x : Link) : localGaugeAverage Link linkSign x = 0 := by
  have hsum : (∑ g : Link, linkSign (g • x)) = 0 := by
    calc
      _ = ∑ g : Link, linkSign g :=
        Fintype.sum_equiv (Equiv.mulRight x) _ _ (fun _ => rfl)
      _ = 0 := by
        calc
          _ = (∑ g : Fin 2, (fun y : Fin 2 => linkSign y) g) := rfl
          _ = 0 := by
            rw [Fin.sum_univ_two]
            norm_num [linkSign]
  unfold localGaugeAverage
  rw [hsum, zero_div]

example : finiteGaugeExpectation (fun _ : Link => 1) linkSign = 0 := by
  apply finite_elitzur_zero_of_local_average (G := Link)
  · intro g x
    rfl
  · change (∑ _ : Fin 2, (1 : ℝ)) ≠ 0
    norm_num
  · exact linkSign_average

example : finiteGaugeExpectation (fun _ : Link => 1) (fun x => 3 + linkSign x) = 3 := by
  unfold finiteGaugeExpectation
  change (∑ x : Fin 2, (1 : ℝ) * (3 + linkSign x)) / (∑ _ : Fin 2, (1 : ℝ)) = 3
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [linkSign]

end Coelestis.QuantumFieldTheory
