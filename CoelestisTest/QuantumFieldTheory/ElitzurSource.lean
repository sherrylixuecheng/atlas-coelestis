import Coelestis.QuantumFieldTheory.ElitzurSource

/-! QF-152 · Tests for `elitzur_source_bound`.

Witness: a single ℤ₂ link acted on by a local gauge transformation, with the
gauge-breaking log weight `L = σ/2` (a source of strength 1/2 on the signed link
`σ = ±1`) and the observable `σ` itself. The orbit variation of `L` is at most
`δ = 1`, `|σ| ≤ 1`, and `σ` has zero orbit average, so the expectation in the
tilted state is bounded by `e − 1`. -/

set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

private abbrev Link := Multiplicative (ZMod 2)

local instance instFintypeElitzurSourceLink : Fintype Link := inferInstanceAs (Fintype (Fin 2))

private noncomputable def linkSign (x : Link) : ℝ :=
  if (show Fin 2 from x) = (0 : Fin 2) then 1 else -1

private theorem linkSign_cases (x : Link) : linkSign x = 1 ∨ linkSign x = -1 := by
  unfold linkSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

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

-- Every hypothesis discharged for the explicit source `L = σ/2`, `δ = 1`, `M = 1`.
example : |finiteGaugeExpectation (fun x : Link => Real.exp (linkSign x / 2)) linkSign| ≤
    (Real.exp 1 - 1) * 1 := by
  refine elitzur_source_bound (G := Link) (fun x => linkSign x / 2) linkSign 1 1
    zero_le_one ?_ ?_ linkSign_average
  · intro g x
    show |linkSign (g • x) / 2 - linkSign x / 2| ≤ 1
    rcases linkSign_cases (g • x) with h1 | h1 <;> rcases linkSign_cases x with h2 | h2 <;>
      (rw [h1, h2]; norm_num)
  · intro x
    rcases linkSign_cases x with h | h <;> (rw [h]; norm_num)

-- Known answers: with a gauge-invariant (constant) weight the signed observable averages to zero.
example : finiteGaugeExpectation (fun _ : Bool => 1)
    (fun x => if x then (1 : ℝ) else -1) = 0 := by
  simp [finiteGaugeExpectation, Fintype.sum_bool]

example : linkSign 1 = 1 := by
  unfold linkSign
  exact if_pos rfl

example (δ : ℝ) (hd : 0 ≤ δ) :
    |finiteGaugeExpectation (fun _ : Unit => Real.exp 0) (fun _ => 0)| ≤ (Real.exp δ - 1) * 1 := by
  simpa [finiteGaugeExpectation] using sub_nonneg.mpr (Real.one_le_exp hd)

end Coelestis.QuantumFieldTheory
