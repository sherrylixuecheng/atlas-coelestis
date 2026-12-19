import Coelestis.GeneralRelativity.CompleteNullCongruenceArea
import Mathlib.Tactic

/-! Non-vacuity and known-area checks for the cut comparison (GR-48). -/

set_option autoImplicit false

open Set MeasureTheory

namespace CoelestisTest.GeneralRelativity

/-- A one-label model in screen dimension two with the nonstationary
    Raychaudhuri equality profile. The area grows from one to four. -/
example :
    (∫ _ : Unit, (1 + 0 : ℝ) ^ 2 ∂Measure.dirac ()) ≤
      ∫ _ : Unit, (1 + 1 : ℝ) ^ 2 ∂Measure.dirac () := by
  let μ : Measure Unit := Measure.dirac ()
  let J (_ : Unit) (s : ℝ) := (1 + s) ^ 2
  let θ (_ : Unit) (s : ℝ) := 2 / (1 + s)
  let θ' (_ : Unit) (s : ℝ) := -(2 / (1 + s) ^ 2)
  have hExpansion (x : Unit) (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (θ x) (θ' x s) s := by
    have hDenom : (1 + s : ℝ) ≠ 0 := by positivity
    convert (hasDerivAt_const s (2 : ℝ)).div ((hasDerivAt_id s).const_add 1) hDenom using 1
    · rfl
    · simp [θ', id, neg_div]
  have hRaychaudhuri (x : Unit) (s : ℝ) (hs : 0 ≤ s) :
      θ' x s ≤ -(θ x s ^ 2) / 2 := by
    have hDenom : (1 + s : ℝ) ≠ 0 := by positivity
    apply le_of_eq
    simp only [θ, θ']
    field_simp
  have hTransport (x : Unit) (s : ℝ) (hs : s ∈ Ioo 0 1) :
      HasDerivAt (J x) (θ x s * J x s) s := by
    have hsPos := hs.1
    have hDenom : (1 + s : ℝ) ≠ 0 := by positivity
    convert ((hasDerivAt_id s).const_add 1).pow 2 using 1
    · rfl
    · simp [J, θ, id]
      field_simp
  exact Coelestis.GeneralRelativity.null_cut_area_le_of_future_regular μ J θ θ'
    (fun _ => 1) (m := 2) (by norm_num) (fun _ => by norm_num) hExpansion hRaychaudhuri
    (fun _ => (continuous_const.add continuous_id |>.pow 2).continuousOn)
    (fun _ s _ => sq_nonneg (1 + s))
    hTransport (integrable_const ((1 + 0 : ℝ) ^ 2)) (integrable_const ((1 + 1 : ℝ) ^ 2))

example :
    (∫ _ : Unit, (1 + 0 : ℝ) ^ 2 ∂Measure.dirac ()) = 1 ∧
      (∫ _ : Unit, (1 + 1 : ℝ) ^ 2 ∂Measure.dirac ()) = 4 := by
  norm_num [integral_dirac]

end CoelestisTest.GeneralRelativity
