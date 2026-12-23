import Coelestis.SoftMatter.PhantomProjectedShear

/-! PS-12 · A one-strand mode of unit length and deterministic unit second moment. -/
open MeasureTheory
set_option autoImplicit false
namespace Coelestis.SoftMatter
example : (∫ ω, rubberMode (fun _ : Unit => 1) (fun _ _ : Unit => (1 : ℝ)) ω *
    rubberMode (fun _ : Unit => 1) (fun _ _ : Unit => (1 : ℝ)) ω ∂Measure.dirac ()) = 1 := by
  apply (rubber_mode_moment (Measure.dirac ()) (fun _ : Unit => 1) (by simp)
    (fun _ _ : Unit => (1 : ℝ)) (fun _ _ : Unit => (1 : ℝ)) 1
    (fun _ _ => integrable_const _) (fun e j => by cases e; cases j; simp)).2

/-- A fair coin on `Bool`. -/
private noncomputable def fairCoin : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Two strands with isotropic, uncorrelated random offsets on a fair coin:
`X₀ ≡ 1`, `X₁ = ±1`; the normalized mode `u = (3/5, 4/5)` has second moment `1`. -/
example :
    (∫ ω, rubberMode ![(3 / 5 : ℝ), 4 / 5] (![fun _ : Bool => (1 : ℝ),
        fun ω : Bool => if ω then 1 else -1]) ω *
      rubberMode ![(3 / 5 : ℝ), 4 / 5] (![fun _ : Bool => (1 : ℝ),
        fun ω : Bool => if ω then 1 else -1]) ω ∂fairCoin.toMeasure) = 1 := by
  apply (rubber_mode_moment fairCoin.toMeasure ![(3 / 5 : ℝ), 4 / 5]
    (by simp [Fin.sum_univ_two]; norm_num) _ _ 1
    (fun _ _ => Integrable.of_finite) (fun e f => ?_)).2
  rw [integral_fintype Integrable.of_finite]
  fin_cases e <;> fin_cases f <;>
    simp [Fintype.sum_bool, PMF.toMeasure_apply_singleton, measureReal_def, fairCoin,
      PMF.ofFintype_apply, ENNReal.toReal_inv] <;> norm_num

end Coelestis.SoftMatter
