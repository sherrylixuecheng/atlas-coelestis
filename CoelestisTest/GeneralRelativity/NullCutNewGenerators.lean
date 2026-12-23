import Coelestis.GeneralRelativity.NullCutNewGenerators
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! GR-27 supplement checks. One old generator (label `Unit`) with the
nonstationary Raychaudhuri equality profile `J(s) = (1 + s)²`,
`θ(s) = 2/(1 + s)`, `m = 2`, reaching its later cut at `t = 1`, plus one new
generator of area 1. The later cut lives on `Bool` (`false` old, `true` new).
All hypotheses hold; the first cut has area 1 and the later cut area
`4 + 1 = 5`. -/

set_option autoImplicit false

open Set MeasureTheory

namespace Coelestis.GeneralRelativity.NullCutNewGeneratorsTest

noncomputable def cutJ (_ : Unit) (s : ℝ) : ℝ := (1 + s) ^ 2
noncomputable def cutθ (_ : Unit) (s : ℝ) : ℝ := 2 / (1 + s)
noncomputable def cutθ' (_ : Unit) (s : ℝ) : ℝ := -(2 / (1 + s) ^ 2)
/-- Later-cut area density: 4 on the transported old generator, 1 on the new one. -/
noncomputable def cutρ (b : Bool) : ℝ := if b then 1 else 4

theorem embedding_const (b : Bool) : MeasurableEmbedding (fun _ : Unit => b) :=
  ⟨fun x y _ => Subsingleton.elim x y, measurable_const, fun _ _ => MeasurableSet.of_discrete⟩

theorem cut_expansion (x : Unit) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (cutθ x) (cutθ' x s) s := by
  have hDenom : (1 + s : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < 1 + s).ne'
  refine ((hasDerivAt_const s (2 : ℝ)).fun_div ((hasDerivAt_id s).const_add 1)
    hDenom).congr_deriv ?_
  simp only [cutθ', id_eq]
  ring

theorem cut_raychaudhuri (x : Unit) (s : ℝ) (_hs : 0 ≤ s) :
    cutθ' x s ≤ -(cutθ x s ^ 2) / 2 := by
  apply le_of_eq
  simp only [cutθ, cutθ']
  rw [div_pow]
  ring

theorem cut_transport (x : Unit) (s : ℝ) (hs : s ∈ Ioo 0 ((fun _ : Unit => (1 : ℝ)) x)) :
    HasDerivAt (cutJ x) (cutθ x s * cutJ x s) s := by
  have hDenom : (1 + s : ℝ) ≠ 0 := (by linarith [hs.1] : (0 : ℝ) < 1 + s).ne'
  have key : cutθ x s * cutJ x s = 2 * (1 + s) := by
    simp only [cutθ, cutJ]
    rw [div_mul_eq_mul_div, div_eq_iff hDenom]
    ring
  rw [key]
  refine ((hasDerivAt_pow 2 (1 + s)).comp s ((hasDerivAt_id s).const_add 1)).congr_deriv ?_
  norm_num

/-- Witness: every hypothesis holds, with a nonempty new cohort. -/
example : (∫ x, cutJ x 0 ∂(Measure.dirac ())) ≤
    ∫ z, cutρ z ∂((Measure.dirac ()).map (fun _ : Unit => false) +
      (Measure.dirac ()).map (fun _ : Unit => true)) :=
  null_cut_area_le_with_new_generators (Measure.dirac ()) (Measure.dirac ())
    (fun _ => false) (fun _ => true) (embedding_const false) (embedding_const true)
    cutρ cutJ cutθ cutθ' (fun _ => 1) (m := 2) (by norm_num) (fun _ => by norm_num)
    cut_expansion cut_raychaudhuri
    (fun _ => (by fun_prop : Continuous fun s : ℝ => (1 + s) ^ 2).continuousOn)
    (fun _ s _ => sq_nonneg (1 + s)) cut_transport
    Integrable.of_finite Integrable.of_finite
    (fun _ => by norm_num [cutρ, cutJ]) Integrable.of_finite
    (fun _ => by norm_num [cutρ])

/-- Known answer: the first cut has area 1. -/
example : (∫ x, cutJ x 0 ∂(Measure.dirac ())) = 1 := by
  rw [integral_dirac]
  norm_num [cutJ]

/-- Known answer: the later cut has area `4 + 1 = 5`. -/
example : ∫ z, cutρ z ∂((Measure.dirac ()).map (fun _ : Unit => false) +
    (Measure.dirac ()).map (fun _ : Unit => true)) = 5 := by
  rw [Measure.map_dirac' (measurable_const : Measurable fun _ : Unit => false),
    Measure.map_dirac' (measurable_const : Measurable fun _ : Unit => true),
    integral_add_measure (Integrable.of_finite (μ := Measure.dirac false) (f := cutρ))
      (Integrable.of_finite (μ := Measure.dirac true) (f := cutρ)),
    integral_dirac, integral_dirac]
  norm_num [cutρ]

end Coelestis.GeneralRelativity.NullCutNewGeneratorsTest
