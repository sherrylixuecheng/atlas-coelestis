import Coelestis.QuantumFieldTheory.WilsonElitzurUniform

/-! # QF-29 · Zero source and the zero-coupling normalization -/

open MeasureTheory YangMills
namespace Coelestis.QuantumFieldTheory

variable {g : GaugeGroup} {l : ℕ+}

example (ν : Measure g.image) [IsProbabilityMeasure ν] (S : Configuration g l → ℝ) :
    wilsonSourcedExpectation ν 0 0 S (fun _ => 1) = 1 := by
  simp [wilsonSourcedExpectation]

example (v : Site l) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (β : ℝ) :
    wilsonSourcedExpectation ν β 0 (fun _ : Configuration g l => 1) (fun _ => 0) = 0 := by
  have h := wilson_elitzur_uniform_bound v ν β 0
    (fun _ : Configuration g l => 1) (fun _ => 0) 1 0
    continuous_const continuous_const zero_le_one
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by simp)
  exact abs_eq_zero.mp (le_antisymm (by simpa using h) (abs_nonneg _))

/-! Nondegenerate witness on the periodic lattice of side 2 for an arbitrary gauge group:
the observable `A(U) = cos Re U₀₀(e₀) - ⟨cos Re u₀₀⟩_Haar` and the source `S(U) = cos Re U₀₀(e₀)`
on the link `e₀` leaving the origin along axis 0, with source strength `t = 1` and `β = 1`. -/

private theorem one_ne_zero_zmod2 : (1 : ZMod (2 : ℕ+).val) ≠ 0 := by decide

/-- Known answer: a gauge rotation at the origin multiplies the link leaving the origin on the
left, since its far end lies at another site. -/
private theorem wilsonLocalLinks_origin_link (a : g.image) (U : Configuration g 2) :
    wilsonLocalLinks (0 : Site 2) a U ((0 : Site 2), (0 : Axis)) =
      a * U ((0 : Site 2), (0 : Axis)) := by
  simp [wilsonLocalLinks, wilsonLocalRotation]
  -- Remaining: the far end `0 + e₀` is not the origin. The definitions use the classical
  -- `DecidableEq Axis`, so `Pi.single_eq_same` is applied to the default instance and
  -- transported with `convert` (decidability instances form a subsingleton).
  apply if_neg
  intro h
  -- `simp` does not fire on this `0 + _` (instance path), so use `zero_add` by unification.
  have h1 := (zero_add _).symm.trans h
  have h0 : _ = (0 : ZMod (2 : ℕ+).val) := congrFun h1 0
  have key : (Pi.single (0 : Axis) (1 : ZMod (2 : ℕ+).val) : Site 2) 0 = 1 :=
    Pi.single_eq_same _ _
  have h2 : (Pi.single (0 : Axis) (1 : ZMod (2 : ℕ+).val) : Site 2) 0 = 0 := by
    convert h0 <;> first | rfl | exact Subsingleton.elim _ _
  exact one_ne_zero_zmod2 (key.symm.trans h2)

/-- A bounded continuous class function substitute: `cos Re u₀₀`. -/
private noncomputable def linkCos (u : g.image) : ℝ :=
  Real.cos (((u : UnitaryRepresentation g.n) : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) 0 0).re

private theorem continuous_linkCos : Continuous (linkCos (g := g)) :=
  Real.continuous_cos.comp (Complex.continuous_re.comp
    ((continuous_subtypeVal.comp continuous_subtypeVal).matrix_elem 0 0))

example (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] :
    |wilsonSourcedExpectation ν 1 1 (fun U : Configuration g 2 => linkCos (U (0, 0)))
        (fun U => linkCos (U (0, 0)) - ∫ x, linkCos x ∂ν)| ≤
      (Real.exp (2 * |(1 : ℝ)| * 1) - 1) * (1 + |∫ x, linkCos x ∂ν|) := by
  set c := ∫ x, linkCos x ∂ν with hc
  have hCont : Continuous fun U : Configuration g 2 => linkCos (U (0, 0)) :=
    continuous_linkCos.comp (continuous_apply _)
  have hInt : ∀ y : g.image, Integrable (fun a : g.image => linkCos (a * y)) ν := fun y =>
    Integrable.of_bound (continuous_linkCos.comp (continuous_id.mul_const y)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _)
  refine wilson_elitzur_uniform_bound (0 : Site 2) ν 1 1 _ _ 1 (1 + |c|)
    hCont (hCont.sub continuous_const) zero_le_one
    (fun U => Real.abs_cos_le_one _) (fun U => ?_) (fun U => ?_)
  · show |linkCos (U (0, 0)) - c| ≤ 1 + |c|
    have hcos : |linkCos (U (0, 0))| ≤ 1 := Real.abs_cos_le_one _
    rw [abs_le] at hcos ⊢
    constructor <;> linarith [hcos.1, hcos.2, neg_abs_le c, le_abs_self c]
  · simp only [wilsonLocalLinks_origin_link]
    rw [integral_sub (hInt _) (integrable_const c), integral_mul_right_eq_self linkCos]
    simp [hc]

end Coelestis.QuantumFieldTheory

/-! ## QF-29 · Group-valued Higgs witness and known values of the local transformation -/

set_option autoImplicit false
open MeasureTheory YangMills
namespace Coelestis.QuantumFieldTheory

variable {g : GaugeGroup} {l : ℕ+}

/-- Known answer: at the transformed vertex the matter field is multiplied by `a`. -/
example (v : Site l) (a : g.image) (φ : Site l → g.image) :
    matterLocalRotation v a φ v = a * φ v := by
  simp [matterLocalRotation, wilsonLocalRotation]

/-- Known answer: away from the transformed vertex the matter field is unchanged. -/
example (v w : Site l) (hw : w ≠ v) (a : g.image) (φ : Site l → g.image) :
    matterLocalRotation v a φ w = φ w := by
  simp [matterLocalRotation, wilsonLocalRotation, hw]

/-- Known answer: the normalized expectation of the constant observable 1 is 1. -/
example (ν : Measure g.image) [IsProbabilityMeasure ν]
    (ρ : Measure g.image) [IsProbabilityMeasure ρ]
    (S : Configuration g l × (Site l → g.image) → ℝ) :
    higgsSourcedExpectation ν ρ 0 0 (fun _ => 0) S (fun _ => 1) = 1 := by
  simp [higgsSourcedExpectation]

/-- Non-vacuity: a group-valued Higgs field with Haar single-site measure and the
gauge-invariant hopping action at any coupling `κ` satisfies every hypothesis of the
zero-source theorem. -/
example (v : Site l) (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (β κ : ℝ) :
    higgsSourcedExpectation (l := l) ν ν β 0 (fun p => κ * higgsHopping p) (fun _ => 0)
      (fun _ => 0) = 0 := by
  have hHop : Continuous (higgsHopping : Configuration g l × (Site l → g.image) → ℝ) := by
    unfold higgsHopping
    fun_prop
  exact higgs_elitzur_vanishing v ν ν (fun a => measurePreserving_mul_left ν a) β
    (fun p => κ * higgsHopping p) (fun _ => 0)
    (|κ| * ((Fintype.card (Site l × Axis) : ℝ) * ((g.n + 1 : ℕ) : ℝ))) 0
    (hHop.measurable.const_mul κ) measurable_const
    (fun w a p => by simp only [higgs_hopping_invariant])
    (fun p => by
      show |κ * higgsHopping p| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (higgs_hopping_bound p) (abs_nonneg κ))
    (fun _ => by simp) (fun _ => by simp)

end Coelestis.QuantumFieldTheory
