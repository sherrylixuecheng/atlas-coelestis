import Coelestis.QuantumFieldTheory.WilsonElitzurExtensiveSource

/-! # QF-93 · Extensive link source on the Wilson lattice: known values and a witness -/

set_option autoImplicit false
open Filter MeasureTheory Topology YangMills
namespace Coelestis.QuantumFieldTheory

variable {g : GaugeGroup} {l : ℕ+}

/-- Known answer: on the trivial configuration every link contributes `Re tr 1 = n + 1`,
so the source is the number of links times the matrix dimension (extensive). -/
example : wilsonLinkSource (fun _ => (1 : g.image) : Configuration g l) =
    (Fintype.card (Site l × Axis) : ℝ) * ((g.n + 1 : ℕ) : ℝ) := by
  simp [wilsonLinkSource]
  ring

/-- Known answer: a gauge transformation by the identity leaves the source unchanged. -/
example (v : Site l) (U : Configuration g l) :
    wilsonLinkSource (wilsonLocalLinks v 1 U) = wilsonLinkSource U := by
  congr 1
  funext e
  simp [wilsonLocalLinks, wilsonLocalRotation]

private theorem one_ne_zero_zmod2' : (1 : ZMod (2 : ℕ+).val) ≠ 0 := by decide

/-- A gauge rotation at the origin multiplies the link leaving the origin along axis 0 on the
left, since its far end lies at another site of the side-2 lattice. -/
private theorem origin_link_rotation (a : g.image) (U : Configuration g 2) :
    wilsonLocalLinks (0 : Site 2) a U ((0 : Site 2), (0 : Axis)) =
      a * U ((0 : Site 2), (0 : Axis)) := by
  simp [wilsonLocalLinks, wilsonLocalRotation]
  apply if_neg
  intro h
  have h1 := (zero_add _).symm.trans h
  have h0 : _ = (0 : ZMod (2 : ℕ+).val) := congrFun h1 0
  have key : (Pi.single (0 : Axis) (1 : ZMod (2 : ℕ+).val) : Site 2) 0 = 1 :=
    Pi.single_eq_same _ _
  have h2 : (Pi.single (0 : Axis) (1 : ZMod (2 : ℕ+).val) : Site 2) 0 = 0 := by
    convert h0 <;> first | rfl | exact Subsingleton.elim _ _
  exact one_ne_zero_zmod2' (key.symm.trans h2)

/-- Bounded continuous link function `cos Re u₀₀`. -/
private noncomputable def linkCos' (u : g.image) : ℝ :=
  Real.cos (((u : UnitaryRepresentation g.n) : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) 0 0).re

private theorem continuous_linkCos' : Continuous (linkCos' (g := g)) :=
  Real.continuous_cos.comp (Complex.continuous_re.comp
    ((continuous_subtypeVal.comp continuous_subtypeVal).matrix_elem 0 0))

/-- The centred observable `cos Re U₀₀(e₀) - ⟨cos Re u₀₀⟩_Haar` on the link `e₀` leaving the
origin: bounded, measurable and of zero Haar average over the gauge orbit at the origin. -/
private theorem centred_observable_hyps (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] :
    Measurable (fun U : Configuration g 2 => linkCos' (U (0, 0)) - ∫ x, linkCos' x ∂ν) ∧
    (∀ U : Configuration g 2,
      |linkCos' (U (0, 0)) - ∫ x, linkCos' x ∂ν| ≤ 1 + |∫ x, linkCos' x ∂ν|) ∧
    (∀ U : Configuration g 2,
      (∫ a, (linkCos' (wilsonLocalLinks (0 : Site 2) a U (0, 0)) - ∫ x, linkCos' x ∂ν) ∂ν) = 0) := by
  set c := ∫ x, linkCos' x ∂ν with hc
  have hCont : Continuous fun U : Configuration g 2 => linkCos' (U (0, 0)) :=
    continuous_linkCos'.comp (continuous_apply _)
  have hInt : ∀ y : g.image, Integrable (fun a : g.image => linkCos' (a * y)) ν := fun y =>
    Integrable.of_bound (continuous_linkCos'.comp (continuous_id.mul_const y)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _)
  refine ⟨(hCont.sub continuous_const).measurable, fun U => ?_, fun U => ?_⟩
  · have hcos : |linkCos' (U (0, 0))| ≤ 1 := Real.abs_cos_le_one _
    rw [abs_le] at hcos ⊢
    constructor <;> linarith [hcos.1, hcos.2, neg_abs_le c, le_abs_self c]
  · simp only [origin_link_rotation]
    rw [integral_sub (hInt _) (integrable_const c), integral_mul_right_eq_self linkCos']
    simp [hc]

/-- Non-vacuity with the extensive source: on the side-2 lattice, the standard source
`h · Σ_ℓ Re tr U_ℓ` with `h = 1` and `β = 1`, together with the centred observable above,
satisfies every hypothesis of the extensive-source bound. -/
example (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] :
    |wilsonSourcedExpectation ν 1 1 (wilsonLinkSource (g := g) (l := 2))
        (fun U => linkCos' (U (0, 0)) - ∫ x, linkCos' x ∂ν)| ≤
      (Real.exp (|(1 : ℝ)| * (16 * ((g.n + 1 : ℕ) : ℝ))) - 1) *
        (1 + |∫ x, linkCos' x ∂ν|) := by
  obtain ⟨hm, hb, havg⟩ := centred_observable_hyps (g := g) ν
  exact wilson_elitzur_extensive_source_bound (0 : Site 2) ν 1 1 _ _ hm hb havg

/-- Non-vacuity of the limit: constant side-2 volume, source strengths `h_n = 1/(n+1)`,
arbitrary couplings. -/
example (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (β : ℕ → ℝ) :
    Tendsto (fun n : ℕ => wilsonSourcedExpectation ν (β n) (1 / ((n : ℝ) + 1))
        (wilsonLinkSource (g := g) (l := 2))
        (fun U => linkCos' (U (0, 0)) - ∫ x, linkCos' x ∂ν)) atTop (𝓝 0) := by
  obtain ⟨hm, hb, havg⟩ := centred_observable_hyps (g := g) ν
  exact wilson_elitzur_extensive_source_limit ν (fun _ => 2) (fun _ => (0 : Site 2)) β
    (fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun _ U => linkCos' (U (0, 0)) - ∫ x, linkCos' x ∂ν)
    _ (fun _ => hm) (fun _ => hb) (fun _ => havg) tendsto_one_div_add_atTop_nhds_zero_nat

end Coelestis.QuantumFieldTheory
