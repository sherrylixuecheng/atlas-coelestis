import Coelestis.QuantumFieldTheory.HiggsElitzurExtensiveSource

/-!
# Tests for QF-29 · Elitzur bound with matter fields and an extensive source

1. **Known answer**: at zero source the volume-uniform bound is `0`, so the theorem forces the
   gauge-variant expectation to vanish.
2. **Known answer**: the identity gauge transformation leaves the link source unchanged.
3. **The hypotheses hold together**: on the side-2 lattice, a group-valued unit Higgs field with
   Haar single-site measure and the gauge-invariant hopping action `κ · Σ Re tr (φ_x⁻¹ U φ_{x+μ})`,
   the extensive source `h · Σ_ℓ Re tr U_ℓ` with `h = 1`, and the centred link observable
   `cos Re U₀₀(e₀) - ⟨cos Re u₀₀⟩_Haar` satisfy every hypothesis of the bound.
4. **The limit applies** along `h_n = 1/(n+1)` with the same matter model.
-/

set_option autoImplicit false
open Filter MeasureTheory Topology YangMills
namespace Coelestis.QuantumFieldTheory.HiggsElitzurExtensiveSourceTest

open Coelestis.QuantumFieldTheory

variable {g : GaugeGroup} {l : ℕ+}

/-- Test 1: the bound vanishes at zero source. -/
example (M : ℝ) : (Real.exp (|(0 : ℝ)| * (16 * ((g.n + 1 : ℕ) : ℝ))) - 1) * M = 0 := by
  simp

/-- Test 2: the identity transformation leaves the link source unchanged. -/
example (v : Site l) (p : Configuration g l × (Site l → g.image)) :
    wilsonLinkSource (higgsLocalTransform v 1 p).1 = wilsonLinkSource p.1 := by
  congr 1
  funext e
  simp [higgsLocalTransform, wilsonLocalLinks, wilsonLocalRotation]

private theorem one_ne_zero_zmod2'' : (1 : ZMod (2 : ℕ+).val) ≠ 0 := by decide

/-- A gauge rotation at the origin multiplies the link leaving the origin along axis 0 on the
left, since its far end lies at another site of the side-2 lattice. -/
private theorem origin_link_rotation' (a : g.image) (U : Configuration g 2) :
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
  exact one_ne_zero_zmod2'' (key.symm.trans h2)

/-- Bounded continuous link function `cos Re u₀₀`. -/
private noncomputable def linkCos'' (u : g.image) : ℝ :=
  Real.cos (((u : UnitaryRepresentation g.n) : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) 0 0).re

private theorem continuous_linkCos'' : Continuous (linkCos'' (g := g)) :=
  Real.continuous_cos.comp (Complex.continuous_re.comp
    ((continuous_subtypeVal.comp continuous_subtypeVal).matrix_elem 0 0))

/-- The centred link observable on configurations with matter: measurable, bounded, and of zero
Haar average over the joint gauge orbit at the origin. -/
private theorem centred_matter_observable_hyps (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] :
    Measurable (fun p : Configuration g 2 × (Site 2 → g.image) =>
        linkCos'' (p.1 (0, 0)) - ∫ x, linkCos'' x ∂ν) ∧
    (∀ p : Configuration g 2 × (Site 2 → g.image),
      |linkCos'' (p.1 (0, 0)) - ∫ x, linkCos'' x ∂ν| ≤ 1 + |∫ x, linkCos'' x ∂ν|) ∧
    (∀ p : Configuration g 2 × (Site 2 → g.image),
      (∫ a, (linkCos'' ((higgsLocalTransform (0 : Site 2) a p).1 (0, 0)) -
        ∫ x, linkCos'' x ∂ν) ∂ν) = 0) := by
  set c := ∫ x, linkCos'' x ∂ν with hc
  have hCont : Continuous fun p : Configuration g 2 × (Site 2 → g.image) =>
      linkCos'' (p.1 (0, 0)) :=
    continuous_linkCos''.comp ((continuous_apply _).comp continuous_fst)
  have hInt : ∀ y : g.image, Integrable (fun a : g.image => linkCos'' (a * y)) ν := fun y =>
    Integrable.of_bound
      (continuous_linkCos''.comp (continuous_id.mul_const y)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _)
  refine ⟨(hCont.sub continuous_const).measurable, fun p => ?_, fun p => ?_⟩
  · have hcos : |linkCos'' (p.1 (0, 0))| ≤ 1 := Real.abs_cos_le_one _
    rw [abs_le] at hcos ⊢
    constructor <;> linarith [hcos.1, hcos.2, neg_abs_le c, le_abs_self c]
  · have hfst : ∀ a : g.image, (higgsLocalTransform (0 : Site 2) a p).1 (0, 0) =
        a * p.1 (0, 0) := fun a => origin_link_rotation' a p.1
    simp only [hfst]
    rw [integral_sub (hInt _) (integrable_const c), integral_mul_right_eq_self linkCos'']
    simp [hc]

/-- The hopping action is continuous. -/
private theorem continuous_higgsHopping' :
    Continuous (higgsHopping : Configuration g 2 × (Site 2 → g.image) → ℝ) := by
  unfold higgsHopping
  fun_prop

/-- The hopping action at coupling `κ` is bounded on the side-2 lattice. -/
private theorem hopping_bound' (κ : ℝ) (p : Configuration g 2 × (Site 2 → g.image)) :
    |(fun p => κ * higgsHopping p) p| ≤
      |κ| * ((Fintype.card (Site 2 × Axis) : ℝ) * ((g.n + 1 : ℕ) : ℝ)) := by
  show |κ * higgsHopping p| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (higgs_hopping_bound p) (abs_nonneg κ)

/-- Test 3: the group-valued Higgs model with the extensive link source satisfies every
hypothesis of the volume-uniform bound. -/
example (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (β κ : ℝ) :
    |higgsSourcedExpectation (l := 2) ν ν β 1 (fun p => κ * higgsHopping p)
        (fun p => wilsonLinkSource p.1)
        (fun p => linkCos'' (p.1 (0, 0)) - ∫ x, linkCos'' x ∂ν)| ≤
      (Real.exp (|(1 : ℝ)| * (16 * ((g.n + 1 : ℕ) : ℝ))) - 1) *
        (1 + |∫ x, linkCos'' x ∂ν|) := by
  obtain ⟨hm, hb, havg⟩ := centred_matter_observable_hyps (g := g) ν
  exact higgs_elitzur_extensive_source_bound (0 : Site 2) ν ν
    (fun a => measurePreserving_mul_left ν a) β 1 (fun p => κ * higgsHopping p) _ _ _
    (continuous_higgsHopping'.measurable.const_mul κ) hm
    (fun w a p => by simp only [higgs_hopping_invariant]) (hopping_bound' κ) hb havg

/-- Test 4: the zero-source limit along `h_n = 1/(n+1)` for the same matter model. -/
example (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (β : ℕ → ℝ) (κ : ℝ) :
    Tendsto (fun n : ℕ => higgsSourcedExpectation (l := 2) ν ν (β n) (1 / ((n : ℝ) + 1))
        (fun p => κ * higgsHopping p) (fun p => wilsonLinkSource p.1)
        (fun p => linkCos'' (p.1 (0, 0)) - ∫ x, linkCos'' x ∂ν)) atTop (𝓝 0) := by
  obtain ⟨hm, hb, havg⟩ := centred_matter_observable_hyps (g := g) ν
  exact higgs_elitzur_extensive_source_limit ν ν (fun a => measurePreserving_mul_left ν a)
    (fun _ => 2) (fun _ => (0 : Site 2)) β (fun n : ℕ => 1 / ((n : ℝ) + 1))
    (fun _ p => κ * higgsHopping p) (fun _ p => linkCos'' (p.1 (0, 0)) - ∫ x, linkCos'' x ∂ν)
    (fun _ => |κ| * ((Fintype.card (Site 2 × Axis) : ℝ) * ((g.n + 1 : ℕ) : ℝ))) _
    (fun _ => continuous_higgsHopping'.measurable.const_mul κ) (fun _ => hm)
    (fun _ w a p => by simp only [higgs_hopping_invariant]) (fun _ => hopping_bound' κ)
    (fun _ => hb) (fun _ => havg) tendsto_one_div_add_atTop_nhds_zero_nat

end Coelestis.QuantumFieldTheory.HiggsElitzurExtensiveSourceTest
