import Coelestis.QuantumFieldTheory.ElitzurInfiniteVolume

/-! # QF-29 · Infinite-volume Elitzur theorem: a known answer and witnesses -/

set_option autoImplicit false
open Filter MeasureTheory Topology YangMills
namespace Coelestis.QuantumFieldTheory

/-- Known answer for the order-of-limits lemma: finite-volume values `E n h = h + h/(n+1)`
are bounded by `2|h|`, their volume limit is `ω h = h`, and the lemma returns `|h| ≤ 2|h|`
and `h → 0`. -/
example : (∀ h : ℝ, |h| ≤ 2 * |h|) ∧ Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0) := by
  refine elitzur_order_of_limits (fun n h => h + h / ((n : ℝ) + 1)) (fun h => 2 * |h|)
    (fun h => h) (fun n h => ?_) ?_ (fun h => ⟨id, strictMono_id, ?_⟩)
  · have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hq : |h / ((n : ℝ) + 1)| ≤ |h| := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1)]
      exact div_le_self (abs_nonneg h) hn
    calc |h + h / ((n : ℝ) + 1)| ≤ |h| + |h / ((n : ℝ) + 1)| := abs_add_le _ _
      _ ≤ 2 * |h| := by linarith
  · have h := (continuous_abs.tendsto (0 : ℝ)).const_mul (2 : ℝ)
    rw [abs_zero, mul_zero] at h
    exact h
  · have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul h
    rw [mul_zero] at h1
    have h2 := (tendsto_const_nhds (x := h)).add h1
    rw [add_zero] at h2
    refine h2.congr (fun n => ?_)
    simp [div_eq_mul_inv]

variable {g : GaugeGroup}

private theorem one_ne_zero_zmod2'' : (1 : ZMod (2 : ℕ+).val) ≠ 0 := by decide

/-- A gauge rotation at the origin multiplies the link leaving the origin along axis 0 on the
left (side-2 lattice). -/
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

/-- The centred observable `cos Re U₀₀(e₀) - ⟨cos Re u₀₀⟩_Haar` on the link leaving the origin
is measurable, bounded and gauge variant at the origin. -/
private theorem centred_observable_hyps' (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] :
    Measurable (fun U : Configuration g 2 => linkCos'' (U (0, 0)) - ∫ x, linkCos'' x ∂ν) ∧
    (∀ U : Configuration g 2,
      |linkCos'' (U (0, 0)) - ∫ x, linkCos'' x ∂ν| ≤ 1 + |∫ x, linkCos'' x ∂ν|) ∧
    (∀ U : Configuration g 2,
      (∫ a, (linkCos'' (wilsonLocalLinks (0 : Site 2) a U (0, 0)) -
        ∫ x, linkCos'' x ∂ν) ∂ν) = 0) := by
  set c := ∫ x, linkCos'' x ∂ν with hc
  have hCont : Continuous fun U : Configuration g 2 => linkCos'' (U (0, 0)) :=
    continuous_linkCos''.comp (continuous_apply _)
  have hInt : ∀ y : g.image, Integrable (fun a : g.image => linkCos'' (a * y)) ν := fun y =>
    Integrable.of_bound (continuous_linkCos''.comp (continuous_id.mul_const y)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _)
  refine ⟨(hCont.sub continuous_const).measurable, fun U => ?_, fun U => ?_⟩
  · have hcos : |linkCos'' (U (0, 0))| ≤ 1 := Real.abs_cos_le_one _
    rw [abs_le] at hcos ⊢
    constructor <;> linarith [hcos.1, hcos.2, neg_abs_le c, le_abs_self c]
  · simp only [origin_link_rotation']
    rw [integral_sub (hInt _) (integrable_const c), integral_mul_right_eq_self linkCos'']
    simp [hc]

/-- Non-vacuity of the Wilson form: the side-2 lattice in every term of the volume sequence,
the centred link observable at the origin and any coupling `β`. All hypotheses hold, so an
infinite-volume value exists at `h = 1` and the zero-source limit holds for every choice. -/
example (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (β : ℝ) :
    ∃ (a : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun _ : ℕ => wilsonSourcedExpectation ν β 1 (wilsonLinkSource (g := g) (l := 2))
        (fun U => linkCos'' (U (0, 0)) - ∫ x, linkCos'' x ∂ν)) atTop (𝓝 a) := by
  obtain ⟨hm, hb, havg⟩ := centred_observable_hyps' (g := g) ν
  exact (wilson_elitzur_infinite_volume ν (fun _ => 2) (fun _ => (0 : Site 2)) β
    (fun _ U => linkCos'' (U (0, 0)) - ∫ x, linkCos'' x ∂ν) _
    (fun _ => hm) (fun _ => hb) (fun _ => havg)).1 1

/-- Non-vacuity of the matter form with growing volumes `L n = n + 1`: a group-valued Higgs
field with Haar single-site measure, the gauge-invariant hopping action at coupling `κ`
(bounded on each volume by a bound that grows with the volume), the source `0` and the
observable `0`. All hypotheses hold together, so the infinite-volume value exists at `h = 1`. -/
example (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (β κ : ℝ) :
    ∃ (a : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => higgsSourcedExpectation (l := Nat.succPNat (φ k)) ν ν β 1
        (fun p => κ * higgsHopping p) (fun _ => 0) (fun _ => 0)) atTop (𝓝 a) := by
  have hHop : ∀ l : ℕ+,
      Continuous (higgsHopping : Configuration g l × (Site l → g.image) → ℝ) := fun l => by
    unfold higgsHopping
    fun_prop
  exact (higgs_elitzur_infinite_volume ν ν (fun a => measurePreserving_mul_left ν a)
    (fun n => Nat.succPNat n) (fun _ => 0) β
    (fun _ p => κ * higgsHopping p) (fun _ _ => 0) (fun _ _ => 0)
    (fun n => |κ| * ((Fintype.card (Site (Nat.succPNat n) × Axis) : ℝ) *
      ((g.n + 1 : ℕ) : ℝ))) 0 0
    (fun n => (hHop _).measurable.const_mul κ) (fun _ => measurable_const)
    (fun _ => measurable_const)
    (fun n w a p => by simp only [higgs_hopping_invariant])
    (fun n p => by
      show |κ * higgsHopping p| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (higgs_hopping_bound p) (abs_nonneg κ))
    le_rfl (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)).1 1

end Coelestis.QuantumFieldTheory
