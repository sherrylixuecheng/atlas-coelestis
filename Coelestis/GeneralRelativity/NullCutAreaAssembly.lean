import Coelestis.GeneralRelativity.NullCutAreaEquality
import Coelestis.GeneralRelativity.NullCutNewGenerators
import Coelestis.GeneralRelativity.NullCutChartJacobian
import Coelestis.GeneralRelativity.NullCutClockCoordinates

/-! GR-66 · GR-27 restricted assembly for prescribed null-cut densities.

Human route: Hawking's area-theorem proof uses nonnegative expansion and an
integrated null-cut comparison; see
https://ocw.mit.edu/courses/8-821-string-theory-fall-2008/ea42d2182b4a78c0501b2577a5478572_lecture22.pdf#page=5.
-/

set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal
namespace Coelestis.GeneralRelativity

theorem null_cut_restricted_area_assembly {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (first later : X → ℝ) (new : Y → ℝ)
    (hf : Integrable first μ) (hl : Integrable later μ) (hn : Integrable new ν)
    (hOld : first ≤ᵐ[μ] later) (hNew : 0 ≤ᵐ[ν] new) :
    (∫ x, first x ∂μ) ≤ (∫ x, later x ∂μ) + (∫ y, new y ∂ν) ∧
      ((∫ x, first x ∂μ) = (∫ x, later x ∂μ) + (∫ y, new y ∂ν) ↔
        later =ᵐ[μ] first ∧ new =ᵐ[ν] 0) := by
  constructor
  · have hFirst : (∫ x, first x ∂μ) ≤ ∫ x, later x ∂μ :=
      integral_mono_ae hf hl hOld
    have hNew' : 0 ≤ ∫ y, new y ∂ν := integral_nonneg_of_ae hNew
    exact hFirst.trans (le_add_of_nonneg_right hNew')
  · exact null_cut_area_eq_iff_ae μ ν first later new hf hl hn hOld hNew

/-! If genuinely positive density enters through the new-generator cohort,
the area comparison is strict. -/
theorem null_cut_restricted_area_strict_of_positive_new
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (first later : X → ℝ) (new : Y → ℝ)
    (hf : Integrable first μ) (hl : Integrable later μ) (hn : Integrable new ν)
    (hOld : first ≤ᵐ[μ] later) (hNew : 0 ≤ᵐ[ν] new)
    (hNewPos : 0 < ∫ y, new y ∂ν) :
    (∫ x, first x ∂μ) < (∫ x, later x ∂μ) + (∫ y, new y ∂ν) := by
  have hFirst : (∫ x, first x ∂μ) ≤ ∫ x, later x ∂μ :=
    integral_mono_ae hf hl hOld
  have hNewNonneg : 0 ≤ ∫ y, new y ∂ν := integral_nonneg_of_ae hNew
  linarith

/-! Strict area growth also follows when the transported old cohort has a
strictly positive integrated density increase. -/
theorem null_cut_restricted_area_strict_of_positive_old_growth
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (first later : X → ℝ) (new : Y → ℝ)
    (hf : Integrable first μ) (hl : Integrable later μ) (hn : Integrable new ν)
    (hOld : first ≤ᵐ[μ] later) (hNew : 0 ≤ᵐ[ν] new)
    (hGrowthPos : 0 < ∫ x, (later x - first x) ∂μ) :
    (∫ x, first x ∂μ) < (∫ x, later x ∂μ) + (∫ y, new y ∂ν) := by
  have hFirst : (∫ x, first x ∂μ) ≤ ∫ x, later x ∂μ :=
    integral_mono_ae hf hl hOld
  have hNewNonneg : 0 ≤ ∫ y, new y ∂ν := integral_nonneg_of_ae hNew
  have hDiff : (∫ x, (later x - first x) ∂μ) =
      (∫ x, later x ∂μ) - (∫ x, first x ∂μ) := by
    rw [integral_sub hl hf]
  rw [hDiff] at hGrowthPos
  linarith

theorem null_cut_restricted_area_strict_of_positive_old_or_new
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (first later : X → ℝ) (new : Y → ℝ)
    (hf : Integrable first μ) (hl : Integrable later μ) (hn : Integrable new ν)
    (hOld : first ≤ᵐ[μ] later) (hNew : 0 ≤ᵐ[ν] new)
    (hStrict : 0 < ∫ x, (later x - first x) ∂μ ∨ 0 < ∫ y, new y ∂ν) :
    (∫ x, first x ∂μ) < (∫ x, later x ∂μ) + (∫ y, new y ∂ν) := by
  rcases hStrict with hGrowthPos | hNewPos
  · exact null_cut_restricted_area_strict_of_positive_old_growth μ ν first later new
      hf hl hn hOld hNew hGrowthPos
  · exact null_cut_restricted_area_strict_of_positive_new μ ν first later new
      hf hl hn hOld hNew hNewPos

/-! Parent-level version with a separately measured cohort of generators that
enters the later cut.  This is the geometric bookkeeping step in Hawking's
area comparison; global horizon regularity remains outside the contract. -/
theorem null_cut_area_assembly_with_new_generators
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (old : X → Z) (new : Y → Z)
    (hOld : MeasurableEmbedding old) (hNew : MeasurableEmbedding new)
    (ρ : Z → ℝ) (J θ θ' : X → ℝ → ℝ) (t : X → ℝ) {m : ℝ} (hm : 0 < m)
    (hLater : ∀ x, 0 ≤ t x)
    (hExpansion : ∀ x s, 0 ≤ s → HasDerivAt (θ x) (θ' x s) s)
    (hRaychaudhuri : ∀ x s, 0 ≤ s → θ' x s ≤ -(θ x s ^ 2) / m)
    (hDensity : ∀ x, ContinuousOn (J x) (Icc 0 (t x)))
    (hNonnegative : ∀ x s, s ∈ Ioo 0 (t x) → 0 ≤ J x s)
    (hTransport : ∀ x s, s ∈ Ioo 0 (t x) → HasDerivAt (J x) (θ x s * J x s) s)
    (hFirst : Integrable (fun x => J x 0) μ)
    (hLaterOld : Integrable (fun x => J x (t x)) μ)
    (hOldPullback : ∀ x, ρ (old x) = J x (t x))
    (hLaterNew : Integrable (fun y => ρ (new y)) ν)
    (hNewNonnegative : ∀ y, 0 ≤ ρ (new y)) :
    (∫ x, J x 0 ∂μ) ≤ ∫ z, ρ z ∂(μ.map old + ν.map new) := by
  exact null_cut_area_le_with_new_generators μ ν old new hOld hNew ρ J θ θ' t hm
    hLater hExpansion hRaychaudhuri hDensity hNonnegative hTransport hFirst
    hLaterOld hOldPullback hLaterNew hNewNonnegative


/-- Equality in the assembled cut area forces old density rigidity and zero
new-generator density almost everywhere. -/
theorem null_cut_area_assembly_rigidity
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (old : X → Z) (new : Y → Z)
    (hOld : MeasurableEmbedding old) (hNew : MeasurableEmbedding new)
    (ρ : Z → ℝ) (J θ θ' : X → ℝ → ℝ) (t : X → ℝ) {m : ℝ} (hm : 0 < m)
    (hLater : ∀ x, 0 ≤ t x)
    (hExpansion : ∀ x s, 0 ≤ s → HasDerivAt (θ x) (θ' x s) s)
    (hRaychaudhuri : ∀ x s, 0 ≤ s → θ' x s ≤ -(θ x s ^ 2) / m)
    (hDensity : ∀ x, ContinuousOn (J x) (Icc 0 (t x)))
    (hNonnegative : ∀ x s, s ∈ Ioo 0 (t x) → 0 ≤ J x s)
    (hTransport : ∀ x s, s ∈ Ioo 0 (t x) → HasDerivAt (J x) (θ x s * J x s) s)
    (hFirst : Integrable (fun x => J x 0) μ)
    (hLaterOld : Integrable (fun x => J x (t x)) μ)
    (hOldPullback : ∀ x, ρ (old x) = J x (t x))
    (hLaterNew : Integrable (fun y => ρ (new y)) ν)
    (hNewNonnegative : ∀ y, 0 ≤ ρ (new y))
    (hOldDensity : (fun x => J x 0) ≤ᵐ[μ] fun x => J x (t x))
    (hArea : (∫ x, J x 0 ∂μ) = ∫ z, ρ z ∂(μ.map old + ν.map new)) :
    (fun x => J x (t x)) =ᵐ[μ] (fun x => J x 0) ∧
      (fun y => ρ (new y)) =ᵐ[ν] 0 := by
  have hOldIntegrable : Integrable ρ (μ.map old) := by
    apply hOld.integrable_map_iff.mpr
    rw [show ρ ∘ old = (fun x => J x (t x)) from funext hOldPullback]
    exact hLaterOld
  have hNewIntegrable : Integrable ρ (ν.map new) :=
    hNew.integrable_map_iff.mpr hLaterNew
  have hSplit : (∫ z, ρ z ∂(μ.map old + ν.map new)) =
      (∫ x, J x (t x) ∂μ) + (∫ y, ρ (new y) ∂ν) := by
    rw [integral_add_measure hOldIntegrable hNewIntegrable,
      hOld.integral_map, hNew.integral_map]
    simp_rw [hOldPullback]
  apply (null_cut_area_eq_iff_ae μ ν (fun x => J x 0)
    (fun x => J x (t x)) (fun y => ρ (new y)) hFirst hLaterOld
    hLaterNew hOldDensity (ae_of_all _ hNewNonnegative)).mp
  rw [hSplit] at hArea
  exact hArea

/-! Chart-level parent interface: the actual later-cut measure splits into the
old and new Jacobian contributions, and the transported old cohort obeys the
Raychaudhuri area comparison. -/
theorem null_cut_chart_area_parent_assembly
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [IsAddHaarMeasure μ]
    (old new : V → V) (old' new' : V → V →L[ℝ] V) (A B : Set V)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hOldDiff : ∀ x ∈ A, HasFDerivWithinAt old (old' x) A x)
    (hNewDiff : ∀ x ∈ B, HasFDerivWithinAt new (new' x) B x)
    (hOldInj : InjOn old A) (hNewInj : InjOn new B)
    (hDisjoint : Disjoint (old '' A) (new '' B)) (ρ : V → ℝ≥0∞)
    (J θ θ' : V → ℝ → ℝ) (t : V → ℝ) {m : ℝ} (hm : 0 < m)
    (hLater : ∀ x ∈ A, 0 ≤ t x)
    (hExpansion : ∀ x ∈ A, ∀ s ≥ 0, HasDerivAt (θ x) (θ' x s) s)
    (hRaychaudhuri : ∀ x ∈ A, ∀ s ≥ 0, θ' x s ≤ -(θ x s ^ 2) / m)
    (hDensity : ∀ x ∈ A, ContinuousOn (J x) (Icc 0 (t x)))
    (hNonnegative : ∀ x ∈ A, ∀ s ∈ Ioo 0 (t x), 0 ≤ J x s)
    (hTransport : ∀ x ∈ A, ∀ s ∈ Ioo 0 (t x), HasDerivAt (J x) (θ x s * J x s) s)
    (hPullback : ∀ x ∈ A, ENNReal.ofReal (J x (t x)) =
      ENNReal.ofReal |(old' x).det| * ρ (old x)) :
    ((∫⁻ x in (old '' A ∪ new '' B), ρ x ∂μ) =
        (∫⁻ x in A, ENNReal.ofReal |(old' x).det| * ρ (old x) ∂μ) +
        ∫⁻ x in B, ENNReal.ofReal |(new' x).det| * ρ (new x) ∂μ) ∧
      (∫⁻ x in A, ENNReal.ofReal (J x 0) ∂μ) ≤
        ∫⁻ x in (old '' A ∪ new '' B), ρ x ∂μ := by
  exact ⟨null_cut_chart_area_decomposition μ old new old' new' A B hA hB
      hOldDiff hNewDiff hOldInj hNewInj hDisjoint ρ,
    null_cut_chart_area_monotone μ old new old' new' A B hA hB hOldDiff hNewDiff
      hOldInj hNewInj hDisjoint ρ J θ θ' t hm hLater hExpansion hRaychaudhuri
      hDensity hNonnegative hTransport hPullback⟩



/-! Chart-level strictness bridge: a positive new-generator cohort makes the
later cut area strictly larger once the old-cohort comparison is available. -/
theorem null_cut_chart_area_strict_of_positive_new
    (oldFirst oldLater newCohort total : ENNReal)
    (hDecomp : total = oldLater + newCohort)
    (hMono : oldFirst ≤ oldLater) (hLaterFinite : oldLater ≠ ∞)
    (hNewPos : 0 < newCohort) :
    oldFirst < total := by
  rw [hDecomp]
  exact lt_of_le_of_lt hMono (ENNReal.lt_add_right hLaterFinite (ne_of_gt hNewPos))

/-! The chart parent assembly has strict growth when its new cohort has
positive area and the transported old contribution is finite. -/
theorem null_cut_chart_area_parent_strict_of_positive_new
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [IsAddHaarMeasure μ]
    (old new : V → V) (old' new' : V → V →L[ℝ] V) (A B : Set V)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hOldDiff : ∀ x ∈ A, HasFDerivWithinAt old (old' x) A x)
    (hNewDiff : ∀ x ∈ B, HasFDerivWithinAt new (new' x) B x)
    (hOldInj : InjOn old A) (hNewInj : InjOn new B)
    (hDisjoint : Disjoint (old '' A) (new '' B)) (ρ : V → ℝ≥0∞)
    (J θ θ' : V → ℝ → ℝ) (t : V → ℝ) {m : ℝ} (hm : 0 < m)
    (hLater : ∀ x ∈ A, 0 ≤ t x)
    (hExpansion : ∀ x ∈ A, ∀ s ≥ 0, HasDerivAt (θ x) (θ' x s) s)
    (hRaychaudhuri : ∀ x ∈ A, ∀ s ≥ 0, θ' x s ≤ -(θ x s ^ 2) / m)
    (hDensity : ∀ x ∈ A, ContinuousOn (J x) (Icc 0 (t x)))
    (hNonnegative : ∀ x ∈ A, ∀ s ∈ Ioo 0 (t x), 0 ≤ J x s)
    (hTransport : ∀ x ∈ A, ∀ s ∈ Ioo 0 (t x), HasDerivAt (J x) (θ x s * J x s) s)
    (hPullback : ∀ x ∈ A, ENNReal.ofReal (J x (t x)) =
      ENNReal.ofReal |(old' x).det| * ρ (old x))
    (hOldAreaMono : (∫⁻ x in A, ENNReal.ofReal (J x 0) ∂μ) ≤
      ∫⁻ x in A, ENNReal.ofReal |(old' x).det| * ρ (old x) ∂μ)
    (hOldFinite : (∫⁻ x in A, ENNReal.ofReal |(old' x).det| * ρ (old x) ∂μ) ≠ ∞)
    (hNewPos : 0 < ∫⁻ x in B, ENNReal.ofReal |(new' x).det| * ρ (new x) ∂μ) :
    (∫⁻ x in A, ENNReal.ofReal (J x 0) ∂μ) <
      ∫⁻ x in (old '' A ∪ new '' B), ρ x ∂μ := by
  have hParent := null_cut_chart_area_parent_assembly μ old new old' new' A B
    hA hB hOldDiff hNewDiff hOldInj hNewInj hDisjoint ρ J θ θ' t hm hLater
    hExpansion hRaychaudhuri hDensity hNonnegative hTransport hPullback
  exact null_cut_chart_area_strict_of_positive_new _ _ _ _ hParent.1 hOldAreaMono
    hOldFinite hNewPos

/-! A conditional global bridge for the Hawking route.  The clock supplies the
target hitting time on every generator, while the chart hypotheses supply the
old/new area transport and the strictness of the joined chart.  The geometric
construction of these hypotheses from asymptotic predictability is outside
this interface (Hawking 1971, doi:10.1086/151136). -/
theorem null_cut_global_area_monotone_of_clock_transport
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [IsAddHaarMeasure μ]
    (clock : V × ℝ → ℝ) (hClock : Continuous clock)
    (hStrictClock : ∀ x, StrictMono (fun s => clock (x, s)))
    (B : Set ℝ) (b : B)
    (hCoverage : ∀ x (c : B), ∃ s, clock (x, s) = c)
    (old new : V → V) (old' new' : V → V →L[ℝ] V) (A C : Set V)
    (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hOldDiff : ∀ x ∈ A, HasFDerivWithinAt old (old' x) A x)
    (hNewDiff : ∀ x ∈ C, HasFDerivWithinAt new (new' x) C x)
    (hOldInj : InjOn old A) (hNewInj : InjOn new C)
    (hDisjoint : Disjoint (old '' A) (new '' C)) (ρ : V → ℝ≥0∞)
    (J θ θ' : V → ℝ → ℝ) {m : ℝ} (hm : 0 < m)
    (hLaterAt : ∀ x ∈ A, ∀ s, clock (x, s) = b → 0 ≤ s)
    (hExpansion : ∀ x ∈ A, ∀ s ≥ 0, HasDerivAt (θ x) (θ' x s) s)
    (hRaychaudhuri : ∀ x ∈ A, ∀ s ≥ 0, θ' x s ≤ -(θ x s ^ 2) / m)
    (hDensityAt : ∀ x ∈ A, ∀ s, clock (x, s) = b →
      ContinuousOn (J x) (Icc 0 s))
    (hNonnegative : ∀ x ∈ A, ∀ s ≥ 0, ∀ u ∈ Ioo 0 s, 0 ≤ J x u)
    (hTransport : ∀ x ∈ A, ∀ s, clock (x, s) = b →
      ∀ u ∈ Ioo 0 s, HasDerivAt (J x) (θ x u * J x u) u)
    (hPullbackAt : ∀ x ∈ A, ∀ s, clock (x, s) = b →
      ENNReal.ofReal (J x s) = ENNReal.ofReal |(old' x).det| * ρ (old x)) :
    (∫⁻ x in A, ENNReal.ofReal (J x 0) ∂μ) ≤
      ∫⁻ x in (old '' A ∪ new '' C), ρ x ∂μ := by
  obtain ⟨hit, _hCont, hHit, _hUnique⟩ :=
    null_cut_clock_coordinates clock hClock hStrictClock B hCoverage
  let t : V → ℝ := fun x => hit (x, b)
  have hHitB : ∀ x, clock (x, t x) = b := by
    intro x
    exact hHit (x, b)
  refine (null_cut_chart_area_parent_assembly μ old new old' new' A C hA hC
    hOldDiff hNewDiff hOldInj hNewInj hDisjoint ρ J θ θ' t hm ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
  · intro x hx
    exact hLaterAt x hx (t x) (hHitB x)
  · exact hExpansion
  · exact hRaychaudhuri
  · intro x hx
    exact hDensityAt x hx (t x) (hHitB x)
  · intro x hx s hs
    exact hNonnegative x hx (t x) (hLaterAt x hx (t x) (hHitB x)) s hs
  · intro x hx s hs
    exact hTransport x hx (t x) (hHitB x) s hs
  · intro x hx
    exact hPullbackAt x hx (t x) (hHitB x)

end Coelestis.GeneralRelativity
