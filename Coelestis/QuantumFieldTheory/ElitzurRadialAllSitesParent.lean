import Coelestis.QuantumFieldTheory.ElitzurRadialInvariantParent
import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# QF-29 · Every fixed site acts on the same radial Higgs limit

The common noncompact configuration space retains the original angles at all
integer sites, the dressed link array, and the radial array. A fixed finite
window of angles eventually distinguishes the periodic copies of any
specified site. The uniform finite-volume source estimate then tests
invariance on angle windows with all the other coordinates retained.
The two ordered weak limits produce one law invariant at each integer site.
QF-29.14–15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction ContinuousMap

namespace Coelestis.QuantumFieldTheory

/-- The infinite lattice used in the periodic angular lift. -/
abbrev RadialHiggsLatticeSite := Axis → ℤ

/-- All original angles, dressed links, and radial coordinates on a common space. -/
abbrev RadialHiggsAllAnglesSpace (g : GaugeGroup) :=
  (((RadialHiggsLatticeSite → g.image) × (ℕ → g.image)) × (ℕ → ℝ))

/-- The raw angles in the zero-origin lift are attached to actual integer sites. -/
noncomputable def radialHiggsAllAnglesLift {g : GaugeGroup} {l : ℕ+}
    (p : RadialHiggsVolume g l) : RadialHiggsAllAnglesSpace g :=
  ((fun x => angular (p.2 (radialHiggsPeriodicSite l x)), (radialHiggsLift 0 p).1.2.1),
    (radialHiggsLift 0 p).2)

/-- A single infinite lattice rotation changes only the original angle at its site. -/
noncomputable def radialHiggsAllAnglesRotation {g : GaugeGroup} (x : RadialHiggsLatticeSite)
    (a : g.image) (p : RadialHiggsAllAnglesSpace g) : RadialHiggsAllAnglesSpace g :=
  ((fun y => if y = x then a * p.1.1 y else p.1.1 y, p.1.2), p.2)

/-- Restrict the angles to a finite window while retaining all dressed links and radii. -/
def radialHiggsAngleWindow {g : GaugeGroup} (s : Finset RadialHiggsLatticeSite)
    (p : RadialHiggsAllAnglesSpace g) :
    (s → g.image) × ((ℕ → g.image) × (ℕ → ℝ)) :=
  (s.restrict p.1.1, (p.1.2, p.2))

private theorem periodic_pair_eventually_distinct
    (L : ℕ → ℕ+) (hL : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (x y : RadialHiggsLatticeSite) (hxy : y ≠ x) :
    ∀ᶠ n in atTop, radialHiggsPeriodicSite (L n) y ≠ radialHiggsPeriodicSite (L n) x := by
  obtain ⟨i, hi⟩ : ∃ i : Axis, y i ≠ x i := by
    by_contra! h
    exact hxy (funext h)
  filter_upwards [hL.eventually (eventually_gt_atTop (x i - y i).natAbs)] with n hn
  intro hc
  have h : (y i : ZMod ((L n : ℕ+) : ℕ)) = (x i : ZMod ((L n : ℕ+) : ℕ)) := congrFun hc i
  have hd : ((L n : ℕ) : ℤ) ∣ x i - y i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have hnd : (L n : ℕ) ∣ (x i - y i).natAbs := by
    simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr hd)
  have hp : 0 < (x i - y i).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hi.symm)
  exact (not_le_of_gt hn) (Nat.le_of_dvd hp hnd)

private theorem periodic_window_eventually_distinct
    (L : ℕ → ℕ+) (hL : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (x : RadialHiggsLatticeSite) (s : Finset RadialHiggsLatticeSite) :
    ∀ᶠ n in atTop, ∀ y ∈ s, y ≠ x →
      radialHiggsPeriodicSite (L n) y ≠ radialHiggsPeriodicSite (L n) x := by
  apply (Filter.eventually_all_finset s).2
  intro y _
  by_cases hy : y = x
  · exact Eventually.of_forall fun _ hn => False.elim (hn hy)
  · exact (periodic_pair_eventually_distinct L hL x y hy).mono fun _ h _ => h

/-- A torus site rotation agrees with the fixed infinite site rotation
in every fixed angle window once the side lengths diverge. -/
theorem radial_higgs_angle_window_eventually_equivariant {g : GaugeGroup}
    (L : ℕ → ℕ+) (hL : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (x : RadialHiggsLatticeSite) (s : Finset RadialHiggsLatticeSite) :
    ∀ᶠ n in atTop, ∀ (a : g.image) (p : RadialHiggsVolume g (L n)),
      radialHiggsAngleWindow s
        (radialHiggsAllAnglesLift (higgsLocalTransform (radialHiggsPeriodicSite (L n) x) a p)) =
      radialHiggsAngleWindow s (radialHiggsAllAnglesRotation x a (radialHiggsAllAnglesLift p)) := by
  filter_upwards [periodic_window_eventually_distinct L hL x s] with n hn
  intro a p
  let v := radialHiggsPeriodicSite (L n) x
  have hOld := (radial_higgs_lift_intertwines (g := g) v).2.2.1 a p
  apply Prod.ext
  · funext y
    have hAct : angular ((higgsLocalTransform v a p).2 (radialHiggsPeriodicSite (L n) y)) =
        wilsonLocalRotation v a (radialHiggsPeriodicSite (L n) y) *
          angular (p.2 (radialHiggsPeriodicSite (L n) y)) := smul_angular _ _
    change angular ((higgsLocalTransform v a p).2 (radialHiggsPeriodicSite (L n) y)) =
      if (y : RadialHiggsLatticeSite) = x then
        a * angular (p.2 (radialHiggsPeriodicSite (L n) y)) else
          angular (p.2 (radialHiggsPeriodicSite (L n) y))
    rw [hAct]
    by_cases hy : (y : RadialHiggsLatticeSite) = x
    · simp [v, wilsonLocalRotation, hy]
    · have hSep : radialHiggsPeriodicSite (L n) y ≠ v := hn y y.property hy
      simp [wilsonLocalRotation, hy, hSep]
  · have hOther := congrArg (fun q : RadialHiggsLiftSpace g => (q.1.2.1, q.2)) hOld
    exact hOther

private abbrev AngleWindowSpace (g : GaugeGroup) (s : Finset RadialHiggsLatticeSite) :=
  (s → g.image) × ((ℕ → g.image) × (ℕ → ℝ))

private theorem allAnglesLift_measurable {g : GaugeGroup} {l : ℕ+} :
    Measurable (radialHiggsAllAnglesLift (g := g) (l := l)) := by
  have hOld := (radial_higgs_lift_intertwines (g := g) (0 : Site l)).1
  have hA : Measurable (fun p : RadialHiggsVolume g l =>
      fun x => angular (p.2 (radialHiggsPeriodicSite l x))) :=
    measurable_pi_iff.mpr fun x => measurable_angular.comp
      ((measurable_pi_apply (radialHiggsPeriodicSite l x)).comp measurable_snd)
  exact (hA.prodMk (measurable_fst.snd.fst.comp hOld)).prodMk (measurable_snd.comp hOld)

private theorem allAnglesRotation_continuous {g : GaugeGroup} (x : RadialHiggsLatticeSite) (a : g.image) :
    Continuous (radialHiggsAllAnglesRotation x a) := by
  unfold radialHiggsAllAnglesRotation
  refine (Continuous.prodMk ?_ continuous_fst.snd).prodMk continuous_snd
  apply continuous_pi fun y => ?_
  have hc : Continuous (fun p : RadialHiggsAllAnglesSpace g => p.1.1 y) :=
    (continuous_apply y).comp continuous_fst.fst
  by_cases hy : y = x
  · simp only [ite_eq_left hy]
    exact (continuous_const : Continuous (fun _ : RadialHiggsAllAnglesSpace g => a)).mul hc
  · simpa only [ite_eq_right hy] using hc

private theorem angleWindow_continuous {g : GaugeGroup} (s : Finset RadialHiggsLatticeSite) :
    Continuous (radialHiggsAngleWindow (g := g) s) := by
  refine Continuous.prodMk ?_ (continuous_fst.snd.prodMk continuous_snd)
  exact continuous_pi fun y => (continuous_apply (y : RadialHiggsLatticeSite)).comp continuous_fst.fst

private noncomputable def windowRotation {g : GaugeGroup} (s : Finset RadialHiggsLatticeSite)
    (x : RadialHiggsLatticeSite) (a : g.image) (p : (AngleWindowSpace g s)) : (AngleWindowSpace g s) :=
  (fun y => if (y : RadialHiggsLatticeSite) = x then a * p.1 y else p.1 y, p.2)

private theorem windowRotation_continuous {g : GaugeGroup} (s : Finset RadialHiggsLatticeSite)
    (x : RadialHiggsLatticeSite) (a : g.image) : Continuous (windowRotation s x a) := by
  unfold windowRotation
  refine (continuous_pi fun y => ?_).prodMk continuous_snd
  have hc : Continuous (fun p : AngleWindowSpace g s => p.1 y) :=
    (continuous_apply y).comp continuous_fst
  by_cases hy : (y : RadialHiggsLatticeSite) = x
  · simp only [ite_eq_left hy]
    exact (continuous_const : Continuous (fun _ : AngleWindowSpace g s => a)).mul hc
  · simpa only [ite_eq_right hy] using hc

private theorem windowRotation_mul {g : GaugeGroup} (s : Finset RadialHiggsLatticeSite)
    (x : RadialHiggsLatticeSite) (a b : g.image) (p : (AngleWindowSpace g s)) :
    windowRotation s x a (windowRotation s x b p) = windowRotation s x (a * b) p := by
  apply Prod.ext
  · funext y
    by_cases hy : (y : RadialHiggsLatticeSite) = x <;> simp [windowRotation, hy, mul_assoc]
  · rfl

private theorem windowRotation_commutes {g : GaugeGroup} (s : Finset RadialHiggsLatticeSite)
    (x : RadialHiggsLatticeSite) (a : g.image) (p : (RadialHiggsAllAnglesSpace g)) :
    radialHiggsAngleWindow s (radialHiggsAllAnglesRotation x a p) =
      windowRotation s x a (radialHiggsAngleWindow s p) := rfl

private theorem ext_of_angle_windows {g : GaugeGroup} {μ ν : Measure ((RadialHiggsAllAnglesSpace g))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s : Finset RadialHiggsLatticeSite,
      μ.map (radialHiggsAngleWindow s) = ν.map (radialHiggsAngleWindow s)) : μ = ν := by
  let X := RadialHiggsLatticeSite → g.image
  let Y := (ℕ → g.image) × (ℕ → ℝ)
  let e : (RadialHiggsAllAnglesSpace g) ≃ᵐ X × Y := MeasurableEquiv.prodAssoc
  apply e.map_measurableEquiv_injective
  let C := measurableCylinders (fun _ : RadialHiggsLatticeSite => g.image)
  let D := {t : Set Y | MeasurableSet t}
  have hC : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace X) :=
    generateFrom_measurableCylinders
  have hSpan : IsCountablySpanning C :=
    ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _,
      eq_univ_of_forall fun z => mem_iUnion.mpr ⟨0, mem_univ z⟩⟩
  have hMeas : (inferInstance : MeasurableSpace (X × Y)) =
      MeasurableSpace.generateFrom (Set.image2 (· ×ˢ ·) C D) :=
    (generateFrom_eq_prod hC MeasurableSpace.generateFrom_measurableSet hSpan
      isCountablySpanning_measurableSet).symm
  have hPi : IsPiSystem (Set.image2 (· ×ˢ ·) C D) :=
    isPiSystem_measurableCylinders.prod MeasurableSpace.isPiSystem_measurableSet
  apply ext_of_generate_finite _ hMeas hPi
  · rintro _ ⟨source, hsource, t, ht, rfl⟩
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hsource
    have hWindow := congrArg (fun m : Measure ((AngleWindowSpace g s)) => m (S ×ˢ t)) (h s)
    have hSt : MeasurableSet (S ×ˢ t) := hS.prod ht
    have hRect : MeasurableSet (cylinder (α := fun _ : RadialHiggsLatticeSite => g.image) s S ×ˢ t) :=
      (MeasurableSet.cylinder (α := fun _ : RadialHiggsLatticeSite => g.image) s hS).prod ht
    rw [Measure.map_apply (angleWindow_continuous s).measurable hSt,
      Measure.map_apply (angleWindow_continuous s).measurable hSt] at hWindow
    rw [Measure.map_apply e.measurable hRect, Measure.map_apply e.measurable hRect]
    exact hWindow
  · have hWindow := congrArg (fun m : Measure ((AngleWindowSpace g ∅)) => m univ) (h ∅)
    simpa only [Measure.map_apply (angleWindow_continuous ∅).measurable MeasurableSet.univ,
      Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ] using hWindow

private theorem allAnglesGibbs_law {g : GaugeGroup} {l : ℕ+}
    (ν : Measure g.image) [IsProbabilityMeasure ν] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (β h κ lam : ℝ) (hLam : 0 < lam) :
    let law := (radialHiggsGibbs (l := l) ν τ β h κ lam).map radialHiggsAllAnglesLift
    IsProbabilityMeasure law ∧
      ∀ A : (RadialHiggsAllAnglesSpace g) →ᵇ ℝ,
        (∫ x, A x ∂law) = higgsSourcedExpectation (l := l) ν (radialHiggsMeasure ν τ) β h
          (radialHiggsAction κ lam) (fun p => wilsonLinkSource p.1) (A ∘ radialHiggsAllAnglesLift) := by
  have hOld := (radial_higgs_gibbs_pushforward (0 : Site l) ν τ β h κ lam hLam).1
  have hUnderlying :=
    (Measure.isProbabilityMeasure_map_iff (radial_higgs_lift_intertwines (g := g)
      (0 : Site l)).1.aemeasurable).mp hOld
  have hNew :=
    (Measure.isProbabilityMeasure_map_iff (allAnglesLift_measurable (g := g) (l := l)).aemeasurable).mpr hUnderlying
  refine ⟨hNew, fun A => ?_⟩
  rw [integral_map allAnglesLift_measurable.aemeasurable A.continuous.aestronglyMeasurable]
  rw [radialHiggsGibbs, integral_tilted, higgsSourcedExpectation]
  simp_rw [smul_eq_mul, Function.comp_apply, div_eq_mul_inv]
  rw [← integral_mul_const]
  congr 1
  funext p
  ring

/-- On the all-angle periodic lift, every ordered zero-source accumulation
law of the same thermodynamic selections preserves every fixed site rotation. -/
theorem radial_higgs_periodic_all_sites_invariant {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (L : ℕ → ℕ+) (β κ lam h : ℕ → ℝ)
    (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hSource : Tendsto h atTop (𝓝 0)) (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U) :
    ∃ laws : ℕ → ℕ → ProbabilityMeasure (RadialHiggsAllAnglesSpace g),
      (∀ j n, (laws j n : Measure (RadialHiggsAllAnglesSpace g)) =
        (radialHiggsGibbs (l := L n) ν τ (β n) (h j) (κ n) (lam n)).map radialHiggsAllAnglesLift) ∧
      let Acc := fun j (ω : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) =>
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (L (φ n) : ℕ)) atTop atTop ∧
          Tendsto (laws j ∘ φ) atTop (𝓝 ω)
      (∀ j, ∃ ω, Acc j ω) ∧
      ∀ (ω : ℕ → ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (_hω : ∀ j, Acc j (ω j)),
        (∃ (ω₀ : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (ψ : ℕ → ℕ),
          StrictMono ψ ∧ Tendsto (ω ∘ ψ) atTop (𝓝 ω₀)) ∧
        ∀ (ω₀ : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (ψ : ℕ → ℕ), StrictMono ψ →
          Tendsto (ω ∘ ψ) atTop (𝓝 ω₀) →
          ∀ (x : RadialHiggsLatticeSite) (b : g.image),
            MeasurePreserving (radialHiggsAllAnglesRotation x b)
              (ω₀ : Measure (RadialHiggsAllAnglesSpace g)) (ω₀ : Measure (RadialHiggsAllAnglesSpace g)) := by
  let Kraw := (RadialHiggsLatticeSite → g.image) × (ℕ → g.image)
  let : MetricSpace Kraw := TopologicalSpace.metrizableSpaceMetric Kraw
  let Ω := RadialHiggsAllAnglesSpace g
  obtain ⟨H₀, hH₀⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto h hSource)
  let H := Real.toNNReal H₀
  have hH (j : ℕ) : |h j| ≤ H :=
    (hH₀ (h j) ⟨j, rfl⟩).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := radial_higgs_uniform_first_moment ν τ B H K U a ha
  let law (j n : ℕ) : Measure Ω :=
    (radialHiggsGibbs (l := L n) ν τ (β n) (h j) (κ n) (lam n)).map radialHiggsAllAnglesLift
  have hLam' (n : ℕ) : 0 < lam n := ha.trans_le (hLam n).1
  let laws (j n : ℕ) : ProbabilityMeasure Ω :=
    ⟨law j n, (allAnglesGibbs_law (l := L n) ν τ (β n) (h j) (κ n) (lam n) (hLam' n)).1⟩
  have hRad (j n k : ℕ) :
      (∫⁻ z : Ω, ENNReal.ofReal |z.2 k| ∂(laws j n : Measure Ω)) ≤ C := by
    have hOld := (hC (L n) (β n) (h j) (κ n) (lam n) (hBeta n) (hH j) (hKappa n)
      (hLam n).1 (hLam n).2).2 0 k
    have hMold : Measurable (fun z : RadialHiggsLiftSpace g => ENNReal.ofReal |z.2 k|) :=
      ENNReal.measurable_ofReal.comp (((measurable_pi_apply k).comp measurable_snd).abs)
    have hMnew : Measurable (fun z : Ω => ENNReal.ofReal |z.2 k|) :=
      ENNReal.measurable_ofReal.comp (((measurable_pi_apply k).comp measurable_snd).abs)
    rw [lintegral_map hMold (radial_higgs_lift_intertwines (g := g) (0 : Site (L n))).1] at hOld
    change (∫⁻ z : Ω, ENNReal.ofReal |z.2 k| ∂(law j n)) ≤ C
    rw [show law j n = (radialHiggsGibbs (l := L n) ν τ (β n) (h j) (κ n) (lam n)).map
      radialHiggsAllAnglesLift from rfl, lintegral_map hMnew allAnglesLift_measurable]
    exact hOld
  let S := closure (range (fun p : ℕ × ℕ => laws p.1 p.2))
  have hCompact : IsCompact S :=
    elitzur_radial_moment_weak_compact (K := Kraw) (fun p : ℕ × ℕ => laws p.1 p.2)
      (fun _ => C) (fun p k => hRad p.1 p.2 k)
  have hMem (j n : ℕ) : laws j n ∈ S := subset_closure ⟨(j, n), rfl⟩
  refine ⟨laws, fun j n => rfl, ?_, ?_⟩
  · intro j
    obtain ⟨ω, _, φ, hφ, hLim⟩ := hCompact.tendsto_subseq (hMem j)
    exact ⟨ω, φ, hφ, hVolume.comp hφ.tendsto_atTop, hLim⟩
  · intro ω hω
    have hStates (j : ℕ) : ω j ∈ S := by
      obtain ⟨φ, _, _, hφ⟩ := hω j
      exact isClosed_closure.mem_of_tendsto hφ (Eventually.of_forall fun n => hMem j (φ n))
    refine ⟨?_, ?_⟩
    · obtain ⟨ω₀, _, ψ, hψ, hLim⟩ := hCompact.tendsto_subseq hStates
      exact ⟨ω₀, ψ, hψ, hLim⟩
    intro ω₀ ψ hψ hLim x b
    let μ : Measure Ω := ω₀
    let R := radialHiggsAllAnglesRotation (g := g) x b
    have hR : Continuous R := allAnglesRotation_continuous x b
    refine ⟨hR.measurable, ?_⟩
    apply ext_of_angle_windows
    intro s
    let proj : C(Ω, (AngleWindowSpace g s)) := ⟨radialHiggsAngleWindow s, angleWindow_continuous s⟩
    have hProj : Measurable (radialHiggsAngleWindow (g := g) s) := (angleWindow_continuous s).measurable
    rw [Measure.map_map hProj hR.measurable]
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro F
    let Rb : C((AngleWindowSpace g s), (AngleWindowSpace g s)) := ⟨windowRotation s x b, windowRotation_continuous s x b⟩
    let F' := F.compContinuous Rb - F
    let A : Ω →ᵇ ℝ := F'.compContinuous proj
    have hCent (p : (AngleWindowSpace g s)) : (∫ t, F' (windowRotation s x t p) ∂ν) = 0 := by
      let f : C(g.image, (AngleWindowSpace g s)) :=
        ⟨fun t => windowRotation s x t p, by
          apply Continuous.prodMk ?_ continuous_const
          apply continuous_pi fun y => ?_
          by_cases hy : (y : RadialHiggsLatticeSite) = x
          · simp only [ite_eq_left hy]
            exact continuous_id.mul (continuous_const : Continuous (fun _ : g.image => p.1 y))
          · simpa only [windowRotation, ite_eq_right hy] using
              (continuous_const : Continuous (fun _ : g.image => p.1 y))⟩
      have h1 : Integrable (fun t => F (windowRotation s x b (windowRotation s x t p))) ν :=
        BoundedContinuousFunction.integrable ν (F.compContinuous (Rb.comp f))
      have h2 : Integrable (fun t => F (windowRotation s x t p)) ν :=
        BoundedContinuousFunction.integrable ν (F.compContinuous f)
      change (∫ t, F (windowRotation s x b (windowRotation s x t p)) -
        F (windowRotation s x t p) ∂ν) = 0
      rw [integral_sub h1 h2]
      simp only [windowRotation_mul]
      have hEq := integral_mul_left_eq_self (μ := ν) (fun t => F (windowRotation s x t p)) b
      rw [hEq, sub_self]
    have hFinite : ∀ᶠ n in atTop, ∀ j : ℕ,
        |∫ z, A z ∂(laws j n : Measure Ω)| ≤
          (Real.exp (|h j| * (16 * ((g.n + 1 : ℕ) : ℝ))) - 1) * ‖A‖ := by
      filter_upwards [radial_higgs_angle_window_eventually_equivariant (g := g)
        L hVolume x s] with n hn
      intro j
      change |∫ z, A z ∂(law j n)| ≤ _
      rw [(allAnglesGibbs_law (l := L n) ν τ (β n) (h j) (κ n) (lam n) (hLam' n)).2 A]
      apply radial_higgs_elitzur_extensive_source_bound (radialHiggsPeriodicSite (L n) x)
        ν τ (β n) (h j) (κ n) (lam n) (hLam' n) (A ∘ radialHiggsAllAnglesLift) ‖A‖
      · exact A.continuous.measurable.comp allAnglesLift_measurable
      · intro p
        simpa only [Function.comp_apply, Real.norm_eq_abs] using A.norm_coe_le_norm (radialHiggsAllAnglesLift p)
      · intro p
        have heq (t : g.image) : (A ∘ radialHiggsAllAnglesLift)
            (higgsLocalTransform (radialHiggsPeriodicSite (L n) x) t p) =
              F' (windowRotation s x t (proj (radialHiggsAllAnglesLift p))) := by
          change F' (radialHiggsAngleWindow s
            (radialHiggsAllAnglesLift (higgsLocalTransform (radialHiggsPeriodicSite (L n) x) t p))) =
              F' (windowRotation s x t (radialHiggsAngleWindow s (radialHiggsAllAnglesLift p)))
          rw [hn t p, windowRotation_commutes]
        simp_rw [heq]
        exact hCent _
    have hVanishing : Tendsto (fun j => ∫ z, A z ∂(ω j : Measure Ω)) atTop (𝓝 0) := by
      apply haar_gauge_source_limit _ (fun j => |h j| * (16 * ((g.n + 1 : ℕ) : ℝ))) ‖A‖
      · simpa only [abs_zero, zero_mul] using hSource.abs.mul_const (16 * ((g.n + 1 : ℕ) : ℝ))
      intro j
      obtain ⟨φ, hφ, _, hLimj⟩ := hω j
      have hExp := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hLimj A
      apply le_of_tendsto hExp.abs
      exact (hφ.tendsto_atTop.eventually hFinite).mono (fun n hn => hn j)
    have hZero : (∫ z, A z ∂μ) = 0 := by
      have hExp := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hLim A
      exact tendsto_nhds_unique hExp (hVanishing.comp hψ.tendsto_atTop)
    let AF := F.compContinuous (proj.comp (⟨R, hR⟩ : C(Ω, Ω)))
    let BF := F.compContinuous proj
    have hDiff : (∫ z, AF z - BF z ∂μ) = 0 := by
      calc
        _ = ∫ z, A z ∂μ := by congr 1
        _ = 0 := hZero
    have hEq := sub_eq_zero.mp ((integral_sub (BoundedContinuousFunction.integrable μ AF)
      (BoundedContinuousFunction.integrable μ BF)).symm.trans hDiff)
    rw [integral_map (hProj.comp hR.measurable).aemeasurable F.continuous.aestronglyMeasurable,
      integral_map hProj.aemeasurable F.continuous.aestronglyMeasurable]
    exact hEq

end Coelestis.QuantumFieldTheory
