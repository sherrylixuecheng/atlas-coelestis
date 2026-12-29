import Coelestis.QuantumFieldTheory.ElitzurThermodynamicParent
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Logic.Encodable.Pi

/-!
# QF-29 · Periodically extended radial Higgs configuration laws

A marked torus site supplies one retained gauge phase. Links are expressed
relative to both endpoint matter phases, and the angles at all other sites
are retained. These coordinates and the radii extend periodically to integer
lattice sites; the marked phase is retained separately, so the finite
configuration can be recovered. Rotating the marked site then acts by left
multiplication on just the retained phase.

The finite-volume probability is the exponential tilt of the Wilson and
radial matter product prior. Its pushforward to the common configuration
space has the finite Gibbs integrals required by the thermodynamic argument.
Uniform first moments yield the ordered source-removal result; a bounded
radial prior gives one sufficient moment estimate at arbitrary hopping.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction

namespace Coelestis.QuantumFieldTheory

abbrev RadialHiggsVolume (g : GaugeGroup) (l : ℕ+) :=
  Configuration g l × (Site l → RadialHiggsValue g)

abbrev RadialHiggsLiftCompact (g : GaugeGroup) :=
  g.image × ((ℕ → g.image) × (ℕ → g.image))

abbrev RadialHiggsLiftSpace (g : GaugeGroup) :=
  RadialHiggsLiftCompact g × (ℕ → ℝ)

/-- The integer lattice projects periodically onto the finite torus. -/
def radialHiggsPeriodicSite (l : ℕ+) (x : Axis → ℤ) : Site l := fun a => (x a : ZMod l.val)

/-- The two compact arrays store dressed links and the angles off the marked site.
Natural coordinates encode all integer sites and links. Undecodable indices read
the origin and the origin link. -/
noncomputable def radialHiggsLift {g : GaugeGroup} {l : ℕ+} (v : Site l)
    (p : RadialHiggsVolume g l) : RadialHiggsLiftSpace g :=
  let x := fun n => radialHiggsPeriodicSite l ((Encodable.decode (α := Axis → ℤ) n).getD 0)
  let e := fun n => (Encodable.decode (α := (Axis → ℤ) × Axis) n).getD (0, 0)
  let d := fun n => (radialHiggsPeriodicSite l (e n).1, (e n).2)
  ((angular (p.2 v),
    (fun n => (angular (p.2 (d n).1))⁻¹ * p.1 (d n) *
      angular (p.2 ((d n).1 + Pi.single (d n).2 1)),
    fun n => if x n = v then 1 else angular (p.2 (x n)))),
    fun n => radius (p.2 (x n)))

/-- Local gauge rotation in the periodic lift's retained-phase coordinates. -/
def radialHiggsLiftRotation {g : GaugeGroup} (a : g.image)
    (p : RadialHiggsLiftSpace g) : RadialHiggsLiftSpace g :=
  ((a * p.1.1, p.1.2), p.2)

private theorem radialHiggsPeriodicSite_surjective (l : ℕ+) :
    Function.Surjective (radialHiggsPeriodicSite l) := by
  intro x
  refine ⟨fun a => ((x a).val : ℤ), ?_⟩
  funext a
  dsimp [radialHiggsPeriodicSite]
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem radialHiggsLocalTransform_measurable {g : GaugeGroup} {l : ℕ+}
    (v : Site l) (a : g.image) :
    Measurable (higgsLocalTransform (X := RadialHiggsValue g) v a) := by
  apply measurable_fun_prod.mpr
  constructor
  · apply measurable_pi_iff.mpr
    intro e
    exact (measurable_const.mul ((measurable_pi_apply e).comp measurable_fst)).mul measurable_const
  · apply measurable_pi_iff.mpr
    intro x
    exact measurable_const.fun_smul ((measurable_pi_apply x).comp measurable_snd)

/-- The periodic coordinate lift is measurable and injective, and intertwines the
local action on configurations and on pushed-forward measures. -/
theorem radial_higgs_lift_intertwines {g : GaugeGroup} {l : ℕ+} (v : Site l) :
    Measurable (radialHiggsLift (g := g) v) ∧ Function.Injective (radialHiggsLift (g := g) v) ∧
    (∀ (a : g.image) (p : RadialHiggsVolume g l), radialHiggsLift v (higgsLocalTransform v a p) =
      radialHiggsLiftRotation a (radialHiggsLift v p)) ∧
    ∀ a (μ : Measure (RadialHiggsVolume g l)),
      (μ.map (higgsLocalTransform v a)).map (radialHiggsLift v) =
        (μ.map (radialHiggsLift v)).map (radialHiggsLiftRotation a) := by
  let V := RadialHiggsVolume g l
  have hAngle (x : Site l) : Measurable (fun p : V => angular (p.2 x)) :=
    measurable_angular.comp ((measurable_pi_apply x).comp measurable_snd)
  have hMeas : Measurable (radialHiggsLift (g := g) v) := by
    unfold radialHiggsLift
    refine ((hAngle v).prodMk ((measurable_pi_iff.mpr fun n => ?_).prodMk
      (measurable_pi_iff.mpr fun n => ?_))).prodMk (measurable_pi_iff.mpr fun n => ?_)
    · exact ((hAngle _).inv.mul ((measurable_pi_apply _).comp measurable_fst)).mul (hAngle _)
    · split
      · exact measurable_const
      · exact hAngle _
    · exact measurable_radius.comp ((measurable_pi_apply _).comp measurable_snd)
  have hInjective : Function.Injective (radialHiggsLift (g := g) v) := by
    intro p q hpq
    have hAng (x : Site l) : angular (p.2 x) = angular (q.2 x) := by
      by_cases hx : x = v
      · subst x
        exact congrArg (fun y : RadialHiggsLiftSpace g => y.1.1) hpq
      · obtain ⟨X, rfl⟩ := radialHiggsPeriodicSite_surjective l x
        have hEval := congrArg (fun y : RadialHiggsLiftSpace g => y.1.2.2 (Encodable.encode X)) hpq
        simpa [radialHiggsLift, Encodable.encodek, hx] using hEval
    have hRad (x : Site l) : radius (p.2 x) = radius (q.2 x) := by
      obtain ⟨X, rfl⟩ := radialHiggsPeriodicSite_surjective l x
      have hEval := congrArg (fun y : RadialHiggsLiftSpace g => y.2 (Encodable.encode X)) hpq
      simpa [radialHiggsLift, Encodable.encodek] using hEval
    apply Prod.ext
    · funext e
      obtain ⟨x, a⟩ := e
      obtain ⟨X, rfl⟩ := radialHiggsPeriodicSite_surjective l x
      have hEval := congrArg
        (fun y : RadialHiggsLiftSpace g => y.1.2.1 (Encodable.encode (X, a))) hpq
      have hDressed :
          (angular (p.2 (radialHiggsPeriodicSite l X)))⁻¹ * p.1 (radialHiggsPeriodicSite l X, a) *
              angular (p.2 (radialHiggsPeriodicSite l X + Pi.single a 1)) =
          (angular (p.2 (radialHiggsPeriodicSite l X)))⁻¹ * q.1 (radialHiggsPeriodicSite l X, a) *
              angular (p.2 (radialHiggsPeriodicSite l X + Pi.single a 1)) := by
        simpa [radialHiggsLift, Encodable.encodek, ← hAng] using hEval
      exact mul_left_cancel (mul_right_cancel hDressed)
    · funext x
      exact Prod.ext (hAng x) (hRad x)
  have hComm (a : g.image) (p : V) :
      radialHiggsLift v (higgsLocalTransform v a p) =
        radialHiggsLiftRotation a (radialHiggsLift v p) := by
    have hAct (x : Site l) : angular ((higgsLocalTransform v a p).2 x) =
        wilsonLocalRotation v a x * angular (p.2 x) :=
      smul_angular _ _
    apply Prod.ext
    · apply Prod.ext
      · change angular ((higgsLocalTransform v a p).2 v) = a * angular (p.2 v)
        simpa [wilsonLocalRotation] using hAct v
      · apply Prod.ext
        · funext n
          dsimp only [radialHiggsLift, radialHiggsLiftRotation]
          have hLink (e : Site l × Axis) :
              (higgsLocalTransform v a p).1 e = wilsonLocalLinks v a p.1 e := rfl
          simp only [hAct, hLink, wilsonLocalLinks]
          group
        · funext n
          dsimp only [radialHiggsLift, radialHiggsLiftRotation]
          rw [hAct]
          split
          · rfl
          · simp [wilsonLocalRotation, *]
    · funext n
      let x := radialHiggsPeriodicSite l ((Encodable.decode (α := Axis → ℤ) n).getD 0)
      exact smul_radius (wilsonLocalRotation v a x) (p.2 x)
  refine ⟨hMeas, hInjective, hComm, fun a μ => ?_⟩
  have hRot : Measurable (radialHiggsLiftRotation (g := g) a) :=
    ((measurable_const.mul measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd
  rw [Measure.map_map hMeas (radialHiggsLocalTransform_measurable v a), Measure.map_map hRot hMeas]
  congr 1
  exact funext (hComm a)

/-- The finite-volume radial Higgs Gibbs measure with the extensive link source. -/
noncomputable def radialHiggsGibbs {g : GaugeGroup} {l : ℕ+}
    (ν : Measure g.image) (τ : Measure ℝ) (β h κ lam : ℝ) : Measure (RadialHiggsVolume g l) :=
  (higgsMatterMeasure ν (radialHiggsMeasure ν τ)).tilted
    (fun p => -β * wilsonEnergy p.1 + radialHiggsAction κ lam p + h * wilsonLinkSource p.1)

private theorem radial_higgs_gibbs_isProbability {g : GaugeGroup} {l : ℕ+}
    (ν : Measure g.image) [IsProbabilityMeasure ν] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (β h κ lam : ℝ) (hLam : 0 < lam) :
    IsProbabilityMeasure (radialHiggsGibbs (l := l) ν τ β h κ lam) := by
  letI : IsProbabilityMeasure (prior g l ν) := inferInstance
  have hPrior : IsProbabilityMeasure (higgsMatterMeasure (l := l) ν (radialHiggsMeasure ν τ)) := by
    change IsProbabilityMeasure ((prior g l ν).prod
      (Measure.pi fun _ : Site l => radialHiggsMeasure ν τ))
    infer_instance
  have hNZ : NeZero (higgsMatterMeasure (l := l) ν (radialHiggsMeasure ν τ)) :=
    @IsProbabilityMeasure.neZero _ _ _ hPrior
  unfold radialHiggsGibbs
  refine @isProbabilityMeasure_tilted _ _ _ _ hNZ ?_
  let B : ℝ := |β| * (2 * Fintype.card (Site l × Directions)) +
    (Fintype.card (Site l) : ℝ) *
      (4 * |κ| * ((g.n + 1 : ℕ) : ℝ) + (4 * |κ| * ((g.n + 1 : ℕ) : ℝ)) ^ 2 / (4 * lam)) +
    |h| * ((Fintype.card (Site l × Axis) : ℝ) * ((g.n + 1 : ℕ) : ℝ))
  have hEnergy : Measurable (fun p : RadialHiggsVolume g l => wilsonEnergy p.1) :=
    (YangMills.Controls.wilsonEnergy_measurable g l).comp measurable_fst
  have hSource : Measurable (fun p : RadialHiggsVolume g l => wilsonLinkSource p.1) :=
    continuous_wilsonLinkSource.measurable.comp measurable_fst
  have hLog := ((hEnergy.const_mul (-β)).add (measurable_radialHiggsAction κ lam)).add
    (hSource.const_mul h)
  refine Integrable.of_bound (Real.measurable_exp.comp hLog).aestronglyMeasurable (Real.exp B)
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hβ : -β * wilsonEnergy p.1 ≤ |β| * (2 * Fintype.card (Site l × Directions)) := calc
    _ ≤ |-β * wilsonEnergy p.1| := le_abs_self _
    _ = |β| * |wilsonEnergy p.1| := by rw [abs_mul, abs_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left (YangMills.Controls.wilsonEnergy_bound g l p.1) (abs_nonneg _)
  have hh : h * wilsonLinkSource p.1 ≤
      |h| * ((Fintype.card (Site l × Axis) : ℝ) * ((g.n + 1 : ℕ) : ℝ)) := calc
    _ ≤ |h * wilsonLinkSource p.1| := le_abs_self _
    _ = |h| * |wilsonLinkSource p.1| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (wilson_link_source_bound p.1) (abs_nonneg _)
  dsimp only [B]
  linarith only [hβ, hh, radial_higgs_action_le κ lam hLam p]

/-- The explicit pushed-forward radial Gibbs measure is a probability law with the
prescribed Gibbs integrals. -/
theorem radial_higgs_gibbs_pushforward {g : GaugeGroup} {l : ℕ+} (v : Site l)
    (ν : Measure g.image) [IsProbabilityMeasure ν] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (β h κ lam : ℝ) (hLam : 0 < lam) :
    let law := (radialHiggsGibbs (l := l) ν τ β h κ lam).map (radialHiggsLift v)
    IsProbabilityMeasure law ∧
      ∀ A : RadialHiggsLiftSpace g →ᵇ ℝ,
        (∫ x, A x ∂law) = higgsSourcedExpectation ν (radialHiggsMeasure ν τ) β h
          (radialHiggsAction κ lam) (fun p => wilsonLinkSource p.1) (A ∘ radialHiggsLift v) := by
  letI : IsProbabilityMeasure (radialHiggsGibbs (l := l) ν τ β h κ lam) :=
    radial_higgs_gibbs_isProbability ν τ β h κ lam hLam
  have hLift := (radial_higgs_lift_intertwines (g := g) v).1
  haveI : IsProbabilityMeasure ((radialHiggsGibbs (l := l) ν τ β h κ lam).map
      (radialHiggsLift v)) := Measure.isProbabilityMeasure_map_iff hLift.aemeasurable |>.mpr inferInstance
  refine ⟨inferInstance, fun A => ?_⟩
  rw [integral_map hLift.aemeasurable A.continuous.aestronglyMeasurable]
  rw [radialHiggsGibbs, integral_tilted, higgsSourcedExpectation]
  simp_rw [smul_eq_mul, Function.comp_apply, div_eq_mul_inv]
  rw [← integral_mul_const]
  congr 1
  funext p
  ring

/-- Bounded radial prior support controls the radial first moment uniformly for
the actual lifted interacting Gibbs laws. -/
theorem radial_higgs_gibbs_lift_moment_of_prior_bound {g : GaugeGroup} {l : ℕ+}
    (v : Site l) (ν : Measure g.image) [IsProbabilityMeasure ν]
    (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (β h κ lam : ℝ) (hLam : 0 < lam) (R : ℝ≥0)
    (hPrior : ∀ᵐ r ∂τ, |r| ≤ (R : ℝ)) (k : ℕ) :
    (∫⁻ x : RadialHiggsLiftSpace g, ENNReal.ofReal |x.2 k|
      ∂((radialHiggsGibbs ν τ β h κ lam).map (radialHiggsLift v))) ≤ R := by
  let law := radialHiggsGibbs (l := l) ν τ β h κ lam
  let x := radialHiggsPeriodicSite l ((Encodable.decode (α := Axis → ℤ) k).getD 0)
  let ρ := radialHiggsMeasure ν τ
  let μ := higgsMatterMeasure (l := l) ν ρ
  have hProb : IsProbabilityMeasure law := radial_higgs_gibbs_isProbability ν τ β h κ lam hLam
  have hProjection : MeasurePreserving (fun p : RadialHiggsVolume g l => radius (p.2 x)) μ τ :=
    (measurePreserving_snd (μ := ν) (ν := τ)).comp
      ((measurePreserving_eval (fun _ : Site l => ρ) x).comp
        (measurePreserving_snd (μ := prior g l ν) (ν := Measure.pi fun _ : Site l => ρ)))
  have hAE : ∀ᵐ p ∂law, |radius (p.2 x)| ≤ (R : ℝ) := by
    have hAC : law ≪ μ := withDensity_absolutelyContinuous _ _
    exact hAC.ae_le (hProjection.quasiMeasurePreserving.ae hPrior)
  have hLift := (radial_higgs_lift_intertwines (g := g) v).1
  change (∫⁻ z : RadialHiggsLiftSpace g, ENNReal.ofReal |z.2 k| ∂(law.map (radialHiggsLift v))) ≤ R
  have hTest : Measurable (fun z : RadialHiggsLiftSpace g => ENNReal.ofReal |z.2 k|) :=
    ENNReal.measurable_ofReal.comp (((measurable_pi_apply k).comp measurable_snd).abs)
  rw [lintegral_map hTest hLift]
  calc
    _ ≤ ∫⁻ _ : RadialHiggsVolume g l, (R : ℝ≥0∞) ∂law :=
      lintegral_mono_ae (hAE.mono fun p hp => by
        change ENNReal.ofReal |radius (p.2 x)| ≤ (R : ℝ≥0∞)
        exact (ENNReal.ofReal_le_ofReal hp).trans_eq ENNReal.ofReal_coe_nnreal)
    _ = R := by rw [lintegral_const, hProb.measure_univ, mul_one]

/-- Thermodynamic accumulation and ordered source removal for the explicit
periodic pushforwards, given uniform finite-volume radial moments. -/
theorem radial_higgs_periodic_lift_source_removal {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β κ lam h : ℕ → ℝ)
    (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hLam : ∀ n, 0 < lam n) (hSource : Tendsto h atTop (𝓝 0))
    (C : ℕ → ℝ≥0)
    (hMoment : ∀ j n k,
      (∫⁻ x : RadialHiggsLiftSpace g, ENNReal.ofReal |x.2 k|
       ∂((radialHiggsGibbs ν τ (β n) (h j) (κ n) (lam n)).map (radialHiggsLift (v n)))) ≤ C k) :
    ∃ laws : ℕ → ℕ → ProbabilityMeasure (RadialHiggsLiftSpace g),
      (∀ j n, (laws j n : Measure (RadialHiggsLiftSpace g)) =
        (radialHiggsGibbs ν τ (β n) (h j) (κ n) (lam n)).map (radialHiggsLift (v n))) ∧
      let Acc := fun j (ω : ProbabilityMeasure (RadialHiggsLiftSpace g)) =>
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (L (φ n) : ℕ)) atTop atTop ∧
          Tendsto (laws j ∘ φ) atTop (𝓝 ω)
      (∀ j, ∃ ω, Acc j ω) ∧
      ∀ (ω : ℕ → ProbabilityMeasure (RadialHiggsLiftSpace g)), (∀ j, Acc j (ω j)) →
        (∀ A : RadialHiggsLiftSpace g →ᵇ ℝ,
          (∀ x, (∫ a, A (radialHiggsLiftRotation a x) ∂ν) = 0) →
          Tendsto (fun j => ∫ x, A x ∂(ω j : Measure (RadialHiggsLiftSpace g))) atTop (𝓝 0)) ∧
        (∃ (ω₀ : ProbabilityMeasure (RadialHiggsLiftSpace g)) (ψ : ℕ → ℕ),
          StrictMono ψ ∧ Tendsto (ω ∘ ψ) atTop (𝓝 ω₀)) ∧
        ∀ (ω₀ : ProbabilityMeasure (RadialHiggsLiftSpace g)) (ψ : ℕ → ℕ), StrictMono ψ →
          Tendsto (ω ∘ ψ) atTop (𝓝 ω₀) →
          ∀ A : RadialHiggsLiftSpace g →ᵇ ℝ,
            (∀ x, (∫ a, A (radialHiggsLiftRotation a x) ∂ν) = 0) →
              (∫ x, A x ∂(ω₀ : Measure (RadialHiggsLiftSpace g))) = 0 := by
  let K := RadialHiggsLiftCompact g
  letI : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  letI : CompactSpace K := inferInstanceAs (CompactSpace (RadialHiggsLiftCompact g))
  letI act : MulAction g.image (RadialHiggsLiftSpace g) :=
    { smul := radialHiggsLiftRotation
      one_smul := fun p => by
        change radialHiggsLiftRotation (1 : g.image) p = p
        simp [radialHiggsLiftRotation]
      mul_smul := fun a b p => by
        change radialHiggsLiftRotation (a * b) p =
          radialHiggsLiftRotation a (radialHiggsLiftRotation b p)
        simp only [radialHiggsLiftRotation, mul_assoc] }
  let law (j n : ℕ) : Measure (RadialHiggsLiftSpace g) :=
    (radialHiggsGibbs ν τ (β n) (h j) (κ n) (lam n)).map (radialHiggsLift (v n))
  let states (j n : ℕ) : ProbabilityMeasure (RadialHiggsLiftSpace g) :=
    ⟨law j n, (radial_higgs_gibbs_pushforward (v n) ν τ (β n) (h j) (κ n) (lam n) (hLam n)).1⟩
  refine ⟨states, fun _ _ => rfl, ?_⟩
  exact radial_higgs_elitzur_thermodynamic_parent (K := K) ν τ L v β κ lam h hVolume hLam hSource
    (fun n => radialHiggsLift (v n))
    (fun n => (radial_higgs_lift_intertwines (g := g) (v n)).2.2.1)
    (fun n => (radial_higgs_lift_intertwines (g := g) (v n)).1)
    states
    (fun j n => (radial_higgs_gibbs_pushforward (v n) ν τ (β n) (h j) (κ n) (lam n) (hLam n)).2)
    C hMoment

end Coelestis.QuantumFieldTheory
