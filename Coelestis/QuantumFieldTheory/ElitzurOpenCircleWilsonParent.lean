import Coelestis.QuantumFieldTheory.ElitzurLatticeExhaustionParent
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# QF-29 · Compact U(1) Wilson fields on open square-lattice volumes

The links are nearest-neighbor edges of the integer square lattice. The
action sums only plaquettes wholly inside the finite volume. A small source
couples to the real parts of all retained links. Normalized circle Haar
reference measures, local plaquette cancellation, and the four-link
incidence bound give the hypotheses of the nonperiodic exhaustion theorem.
QF-29.44–47. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open scoped Classical ENNReal Topology BigOperators

namespace Coelestis.QuantumFieldTheory

abbrev OpenU1Site := ℤ × ℤ

/-- Positive horizontal and vertical links, indexed by their tail and direction. -/
abbrev OpenU1Link := OpenU1Site × Bool

def openU1Step (d : Bool) : OpenU1Site := if d then (0, 1) else (1, 0)

def openU1Head (e : OpenU1Link) : OpenU1Site := e.1 + openU1Step e.2

def openU1Foot (e : OpenU1Link) : Finset OpenU1Site := {e.1, openU1Head e}

abbrev OpenU1Field (Λ : Finset OpenU1Site) :=
  ExhaustionField (fun _ : OpenU1Link => Circle) openU1Foot Λ

/-- The four vertices of a unit square with the specified lower-left corner. -/
def openU1FaceFoot (z : OpenU1Site) : Finset OpenU1Site :=
  {z, z + openU1Step false, z + openU1Step true, z + openU1Step false + openU1Step true}

/-- The ordered plaquette holonomy, with the same orientation convention as Wilson plaquettes. -/
noncomputable def openU1Plaquette {Λ : Finset OpenU1Site} (z : OpenU1Site)
    (hz : openU1FaceFoot z ⊆ Λ) (u : OpenU1Field Λ) : Circle :=
  u ⟨(z, false), by
    intro y hy
    apply hz
    simp only [openU1Foot, openU1Head, Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [openU1FaceFoot, Finset.mem_insert, Finset.mem_singleton]
    tauto⟩ *
    (u ⟨(z + openU1Step false, true), by
      intro y hy
      apply hz
      simp only [openU1Foot, openU1Head, Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [openU1FaceFoot, Finset.mem_insert, Finset.mem_singleton]
      tauto⟩ *
    ((u ⟨(z + openU1Step true, false), by
      intro y hy
      have hh : z + openU1Step true + openU1Step false = z + openU1Step false + openU1Step true := by abel
      apply hz
      simp only [openU1Foot, openU1Head, Finset.mem_insert, Finset.mem_singleton, hh] at hy
      simp only [openU1FaceFoot, Finset.mem_insert, Finset.mem_singleton]
      tauto⟩)⁻¹ *
    (u ⟨(z, true), by
      intro y hy
      apply hz
      simp only [openU1Foot, openU1Head, Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [openU1FaceFoot, Finset.mem_insert, Finset.mem_singleton]
      tauto⟩)⁻¹))

/-- The gauge phase field supported at a single site. -/
noncomputable def openU1SitePhase (x : OpenU1Site) (b : Circle) (y : OpenU1Site) : Circle :=
  if y = x then b else 1

/-- Multiply the link at the tail and by the inverse phase at the head. -/
noncomputable def openU1Gauge (x : OpenU1Site) (b : Circle) (e : OpenU1Link) :
    Circle ≃ᵐ Circle :=
  (MeasurableEquiv.mulLeft (openU1SitePhase x b e.1)).trans
    (MeasurableEquiv.mulRight (openU1SitePhase x b (openU1Head e))⁻¹)

/-- The open-boundary Wilson action includes only squares wholly in the region. -/
noncomputable def openU1WilsonLog (Λ : Finset OpenU1Site) (β : ℝ) (u : OpenU1Field Λ) : ℝ :=
  -β * ∑ z ∈ Λ, if hz : openU1FaceFoot z ⊆ Λ then 1 - (openU1Plaquette z hz u : ℂ).re else 0

/-- The finite set of links with both endpoints in the region. -/
@[instance_reducible] noncomputable def openU1LinkFintype (Λ : Finset OpenU1Site) :
    Fintype {e : OpenU1Link // openU1Foot e ⊆ Λ} :=
  Fintype.ofInjective (fun e => (⟨e.1.1, e.2 (by simp [openU1Foot])⟩, e.1.2) :
    {e : OpenU1Link // openU1Foot e ⊆ Λ} → (↥Λ × Bool))
    (fun e f h => Subtype.ext (Prod.ext (congrArg (fun p : ↥Λ × Bool => p.1.1) h) (congrArg (fun p : ↥Λ × Bool => p.2) h)))

/-- The unscaled extensive source sums the real link phases. -/
noncomputable def openU1LinkSource (Λ : Finset OpenU1Site) (u : OpenU1Field Λ) : ℝ :=
  let _ := openU1LinkFintype Λ
  ∑ e, (u e : ℂ).re

/-- The Haar probability on the entire compact circle. -/
noncomputable def openU1Haar : Measure Circle :=
  MeasureTheory.Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts Circle)

/-- Independent Haar references on the finite retained links. -/
noncomputable def openU1Reference (Λ : Finset OpenU1Site) : Measure (OpenU1Field Λ) :=
  let _ := openU1LinkFintype Λ
  Measure.pi (fun _ : {e : OpenU1Link // openU1Foot e ⊆ Λ} => openU1Haar)

/-- The exact open Wilson law with an extensive source, using linkwise circle Haar. -/
noncomputable def openU1Gibbs (Λ : Finset OpenU1Site) (β h : ℝ) : Measure (OpenU1Field Λ) :=
  (openU1Reference Λ).tilted (fun u => openU1WilsonLog Λ β u + h * openU1LinkSource Λ u)

private theorem openU1Gauge_apply (x : OpenU1Site) (b : Circle) (e : OpenU1Link) (v : Circle) :
    openU1Gauge x b e v = openU1SitePhase x b e.1 * v * (openU1SitePhase x b (openU1Head e))⁻¹ := rfl

private theorem openU1Interior_apply (Λ : Finset OpenU1Site) (x : OpenU1Site) (hx : x ∈ Λ)
    (b : Circle) (u : OpenU1Field Λ) (e : {e : OpenU1Link // openU1Foot e ⊆ Λ}) :
    exhaustionInteriorGauge openU1Foot Λ Λ openU1Gauge x b u e = openU1Gauge x b e.1 (u e) := by
  simp [exhaustionInteriorGauge, hx, MeasurableEquiv.piCongrRight]

private theorem circle_abs_re_le_one (u : Circle) : |(u : ℂ).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe u)

/-- The open-boundary Wilson log weight is invariant under every local rotation. -/
theorem open_u1_wilson_log_invariant (Λ : Finset OpenU1Site) (β : ℝ)
    (x : OpenU1Site) (b : Circle) (u : OpenU1Field Λ) :
    openU1WilsonLog Λ β (exhaustionInteriorGauge openU1Foot Λ Λ openU1Gauge x b u) =
      openU1WilsonLog Λ β u := by
  by_cases hx : x ∈ Λ
  · unfold openU1WilsonLog
    apply congrArg (-β * ·)
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : openU1FaceFoot z ⊆ Λ
    · simp only [dite_eq_left hz]
      have hPlaquette : openU1Plaquette z hz (exhaustionInteriorGauge openU1Foot Λ Λ openU1Gauge x b u) =
          openU1Plaquette z hz u := by
        simp only [openU1Plaquette, openU1Interior_apply Λ x hx, openU1Gauge_apply, openU1Head]
        rw [show z + openU1Step true + openU1Step false =
          z + openU1Step false + openU1Step true by abel]
        group
        rw [mul_comm _ (openU1SitePhase x b z ^ (-1 : ℤ))]
        group
      rw [hPlaquette]
    · simp [hz]
  · simp [exhaustionInteriorGauge, hx]

/-- Only the at most four incident links can change the source, by at
most two each. This bound is independent of the volume and boundary. -/
theorem open_u1_link_source_local_variation (Λ : Finset OpenU1Site)
    (x : OpenU1Site) (b : Circle) (u : OpenU1Field Λ) :
    |openU1LinkSource Λ (exhaustionInteriorGauge openU1Foot Λ Λ openU1Gauge x b u) -
      openU1LinkSource Λ u| ≤ 8 := by
  by_cases hx : x ∈ Λ
  · let _ := openU1LinkFintype Λ
    let E := {e : OpenU1Link // openU1Foot e ⊆ Λ}
    let T := exhaustionInteriorGauge openU1Foot Λ Λ openU1Gauge x b
    let incident : Finset OpenU1Link :=
      {(x, false), (x, true), (x - openU1Step false, false), (x - openU1Step true, true)}
    let t : Finset E := Finset.univ.filter (fun e => e.1.1 = x ∨ openU1Head e.1 = x)
    have hSet : t.map (Function.Embedding.subtype _) ⊆ incident := by
      intro e he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
      have hf' := (Finset.mem_filter.mp hf).2
      change f.1.1 = x ∨ openU1Head f.1 = x at hf'
      rcases f with ⟨⟨z, d⟩, h⟩
      change (z, d) ∈ incident
      rcases hf' with htail | hhead
      · change z = x at htail
        subst z
        cases d <;> simp [incident]
      · have heq : z = x - openU1Step d := eq_sub_of_add_eq hhead
        subst z
        cases d <;> simp [incident]
    have hCard : t.card ≤ 4 := by
      have hMap := Finset.card_le_card hSet
      rw [Finset.card_map] at hMap
      have hI : incident.card ≤ 4 := by
        dsimp only [incident]
        calc
          _ ≤ ({(x, true), (x - openU1Step false, false), (x - openU1Step true, true)} :
              Finset OpenU1Link).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({(x - openU1Step false, false), (x - openU1Step true, true)} :
              Finset OpenU1Link).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) _
          _ ≤ 4 := by
            have hh := Finset.card_insert_le (x - openU1Step false, false)
              ({(x - openU1Step true, true)} : Finset OpenU1Link)
            rw [Finset.card_singleton] at hh
            omega
      exact hMap.trans hI
    let F (e : E) := (T u e : ℂ).re - (u e : ℂ).re
    have hOff (e : E) (_ : e ∈ Finset.univ) (he : e ∉ t) : F e = 0 := by
      have hn : ¬ (e.1.1 = x ∨ openU1Head e.1 = x) := fun h =>
        he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      dsimp only [F, T]
      rw [openU1Interior_apply Λ x hx, openU1Gauge_apply]
      have hs : e.1.1 ≠ x := fun h => hn (Or.inl h)
      have ht : openU1Head e.1 ≠ x := fun h => hn (Or.inr h)
      simp [openU1SitePhase, hs, ht]
    have hOne (e : E) : |F e| ≤ 2 := by
      exact (abs_sub _ _).trans (by linarith only [circle_abs_re_le_one (T u e), circle_abs_re_le_one (u e)])
    change |(∑ e : E, (T u e : ℂ).re) - ∑ e : E, (u e : ℂ).re| ≤ 8
    rw [← Finset.sum_sub_distrib]
    change |∑ e ∈ Finset.univ, F e| ≤ _
    rw [← Finset.sum_subset (Finset.subset_univ t) hOff]
    calc
      _ ≤ ∑ e ∈ t, |F e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ t, (2 : ℝ) := Finset.sum_le_sum fun e _ => hOne e
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hh : (t.card : ℝ) ≤ 4 := by exact_mod_cast hCard
        linarith
  · simp [exhaustionInteriorGauge, hx]

private instance openU1Haar_probability : IsProbabilityMeasure openU1Haar :=
  ⟨Measure.haarMeasure_self⟩

private instance openU1Haar_isHaar : openU1Haar.IsHaarMeasure := by
  unfold openU1Haar
  infer_instance

private theorem openU1Gauge_local (x : OpenU1Site) (b : Circle) (e : OpenU1Link)
    (hx : x ∉ openU1Foot e) (v : Circle) : openU1Gauge x b e v = v := by
  have hs : e.1 ≠ x := fun h => hx (by simp [openU1Foot, h])
  have ht : openU1Head e ≠ x := fun h => hx (by simp [openU1Foot, h])
  rw [openU1Gauge_apply]
  simp [openU1SitePhase, hs, ht]

private theorem openU1Gauge_joint_cont (x : OpenU1Site) (e : OpenU1Link) :
    Continuous (fun p : Circle × Circle => openU1Gauge x p.1 e p.2) := by
  have hPhase (z : OpenU1Site) : Continuous (fun b : Circle => openU1SitePhase x b z) := by
    by_cases hz : z = x
    · simp only [openU1SitePhase, ite_eq_left hz]
      exact continuous_id
    · simp only [openU1SitePhase, ite_eq_right hz]
      exact continuous_const
  change Continuous (fun p : Circle × Circle =>
    openU1SitePhase x p.1 e.1 * p.2 * (openU1SitePhase x p.1 (openU1Head e))⁻¹)
  exact (((hPhase e.1).comp continuous_fst).mul continuous_snd).mul
    ((hPhase (openU1Head e)).comp continuous_fst).inv

private theorem openU1Prior_invariant (Λ : Finset OpenU1Site) (x : OpenU1Site) (hx : x ∈ Λ) (b : Circle) :
    MeasurePreserving (exhaustionInteriorGauge openU1Foot Λ Λ openU1Gauge x b)
      (openU1Reference Λ) (openU1Reference Λ) := by
  let _ := openU1LinkFintype Λ
  have hOne (e : {e : OpenU1Link // openU1Foot e ⊆ Λ}) :
      MeasurePreserving (openU1Gauge x b e.1) openU1Haar openU1Haar := by
    exact (measurePreserving_mul_right openU1Haar (openU1SitePhase x b (openU1Head e.1))⁻¹).comp
      (measurePreserving_mul_left openU1Haar (openU1SitePhase x b e.1.1))
  have hPi := measurePreserving_pi (fun _ => openU1Haar) (fun _ => openU1Haar) hOne
  change MeasurePreserving _ (Measure.pi (fun _ : {e : OpenU1Link // openU1Foot e ⊆ Λ} => openU1Haar))
    (Measure.pi (fun _ : {e : OpenU1Link // openU1Foot e ⊆ Λ} => openU1Haar))
  convert hPi using 1
  funext u e
  exact openU1Interior_apply Λ x hx b u e

private theorem openU1Plaquette_continuous {Λ : Finset OpenU1Site} (z : OpenU1Site)
    (hz : openU1FaceFoot z ⊆ Λ) : Continuous (openU1Plaquette z hz) := by
  unfold openU1Plaquette
  exact (continuous_apply _).mul ((continuous_apply _).mul
    ((continuous_apply _).inv.mul (continuous_apply _).inv))

private theorem openU1Log_continuous (Λ : Finset OpenU1Site) (β h : ℝ) :
    Continuous (fun u => openU1WilsonLog Λ β u + h * openU1LinkSource Λ u) := by
  have hW : Continuous (openU1WilsonLog Λ β) := by
    unfold openU1WilsonLog
    refine Continuous.const_mul (continuous_finsetSum _ fun z _ => ?_) _
    by_cases hz : openU1FaceFoot z ⊆ Λ
    · simp only [dite_eq_left hz]
      exact continuous_const.sub (Complex.continuous_re.comp
        (continuous_subtypeVal.comp (openU1Plaquette_continuous z hz)))
    · simp only [dite_eq_right hz]
      exact continuous_const
  have hS : Continuous (openU1LinkSource Λ) := by
    unfold openU1LinkSource
    exact continuous_finsetSum _ fun e _ =>
      Complex.continuous_re.comp (continuous_subtypeVal.comp (continuous_apply e))
  exact hW.add (hS.const_mul h)

set_option maxHeartbeats 700000 in
/-- Exact open-boundary Wilson Gibbs laws on a square-lattice exhaustion
have weak subsequences on bare links. Every weak accumulation preserves
all local U(1) rotations and satisfies the integrable Haar cancellation rule. -/
theorem open_u1_wilson_exhaustion_weak_limit
    (Λ : ℕ → Finset OpenU1Site) (hExhaust : ∀ x, ∀ᶠ n in atTop, x ∈ Λ n)
    (exterior : ℕ → OpenU1Link → Circle) (β h : ℕ → ℝ)
    (hSource : Tendsto h atTop (𝓝 0)) :
    ∃ states : ℕ → ProbabilityMeasure (OpenU1Link → Circle),
      (∀ n, (states n : Measure (OpenU1Link → Circle)) =
        (openU1Gibbs (Λ n) (β n) (h n)).map (exhaustionFill openU1Foot (Λ n) (exterior n))) ∧
      (∃ (ω : ProbabilityMeasure (OpenU1Link → Circle)) (φ : ℕ → ℕ),
        StrictMono φ ∧ Tendsto (states ∘ φ) atTop (𝓝 ω)) ∧
      ∀ (ω : ProbabilityMeasure (OpenU1Link → Circle)) (φ : ℕ → ℕ), StrictMono φ →
        Tendsto (states ∘ φ) atTop (𝓝 ω) →
        ∀ x : OpenU1Site,
          (∀ b : Circle, MeasurePreserving
            (fun u : OpenU1Link → Circle => fun e => openU1Gauge x b e (u e))
            (ω : Measure (OpenU1Link → Circle)) (ω : Measure (OpenU1Link → Circle))) ∧
          ∀ F : (OpenU1Link → Circle) → ℝ, Integrable F (ω : Measure (OpenU1Link → Circle)) →
            (∀ᵐ u ∂(ω : Measure (OpenU1Link → Circle)),
              (∫ b, F (fun e => openU1Gauge x b e (u e)) ∂openU1Haar) = 0) →
            (∫ u, F u ∂(ω : Measure (OpenU1Link → Circle))) = 0 := by
  let base (n : ℕ) := openU1Reference (Λ n)
  let baseProbability : ∀ n, IsProbabilityMeasure (base n) := fun n => by
    unfold base openU1Reference
    infer_instance
  let bulk (n : ℕ) := openU1WilsonLog (Λ n) (β n)
  let source (n : ℕ) := fun u : OpenU1Field (Λ n) => h n * openU1LinkSource (Λ n) u
  let boundary (n : ℕ) : ExhaustionBoundary (fun _ : OpenU1Link => Circle) openU1Foot (Λ n) (Λ n) → ℝ :=
    fun _ => 0
  have hW (n : ℕ) : Continuous (exhaustionLogWeight (bulk n) (source n) (boundary n)) := by
    change Continuous (fun u => exhaustionLogWeight (bulk n) (source n) (boundary n) u)
    simp only [exhaustionLogWeight, bulk, source, boundary, add_zero]
    exact openU1Log_continuous (Λ n) (β n) (h n)
  have hInt (n : ℕ) : Integrable
      (fun p => Real.exp (exhaustionLogWeight (bulk n) (source n) (boundary n) p)) (base n) :=
    (Real.continuous_exp.comp (hW n)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hSrc (x : OpenU1Site) (b : Circle) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => ((base n).tilted (exhaustionLogWeight (bulk n) (source n) (boundary n))).real
        {p | ε ≤ |source n ((exhaustionInteriorGauge openU1Foot (Λ n) (Λ n) openU1Gauge x b).symm p) -
          source n p|}) atTop (𝓝 0) := by
    have hControl : Tendsto (fun n => |h n| * 8) atTop (𝓝 0) := by
      simpa only [abs_zero, zero_mul] using hSource.abs.mul_const (8 : ℝ)
    apply tendsto_const_nhds.congr'
    filter_upwards [Metric.tendsto_nhds.1 hControl ε hε] with n hn
    let T := exhaustionInteriorGauge openU1Foot (Λ n) (Λ n) openU1Gauge x b
    have hSmall : |h n| * 8 < ε := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ |h n| * 8)] using hn
    have hEmpty : {p : OpenU1Field (Λ n) | ε ≤ |source n (T.symm p) - source n p|} = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro p hp
      have hVar := open_u1_link_source_local_variation (Λ n) x b (T.symm p)
      change |openU1LinkSource (Λ n) (T (T.symm p)) - openU1LinkSource (Λ n) (T.symm p)| ≤ 8 at hVar
      rw [MeasurableEquiv.apply_symm_apply, abs_sub_comm] at hVar
      have hBound : |source n (T.symm p) - source n p| ≤ |h n| * 8 := by
        dsimp only [source]
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left hVar (abs_nonneg _)
      exact (not_le_of_gt hSmall) (hp.trans hBound)
    change 0 = ((base n).tilted (exhaustionLogWeight (bulk n) (source n) (boundary n))).real _
    rw [hEmpty, measureReal_empty]
  have hTight (e : OpenU1Link) : IsTightMeasureSet (range fun n =>
      ((base n).tilted (exhaustionLogWeight (bulk n) (source n) (boundary n))).map
        (fun p => exhaustionFill openU1Foot (Λ n) (exterior n) p e)) := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    exact ⟨univ, isCompact_univ, fun _ _ => by simpa only [compl_univ, measure_empty] using hε.le⟩
  have hCont (x : OpenU1Site) (b : Circle) (e : OpenU1Link) : Continuous (openU1Gauge x b e) := by
    rw [show (openU1Gauge x b e : Circle → Circle) =
      (fun v => openU1SitePhase x b e.1 * v * (openU1SitePhase x b (openU1Head e))⁻¹) from
        funext (openU1Gauge_apply x b e)]
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hAction (x : OpenU1Site) (e : OpenU1Link) :
      Measurable (fun z : Circle × Circle => openU1Gauge x z.1 e z.2) :=
    (openU1Gauge_joint_cont x e).measurable
  have hReference (n : ℕ) (x : OpenU1Site) (b : Circle) (hx : x ∈ Λ n) :
      MeasurePreserving (exhaustionInteriorGauge openU1Foot (Λ n) (Λ n) openU1Gauge x b)
        (base n) (base n) := openU1Prior_invariant (Λ n) x hx b
  have hBulk (n : ℕ) (x : OpenU1Site) (b : Circle) (u : OpenU1Field (Λ n)) (_ : x ∈ Λ n) :
      bulk n (exhaustionInteriorGauge openU1Foot (Λ n) (Λ n) openU1Gauge x b u) = bulk n u :=
    open_u1_wilson_log_invariant (Λ n) (β n) x b u
  obtain ⟨states, hStates, _, hExists, hEvery⟩ := @elitzur_lattice_exhaustion_weak_limit
    OpenU1Site OpenU1Link Circle inferInstance inferInstance (fun _ => Circle)
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance) openU1Haar openU1Haar_probability
    openU1Foot Λ Λ (fun _ => Finset.Subset.refl _) hExhaust exterior openU1Gauge openU1Gauge_local
    hCont hAction base baseProbability bulk source boundary (fun n => (hW n).measurable)
    hInt hReference hBulk hSrc hTight
  refine ⟨states, ?_, hExists, hEvery⟩
  intro n
  have hGibbs : (base n).tilted (exhaustionLogWeight (bulk n) (source n) (boundary n)) =
      openU1Gibbs (Λ n) (β n) (h n) := by
    unfold openU1Gibbs
    congr 1
    funext u
    simp only [exhaustionLogWeight, bulk, source, boundary, add_zero]
  exact (hStates n).trans (congrArg (fun μ => μ.map (exhaustionFill openU1Foot (Λ n) (exterior n))) hGibbs)

/-- At a single open link, invariance under all local gauge rotations forces
the Haar marginal and zero expectation of the complex link phase. -/
theorem open_u1_single_link_haar
    (μ : Measure (OpenU1Link → Circle)) [IsProbabilityMeasure μ]
    (hInv : ∀ x b, MeasurePreserving
      (fun u : OpenU1Link → Circle => fun e => openU1Gauge x b e (u e)) μ μ)
    (e : OpenU1Link) :
    μ.map (fun u => u e) = openU1Haar ∧ (∫ u, ((u e : Circle) : ℂ) ∂μ) = 0 := by
  let f := fun u : OpenU1Link → Circle => u e
  let ν := μ.map f
  have hf : Measurable f := measurable_pi_apply e
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hStep : openU1Step e.2 ≠ 0 := by
    cases e.2 <;> decide
  have hHead : openU1Head e ≠ e.1 := by
    intro h
    exact hStep (add_left_cancel (h.trans (add_zero e.1).symm))
  have : ν.IsMulLeftInvariant := by
    constructor
    intro b
    let T := fun u : OpenU1Link → Circle => fun a => openU1Gauge e.1 b a (u a)
    have hT : MeasurePreserving T μ μ := hInv e.1 b
    have hComm : (fun p : Circle => b * p) ∘ f = f ∘ T := by
      funext u
      change b * u e = openU1Gauge e.1 b e (u e)
      rw [openU1Gauge_apply]
      simp [openU1SitePhase, hHead]
    change (μ.map f).map (fun p : Circle => b * p) = μ.map f
    rw [Measure.map_map (measurable_const_mul b) hf, hComm,
      ← Measure.map_map hf hT.measurable, hT.map_eq]
  have : ν.IsHaarMeasure :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior ν univ isCompact_univ
      (by simp) (by simp) (by simp)
  have hHaar : ν = openU1Haar := Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν openU1Haar
  refine ⟨hHaar, ?_⟩
  have hC : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtypeVal
  have hMap := integral_map (μ := μ) hf.aemeasurable hC.aestronglyMeasurable
  change (∫ z : Circle, (z : ℂ) ∂ν) = ∫ u, (f u : ℂ) ∂μ at hMap
  rw [← hMap, hHaar]
  have hSign := integral_mul_left_eq_self (μ := openU1Haar) (fun z : Circle => (z : ℂ)) (-1 : Circle)
  simp only [Circle.coe_neg, neg_one_mul, integral_neg] at hSign
  have ht : (2 : ℂ) * (∫ z : Circle, (z : ℂ) ∂openU1Haar) = 0 := by
    linear_combination -hSign
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

end Coelestis.QuantumFieldTheory
