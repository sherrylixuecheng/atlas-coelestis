import Coelestis.QuantumFieldTheory.WilsonLocalElitzur

/-!
# QF-29 · Uniform bounded-source Elitzur limit on a Wilson lattice

At each finite periodic volume use the Wilson action and a source tS.
The source and the observable are bounded and continuous. Their bounds
are independent of volume, whereas Wilson-energy bounds and the
partition function can depend on volume. A zero Haar orbit average
implies that the observable vanishes in any simultaneous volume and
zero-source limit.
-/

set_option autoImplicit false
open Filter MeasureTheory Topology YangMills YangMills.Strong
open scoped Classical
namespace Coelestis.QuantumFieldTheory

variable {g : GaugeGroup} {l : ℕ+}

/-- The normalized real expectation in the Wilson lattice with log source tS. -/
noncomputable def wilsonSourcedExpectation (ν : Measure g.image) (β t : ℝ)
    (S A : Configuration g l → ℝ) : ℝ :=
  (∫ U, Real.exp (-β * wilsonEnergy U + t * S U) * A U ∂prior g l ν) /
    (∫ U, Real.exp (-β * wilsonEnergy U + t * S U) ∂prior g l ν)

private theorem wilson_local_links_continuous (v : Site l) :
    Continuous (fun p : g.image × Configuration g l => wilsonLocalLinks v p.1 p.2) := by
  apply continuous_pi
  intro e
  change Continuous (fun p : g.image × Configuration g l =>
    wilsonLocalRotation v p.1 e.1 * p.2 e *
      (wilsonLocalRotation v p.1 (e.1 + Pi.single e.2 1))⁻¹)
  have hrot (x : Site l) : Continuous (fun p : g.image × Configuration g l =>
      wilsonLocalRotation v p.1 x) := by
    by_cases h : x = v
    · simpa [wilsonLocalRotation, h] using
        (continuous_fst : Continuous (Prod.fst : g.image × Configuration g l → g.image))
    · simpa [wilsonLocalRotation, h] using
        (continuous_const : Continuous (fun _ : g.image × Configuration g l => (1 : g.image)))
  exact ((hrot e.1).mul ((continuous_apply e).comp continuous_snd)).mul (hrot _).inv

/-- Bounded continuous source and observable imply the needed integrability.
The estimate depends on the source strength and uniform bounds only. -/
theorem wilson_elitzur_uniform_bound (v : Site l) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (β t : ℝ) (S A : Configuration g l → ℝ) (K M : ℝ)
    (hS : Continuous S) (hA : Continuous A) (hK : 0 ≤ K)
    (hSb : ∀ U, |S U| ≤ K) (hAb : ∀ U, |A U| ≤ M)
    (havg : ∀ U, (∫ a, A (wilsonLocalLinks v a U) ∂ν) = 0) :
    |wilsonSourcedExpectation ν β t S A| ≤ (Real.exp (2 * |t| * K) - 1) * M := by
  let W (U : Configuration g l) := Real.exp (-β * wilsonEnergy U + t * S U)
  let B : ℝ := Real.exp (|β| * (2 * Fintype.card (Site l × Directions)) + |t| * K)
  have hWM : Measurable W :=
    Real.measurable_exp.comp
      (((YangMills.Controls.wilsonEnergy_measurable g l).const_mul _).add
        (hS.measurable.const_mul _))
  have hWB (U : Configuration g l) : ‖W U‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < W U from Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hE := YangMills.Controls.wilsonEnergy_bound g l U
    have hE' : -β * wilsonEnergy U ≤ |β| * (2 * Fintype.card (Site l × Directions)) := by
      calc -β * wilsonEnergy U ≤ |-β * wilsonEnergy U| := le_abs_self _
           _ = |β| * |wilsonEnergy U| := by rw [abs_mul, abs_neg]
           _ ≤ _ := mul_le_mul_of_nonneg_left hE (abs_nonneg β)
    have hS' : t * S U ≤ |t| * K := by
      calc t * S U ≤ |t * S U| := le_abs_self _
           _ = |t| * |S U| := abs_mul _ _
           _ ≤ _ := mul_le_mul_of_nonneg_left (hSb U) (abs_nonneg t)
    exact add_le_add hE' hS'
  have hW : Integrable W (prior g l ν) :=
    Integrable.of_bound hWM.aestronglyMeasurable B (Eventually.of_forall hWB)
  have hRot := wilson_local_links_continuous (g := g) v
  have hJ : Integrable (fun p : g.image × Configuration g l =>
      W (wilsonLocalLinks v p.1 p.2) * A (wilsonLocalLinks v p.1 p.2)) (ν.prod (prior g l ν)) := by
    refine Integrable.of_bound (((hWM.mul hA.measurable).comp hRot.measurable).aestronglyMeasurable)
      (B * M) (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs (A _)]
    exact mul_le_mul (hWB _) (hAb _) (abs_nonneg _) (Real.exp_pos _).le
  have hI (U : Configuration g l) : Integrable (fun a => A (wilsonLocalLinks v a U)) ν := by
    have hcont := hA.comp (hRot.comp (continuous_id.prodMk continuous_const :
      Continuous (fun a : g.image => (a, U))))
    exact Integrable.of_bound hcont.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hAb _)
  apply wilson_local_elitzur v ν β (fun U => t * S U) A M (2 * |t| * K)
    hW (integral_exp_pos hW) hJ hI havg hAb (by positivity)
  intro a U
  rw [← mul_sub, abs_mul]
  calc |t| * |S (wilsonLocalLinks v a U) - S U| ≤ |t| * (K + K) := by
         apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
         have htri := abs_sub_le (S (wilsonLocalLinks v a U)) 0 (S U)
         rw [sub_zero, zero_sub, abs_neg] at htri
         exact htri.trans (add_le_add (hSb _) (hSb _))
       _ = 2 * |t| * K := by ring

/-- The expectations tend to zero for arbitrary volume, inverse temperature
and gauge vertex sequences when the source strength tends to zero. -/
theorem wilson_elitzur_zero_source_limit (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β t : ℕ → ℝ)
    (S A : ∀ n, Configuration g (L n) → ℝ) (K M : ℝ)
    (hS : ∀ n, Continuous (S n)) (hA : ∀ n, Continuous (A n)) (hK : 0 ≤ K)
    (hSb : ∀ n U, |S n U| ≤ K) (hAb : ∀ n U, |A n U| ≤ M)
    (havg : ∀ n U, (∫ a, A n (wilsonLocalLinks (v n) a U) ∂ν) = 0)
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => wilsonSourcedExpectation ν (β n) (t n) (S n) (A n)) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => 2 * |t n| * K) atTop (𝓝 0) := by
    have ht' := continuous_abs.continuousAt.tendsto.comp ht
    simpa [Function.comp_def] using (ht'.const_mul (2 : ℝ)).mul_const K
  exact haar_gauge_source_limit _ _ M hd fun n =>
    wilson_elitzur_uniform_bound (v n) ν (β n) (t n) (S n) (A n) K M
      (hS n) (hA n) hK (hSb n) (hAb n) (havg n)

end Coelestis.QuantumFieldTheory
