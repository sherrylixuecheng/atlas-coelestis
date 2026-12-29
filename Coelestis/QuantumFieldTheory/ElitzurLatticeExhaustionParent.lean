import Coelestis.QuantumFieldTheory.ElitzurLocalLogProbabilityParent

/-!
# QF-29 · General lattice exhaustions with exterior filling and boundary terms

Each coordinate has a finite lattice footprint. Finite volumes contain the
coordinates with footprints inside the volume. Arbitrary exterior values
fill the remaining coordinates. Every fixed finite window is eventually
inside the volume, so its local action is exactly intertwined. Uniform
tightness in each coordinate gives joint tightness. Boundary weights may
depend arbitrarily on coordinates whose footprints avoid the active interior.
QF-29.40–43. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology BoundedContinuousFunction ContinuousMap

namespace Coelestis.QuantumFieldTheory

/-- The configurations in a finite volume use exactly the coordinates
whose lattice footprints lie entirely in that volume. -/
abbrev ExhaustionField {I C : Type*} (X : C → Type*) (foot : C → Finset I) (Λ : Finset I) :=
  (c : {c : C // foot c ⊆ Λ}) → X c.1

/-- Place a finite-volume field in the common product with arbitrary exterior values. -/
noncomputable def exhaustionFill {I C : Type*} {X : C → Type*}
    (foot : C → Finset I) (Λ : Finset I) (exterior : ∀ c, X c)
    (p : ExhaustionField X foot Λ) : ∀ c, X c :=
  fun c => if hc : foot c ⊆ Λ then p ⟨c, hc⟩ else exterior c

/-- The finite action applies the coordinatewise gauge equivalence at an
active interior site and is the identity before that site is interior. -/
noncomputable def exhaustionInteriorGauge {I C G : Type*} {X : C → Type*}
    [∀ c, MeasurableSpace (X c)]
    (foot : C → Finset I) (Λ interior : Finset I)
    (rot : I → G → (c : C) → X c ≃ᵐ X c) (x : I) (b : G) :
    ExhaustionField X foot Λ ≃ᵐ ExhaustionField X foot Λ :=
  if x ∈ interior then MeasurableEquiv.piCongrRight (fun c => rot x b c.1)
  else MeasurableEquiv.refl _

/-- The boundary variables whose footprints avoid the active interior. -/
abbrev ExhaustionBoundary {I C : Type*} (X : C → Type*)
    (foot : C → Finset I) (Λ interior : Finset I) :=
  (c : {c : {c : C // foot c ⊆ Λ} // Disjoint (foot c.1) interior}) → X c.1.1

/-- Read only the boundary variables disjoint from the active interior. -/
def exhaustionBoundaryRestrict {I C : Type*} {X : C → Type*}
    {foot : C → Finset I} {Λ interior : Finset I}
    (p : ExhaustionField X foot Λ) : ExhaustionBoundary X foot Λ interior :=
  fun c => p c.1

/-- Uniform tightness of all coordinate marginals implies tightness of the
joint laws on a countable product and compactness of their weak closure. -/
theorem countable_product_weak_compact_of_marginal_tight {C : Type*} [Countable C]
    {X : C → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, T2Space (X c)]
    [∀ c, SecondCountableTopology (X c)] [∀ c, MeasurableSpace (X c)]
    [∀ c, BorelSpace (X c)]
    (states : ℕ → ProbabilityMeasure (∀ c, X c))
    (hMarginal : ∀ c, IsTightMeasureSet (range fun n =>
      (states n : Measure (∀ c, X c)).map (fun p => p c))) :
    IsTightMeasureSet (range fun n => (states n : Measure (∀ c, X c))) ∧
      IsCompact (closure (range states)) := by
  let _ : Encodable C := Encodable.ofCountable C
  have hTight : IsTightMeasureSet (range fun n => (states n : Measure (∀ c, X c))) := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    let δ : ℝ≥0∞ := min ε 1
    have hδ : 0 < δ := lt_min hε zero_lt_one
    let budget (k : ℕ) : ℝ≥0∞ := δ * (2⁻¹ : ℝ≥0∞) ^ (k + 1)
    let share (c : C) := budget (Encodable.encode c)
    have hShare (c : C) : 0 < share c :=
      ENNReal.mul_pos_iff.mpr ⟨hδ, ENNReal.pow_pos (by simp) _⟩
    have hSum : (∑' c, share c) ≤ ε := by
      calc
        _ ≤ ∑' k, budget k := tsum_comp_le_tsum_of_injective Encodable.encode_injective budget
        _ = δ := by
          simp only [budget, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one,
            ENNReal.one_sub_inv_two, inv_inv]
          rw [ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one]
        _ ≤ ε := min_le_left _ _
    have hCompacts (c : C) := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (hMarginal c)) (share c) (hShare c)
    choose K hK hBudget using hCompacts
    let box := univ.pi K
    refine ⟨box, isCompact_univ_pi hK, ?_⟩
    rintro μ ⟨n, rfl⟩
    let tail (c : C) : Set (∀ c, X c) := (fun p => p c) ⁻¹' (K c)ᶜ
    have hOutside : boxᶜ ⊆ ⋃ c, tail c := by
      intro p hp
      change p ∉ univ.pi K at hp
      rw [mem_univ_pi] at hp
      push Not at hp
      exact mem_iUnion.mpr hp
    have hTail (c : C) : (states n : Measure (∀ c, X c)) (tail c) ≤ share c := by
      have hm : MeasurableSet (K c)ᶜ := (hK c).isClosed.measurableSet.compl
      have h := hBudget c ((states n : Measure (∀ c, X c)).map (fun p => p c)) (mem_range_self n)
      rwa [Measure.map_apply (measurable_pi_apply c) hm] at h
    exact ((measure_mono hOutside).trans (measure_iUnion_le tail)).trans
      ((tsum_le_tsum hTail).trans hSum)
  refine ⟨hTight, isCompact_closure_of_isTightMeasureSet ?_⟩
  convert hTight using 1
  ext μ
  simp

/-- When the interiors exhaust the sites, every fixed finite coordinate
window eventually intertwines with the full product gauge action. -/
theorem exhaustion_fill_eventually_intertwines {I C G : Type*} {X : C → Type*}
    [∀ c, MeasurableSpace (X c)] (foot : C → Finset I)
    (Λ interior : ℕ → Finset I) (hSub : ∀ n, interior n ⊆ Λ n)
    (hExhaust : ∀ x : I, ∀ᶠ n in atTop, x ∈ interior n)
    (exterior : ℕ → ∀ c, X c) (rot : I → G → (c : C) → X c ≃ᵐ X c)
    (x : I) (window : Finset C) :
    ∀ᶠ n in atTop, ∀ (b : G) (p : ExhaustionField X foot (Λ n)),
      window.restrict (exhaustionFill foot (Λ n) (exterior n)
        (exhaustionInteriorGauge foot (Λ n) (interior n) rot x b p)) =
      window.restrict (fun c => rot x b c (exhaustionFill foot (Λ n) (exterior n) p c)) := by
  have hWindow : ∀ᶠ n in atTop, ∀ c ∈ window, foot c ⊆ Λ n := by
    apply (eventually_all_finset window).2
    intro c _
    exact ((eventually_all_finset (foot c)).2 (fun y _ => hExhaust y)).mono
      (fun n hn y hy => hSub n (hn y hy))
  filter_upwards [hExhaust x, hWindow] with n hx hW
  intro b p
  funext c
  have hc := hW c.1 c.2
  simp [exhaustionFill, exhaustionInteriorGauge, hx, hc,
    MeasurableEquiv.piCongrRight]

/-- An arbitrary boundary log-weight on coordinates disjoint from the
interior is invariant under any active interior rotation. -/
theorem exhaustion_boundary_gauge_invariant {I C G : Type*} {X : C → Type*}
    [∀ c, MeasurableSpace (X c)] (foot : C → Finset I) (Λ interior : Finset I)
    (rot : I → G → (c : C) → X c ≃ᵐ X c)
    (hLocal : ∀ x b c, x ∉ foot c → ∀ y : X c, rot x b c y = y)
    (boundary : ExhaustionBoundary X foot Λ interior → ℝ)
    (x : I) (b : G) (p : ExhaustionField X foot Λ) :
    boundary (exhaustionBoundaryRestrict (interior := interior)
      (exhaustionInteriorGauge foot Λ interior rot x b p)) =
    boundary (exhaustionBoundaryRestrict (interior := interior) p) := by
  by_cases hx : x ∈ interior
  · congr 1
    funext c
    have hc : x ∉ foot c.1.1 := fun h => (Finset.disjoint_left.mp c.2 h) hx
    simpa [exhaustionBoundaryRestrict, exhaustionInteriorGauge, hx, MeasurableEquiv.piCongrRight] using
      hLocal x b c.1.1 hc (p c.1)
  · simp [exhaustionInteriorGauge, hx]

/-- The finite log weight includes an arbitrary functional of the
boundary coordinates disjoint from the active interior. -/
def exhaustionLogWeight {I C : Type*} {X : C → Type*} {foot : C → Finset I}
    {Λ interior : Finset I} (bulk source : ExhaustionField X foot Λ → ℝ)
    (boundary : ExhaustionBoundary X foot Λ interior → ℝ)
    (p : ExhaustionField X foot Λ) : ℝ :=
  bulk p + source p + boundary (exhaustionBoundaryRestrict (interior := interior) p)

/-- Under an arbitrary lattice exhaustion with arbitrary exterior values,
coordinate tightness yields weak accumulation laws. Each is invariant at
every fixed local site and satisfies the integrable Haar cancellation rule. -/
theorem elitzur_lattice_exhaustion_weak_limit {I C G : Type*} [Countable C] [MeasurableSpace G]
    {X : C → Type*} [∀ c, TopologicalSpace (X c)] [∀ c, TopologicalSpace.MetrizableSpace (X c)]
    [∀ c, SecondCountableTopology (X c)] [∀ c, MeasurableSpace (X c)] [∀ c, BorelSpace (X c)]
    (haar : Measure G) [IsProbabilityMeasure haar] (foot : C → Finset I)
    (Λ interior : ℕ → Finset I) (hSub : ∀ n, interior n ⊆ Λ n)
    (hExhaust : ∀ x : I, ∀ᶠ n in atTop, x ∈ interior n)
    (exterior : ℕ → ∀ c, X c) (rot : I → G → (c : C) → X c ≃ᵐ X c)
    (hLocal : ∀ x b c, x ∉ foot c → ∀ y : X c, rot x b c y = y)
    (hCont : ∀ x b c, Continuous (rot x b c))
    (hAction : ∀ x c, Measurable (fun p : G × X c => rot x p.1 c p.2))
    (base : ∀ n, Measure (ExhaustionField X foot (Λ n))) [∀ n, IsProbabilityMeasure (base n)]
    (bulk source : ∀ n, ExhaustionField X foot (Λ n) → ℝ)
    (boundary : ∀ n, ExhaustionBoundary X foot (Λ n) (interior n) → ℝ)
    (hL : ∀ n, Measurable (exhaustionLogWeight (bulk n) (source n) (boundary n)))
    (hWeight : ∀ n, Integrable (fun p => Real.exp (exhaustionLogWeight (bulk n) (source n) (boundary n) p))
      (base n))
    (hReference : ∀ n x b, x ∈ interior n →
      MeasurePreserving (exhaustionInteriorGauge foot (Λ n) (interior n) rot x b) (base n) (base n))
    (hBulk : ∀ n x b p, x ∈ interior n →
      bulk n (exhaustionInteriorGauge foot (Λ n) (interior n) rot x b p) = bulk n p)
    (hSource : ∀ x b (ε : ℝ), 0 < ε →
      Tendsto (fun n => ((base n).tilted (exhaustionLogWeight (bulk n) (source n) (boundary n))).real
        {p | ε ≤ |source n ((exhaustionInteriorGauge foot (Λ n) (interior n) rot x b).symm p) -
          source n p|}) atTop (𝓝 0))
    (hTight : ∀ c, IsTightMeasureSet (range fun n =>
      ((base n).tilted (exhaustionLogWeight (bulk n) (source n) (boundary n))).map
        (fun p => exhaustionFill foot (Λ n) (exterior n) p c))) :
    ∃ states : ℕ → ProbabilityMeasure (∀ c, X c),
      (∀ n, (states n : Measure (∀ c, X c)) =
        ((base n).tilted (exhaustionLogWeight (bulk n) (source n) (boundary n))).map
          (exhaustionFill foot (Λ n) (exterior n))) ∧
      IsTightMeasureSet (range fun n => (states n : Measure (∀ c, X c))) ∧
      (∃ (ω : ProbabilityMeasure (∀ c, X c)) (φ : ℕ → ℕ),
        StrictMono φ ∧ Tendsto (states ∘ φ) atTop (𝓝 ω)) ∧
      ∀ (ω : ProbabilityMeasure (∀ c, X c)) (φ : ℕ → ℕ), StrictMono φ →
        Tendsto (states ∘ φ) atTop (𝓝 ω) →
        ∀ x : I,
          (∀ b, MeasurePreserving (fun p : ∀ c, X c => fun c => rot x b c (p c))
            (ω : Measure (∀ c, X c)) (ω : Measure (∀ c, X c))) ∧
          ∀ F : (∀ c, X c) → ℝ, Integrable F (ω : Measure (∀ c, X c)) →
            (∀ᵐ p ∂(ω : Measure (∀ c, X c)), (∫ b, F (fun c => rot x b c (p c)) ∂haar) = 0) →
            (∫ p, F p ∂(ω : Measure (∀ c, X c))) = 0 := by
  let Y := ∀ c, X c
  let W n := exhaustionLogWeight (bulk n) (source n) (boundary n)
  let embed n := exhaustionFill foot (Λ n) (exterior n)
  let T (x : I) (b : G) (n : ℕ) := exhaustionInteriorGauge foot (Λ n) (interior n) rot x b
  let act (x : I) (b : G) (p : Y) : Y := fun c => rot x b c (p c)
  have hEmb (n : ℕ) : Measurable (embed n) := by
    apply measurable_pi_iff.mpr
    intro c
    by_cases hc : foot c ⊆ Λ n
    · simpa only [embed, exhaustionFill, dite_eq_left hc] using
        (measurable_pi_apply (⟨c, hc⟩ : {c : C // foot c ⊆ Λ n}))
    · simpa only [embed, exhaustionFill, dite_eq_right hc] using
        (measurable_const : Measurable (fun _ : ExhaustionField X foot (Λ n) => exterior n c))
  have hRef (x : I) (b : G) (n : ℕ) : MeasurePreserving (T x b n) (base n) (base n) := by
    by_cases hx : x ∈ interior n
    · exact hReference n x b hx
    · rw [show T x b n = MeasurableEquiv.refl _ by simp [T, exhaustionInteriorGauge, hx]]
      exact MeasurePreserving.id (base n)
  have hAct (x : I) : Measurable (fun z : G × Y => act x z.1 z.2) := by
    apply measurable_pi_iff.mpr
    intro c
    exact (hAction x c).comp (measurable_fst.prodMk ((measurable_pi_apply c).comp measurable_snd))
  have hActCont (x : I) (b : G) : Continuous (act x b) :=
    continuous_pi fun c => (hCont x b c).comp (continuous_apply c)
  have hLog (x : I) (b : G) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => ((base n).tilted (W n)).real
        {p | ε ≤ |W n ((T x b n).symm p) - W n p|}) atTop (𝓝 0) := by
    refine (hSource x b ε hε).congr' (Eventually.of_forall fun n => ?_)
    apply congrArg (((base n).tilted (W n)).real)
    ext p
    have hB : bulk n ((T x b n).symm p) = bulk n p := by
      by_cases hx : x ∈ interior n
      · have h := hBulk n x b ((T x b n).symm p) hx
        change bulk n (T x b n ((T x b n).symm p)) = _ at h
        rw [MeasurableEquiv.apply_symm_apply] at h
        exact h.symm
      · simp [T, exhaustionInteriorGauge, hx]
    have hD := exhaustion_boundary_gauge_invariant foot (Λ n) (interior n) rot hLocal
      (boundary n) x b ((T x b n).symm p)
    change boundary n (exhaustionBoundaryRestrict (interior := interior n)
      (T x b n ((T x b n).symm p))) = _ at hD
    rw [MeasurableEquiv.apply_symm_apply] at hD
    change (ε ≤ |source n ((T x b n).symm p) - source n p|) ↔
      (ε ≤ |W n ((T x b n).symm p) - W n p|)
    rw [show W n ((T x b n).symm p) - W n p = source n ((T x b n).symm p) - source n p by
      dsimp only [W, exhaustionLogWeight]
      rw [hB, ← hD]
      ring]
  let finite (n : ℕ) := (base n).tilted (W n)
  let states (n : ℕ) : ProbabilityMeasure Y :=
    ⟨(finite n).map (embed n),
      (Measure.isProbabilityMeasure_map_iff (hEmb n).aemeasurable).mpr (isProbabilityMeasure_tilted (hWeight n))⟩
  have hStates (n : ℕ) : (states n : Measure Y) = (finite n).map (embed n) := rfl
  have hMarg (c : C) :
      IsTightMeasureSet (range fun n => (states n : Measure Y).map (fun p => p c)) := by
    have eq (n : ℕ) : (states n : Measure Y).map (fun p => p c) =
        (finite n).map (fun p => embed n p c) := by
      rw [hStates, Measure.map_map (measurable_pi_apply c) (hEmb n)]
      rfl
    simp_rw [eq]
    exact hTight c
  obtain ⟨hTightClosure, hCompact⟩ := countable_product_weak_compact_of_marginal_tight states hMarg
  let project (w : Finset C) : C(Y, ((c : w) → X c.1)) :=
    ⟨w.restrict, continuous_pi fun c => continuous_apply c.1⟩
  let test (F : Y →ᵇ ℝ) : Prop := ∃ (w : Finset C) (A : ((c : w) → X c.1) →ᵇ ℝ),
    F = A.compContinuous (project w)
  have hDetermine (σ τ : ProbabilityMeasure Y) (hEq : ∀ F : Y →ᵇ ℝ, test F →
      (∫ p, F p ∂(σ : Measure Y)) = ∫ p, F p ∂(τ : Measure Y)) : σ = τ := by
    apply ProbabilityMeasure.toMeasure_injective
    let margins (w : Finset C) := (σ : Measure Y).map w.restrict
    have hσ : IsProjectiveLimit (σ : Measure Y) margins := fun _ => rfl
    have hτ : IsProjectiveLimit (τ : Measure Y) margins := by
      intro w
      apply ext_of_forall_integral_eq_of_IsFiniteMeasure
      intro F
      have hM : Measurable w.restrict := (project w).continuous.measurable
      rw [integral_map hM.aemeasurable F.continuous.aestronglyMeasurable]
      change _ = ∫ p, F p ∂((σ : Measure Y).map w.restrict)
      rw [integral_map hM.aemeasurable F.continuous.aestronglyMeasurable]
      exact (hEq (F.compContinuous (project w)) ⟨w, F, rfl⟩).symm
    exact hσ.unique hτ
  have hInter (x : I) (b : G) (F : Y →ᵇ ℝ) (hF : test F) :
      Tendsto (fun n => ∫ p, |F (embed n (T x b n p)) - F (act x b (embed n p))| ∂finite n) atTop
        (𝓝 0) := by
    obtain ⟨w, A, rfl⟩ := hF
    apply tendsto_const_nhds.congr'
    filter_upwards [exhaustion_fill_eventually_intertwines foot Λ interior hSub hExhaust exterior rot x w]
      with n hn
    symm
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun p => ?_
    change |A (w.restrict (embed n (T x b n p))) - A (w.restrict (act x b (embed n p)))| = 0
    rw [hn b p, sub_self, abs_zero]
  refine ⟨states, hStates, hTightClosure, ?_, ?_⟩
  · obtain ⟨ω, _, φ, hφ, hw⟩ := hCompact.tendsto_subseq
      (fun n => subset_closure (mem_range_self n))
    exact ⟨ω, φ, hφ, hw⟩
  · intro ω φ hφ hw x
    exact gibbs_log_probability_weak_limit_invariant haar base W (T x) hL
      hWeight (hRef x) (hLog x) embed hEmb (act x) (hActCont x) (hAct x) test hDetermine
      (hInter x) states hStates ω φ hφ hw

end Coelestis.QuantumFieldTheory
