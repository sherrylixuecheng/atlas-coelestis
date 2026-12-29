import Coelestis.QuantumFieldTheory.ElitzurOpenCircleOrderedParent
import Mathlib.Data.Nat.Pairing

/-!
# QF-29 · Ordered weak limits on general lattice exhaustions

For the exact finite-volume Gibbs laws with finite coordinate footprints,
protected interiors and arbitrary exterior filling, coordinatewise tightness
gives weak thermodynamic accumulations at each source and weak accumulations
of every sequence selected from these. Joint probability-small local source
changes imply that every zero-source ordered accumulation is locally
gauge invariant and satisfies Haar cancellation for integrable probes.
QF-29.50. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace Coelestis.QuantumFieldTheory

/-- Along an arbitrary exhausting sequence of protected interiors, the Gibbs
laws at each fixed source have weak thermodynamic accumulation laws. With
uniform coordinate tightness over volumes and sources, every selection of
such laws has a weak accumulation. When the source tends to zero and its
local log change tends to zero in Gibbs probability jointly with volume,
each ordered accumulation has local gauge invariance and integrable Haar
cancellation. -/
theorem elitzur_lattice_exhaustion_ordered_limit {I C G : Type*} [Countable C] [MeasurableSpace G]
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
    (bulk : ∀ n, ExhaustionField X foot (Λ n) → ℝ)
    (source : ℝ → ∀ n, ExhaustionField X foot (Λ n) → ℝ)
    (boundary : ∀ n, ExhaustionBoundary X foot (Λ n) (interior n) → ℝ)
    (hL : ∀ t n, Measurable (exhaustionLogWeight (bulk n) (source t n) (boundary n)))
    (hWeight : ∀ t n, Integrable (fun p =>
      Real.exp (exhaustionLogWeight (bulk n) (source t n) (boundary n) p)) (base n))
    (hReference : ∀ n x b, x ∈ interior n →
      MeasurePreserving (exhaustionInteriorGauge foot (Λ n) (interior n) rot x b) (base n) (base n))
    (hBulk : ∀ n x b p, x ∈ interior n →
      bulk n (exhaustionInteriorGauge foot (Λ n) (interior n) rot x b p) = bulk n p)
    (hSource : ∀ x b (ε : ℝ), 0 < ε →
      Tendsto (fun tn : ℝ × ℕ =>
        ((base tn.2).tilted (exhaustionLogWeight (bulk tn.2) (source tn.1 tn.2)
          (boundary tn.2))).real
          {p | ε ≤ |source tn.1 tn.2
            ((exhaustionInteriorGauge foot (Λ tn.2) (interior tn.2) rot x b).symm p) -
              source tn.1 tn.2 p|}) (𝓝 (0 : ℝ) ×ˢ atTop) (𝓝 0))
    (hTight : ∀ c, IsTightMeasureSet (range fun tn : ℝ × ℕ =>
      ((base tn.2).tilted (exhaustionLogWeight (bulk tn.2) (source tn.1 tn.2) (boundary tn.2))).map
        (fun p => exhaustionFill foot (Λ tn.2) (exterior tn.2) p c))) :
    ∃ states : ℝ → ℕ → ProbabilityMeasure (∀ c, X c),
      (∀ t n, (states t n : Measure (∀ c, X c)) =
        ((base n).tilted (exhaustionLogWeight (bulk n) (source t n) (boundary n))).map
          (exhaustionFill foot (Λ n) (exterior n))) ∧
      let Acc := fun t (ω : ProbabilityMeasure (∀ c, X c)) =>
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (states t ∘ φ) atTop (𝓝 ω)
      (∀ t, ∃ ω, Acc t ω) ∧
      ∀ (h : ℕ → ℝ), Tendsto h atTop (𝓝 0) →
        ∀ (fixed : ℕ → ProbabilityMeasure (∀ c, X c)), (∀ j, Acc (h j) (fixed j)) →
          (∃ (ω : ProbabilityMeasure (∀ c, X c)) (ψ : ℕ → ℕ),
            StrictMono ψ ∧ Tendsto (fixed ∘ ψ) atTop (𝓝 ω)) ∧
          ∀ (ω : ProbabilityMeasure (∀ c, X c)) (ψ : ℕ → ℕ), StrictMono ψ →
            Tendsto (fixed ∘ ψ) atTop (𝓝 ω) →
            ∀ x : I,
              (∀ b, MeasurePreserving (fun p : ∀ c, X c => fun c => rot x b c (p c))
                (ω : Measure (∀ c, X c)) (ω : Measure (∀ c, X c))) ∧
              ∀ F : (∀ c, X c) → ℝ, Integrable F (ω : Measure (∀ c, X c)) →
                (∀ᵐ p ∂(ω : Measure (∀ c, X c)), (∫ b, F (fun c => rot x b c (p c)) ∂haar) = 0) →
                (∫ p, F p ∂(ω : Measure (∀ c, X c))) = 0 := by
  let Y := ∀ c, X c
  let _ : MetricSpace (ProbabilityMeasure Y) := TopologicalSpace.metrizableSpaceMetric _
  let finite (t : ℝ) (n : ℕ) :=
    (base n).tilted (exhaustionLogWeight (bulk n) (source t n) (boundary n))
  let embed (n : ℕ) := exhaustionFill foot (Λ n) (exterior n)
  have hEmb (n : ℕ) : Measurable (embed n) := by
    apply measurable_pi_iff.mpr
    intro c
    by_cases hc : foot c ⊆ Λ n
    · simpa only [embed, exhaustionFill, dite_eq_left hc] using
        (measurable_pi_apply (⟨c, hc⟩ : {c : C // foot c ⊆ Λ n}))
    · simpa only [embed, exhaustionFill, dite_eq_right hc] using
        (measurable_const : Measurable (fun _ : ExhaustionField X foot (Λ n) => exterior n c))
  let states (t : ℝ) (n : ℕ) : ProbabilityMeasure Y :=
    ⟨(finite t n).map (embed n), (Measure.isProbabilityMeasure_map_iff (hEmb n).aemeasurable).mpr
      (isProbabilityMeasure_tilted (hWeight t n))⟩
  have hMarginal (t : ℝ) (n : ℕ) (c : C) :
      (states t n : Measure Y).map (fun p => p c) = (finite t n).map (fun p => embed n p c) :=
    Measure.map_map (measurable_pi_apply c) (hEmb n)
  have hCompact (h : ℕ → ℝ) : ∃ K : Set (ProbabilityMeasure Y),
      IsCompact K ∧ ∀ j n, states (h j) n ∈ K := by
    let enumerated (k : ℕ) : ProbabilityMeasure Y := states (h (Nat.unpair k).1) (Nat.unpair k).2
    have hEnum (c : C) : IsTightMeasureSet
        (range fun k => (enumerated k : Measure Y).map (fun p => p c)) := by
      apply (hTight c).subset
      rintro _ ⟨k, rfl⟩
      exact ⟨(h (Nat.unpair k).1, (Nat.unpair k).2), (hMarginal _ _ c).symm⟩
    refine ⟨closure (range enumerated),
      (countable_product_weak_compact_of_marginal_tight enumerated hEnum).2, ?_⟩
    intro j n
    exact subset_closure ⟨Nat.pair j n, by simp [enumerated, Nat.unpair_pair]⟩
  refine ⟨states, fun _ _ => rfl, ?_, ?_⟩
  · intro t
    obtain ⟨K, hK, hRows⟩ := hCompact (fun _ => t)
    obtain ⟨ω, _, φ, hφ, hWeak⟩ := hK.tendsto_subseq (hRows 0)
    exact ⟨ω, φ, hφ, hWeak⟩
  · intro h hh fixed hFixed
    constructor
    · obtain ⟨K, hK, hRows⟩ := hCompact h
      have hMem (j : ℕ) : fixed j ∈ K := by
        obtain ⟨φ, _, hWeak⟩ := hFixed j
        exact hK.isClosed.mem_of_tendsto hWeak (Eventually.of_forall fun k => hRows j (φ k))
      obtain ⟨ω, _, ψ, hψ, hWeak⟩ := hK.tendsto_subseq hMem
      exact ⟨ω, ψ, hψ, hWeak⟩
    · intro ω ψ hψ hWeak
      obtain ⟨n, hn, hDiag⟩ := tendsto_diagonal_of_row_subsequences
        (fun j => states (h (ψ j))) (fixed ∘ ψ) ω (fun j => hFixed (ψ j)) hWeak
      have hnTop : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
      have hJoint : Tendsto (fun j => (h (ψ j), n j)) atTop (𝓝 (0 : ℝ) ×ˢ atTop) :=
        (hh.comp hψ.tendsto_atTop).prodMk hnTop
      have hDiagTight (c : C) : IsTightMeasureSet (range fun j =>
          (finite (h (ψ j)) (n j)).map (fun p => embed (n j) p c)) := by
        apply (hTight c).subset
        rintro _ ⟨j, rfl⟩
        exact ⟨(h (ψ j), n j), rfl⟩
      have hDiagSource (x : I) (b : G) (ε : ℝ) (hε : 0 < ε) :
          Tendsto (fun j : ℕ => (finite (h (ψ j)) (n j)).real
            {p | ε ≤ |source (h (ψ j)) (n j)
              ((exhaustionInteriorGauge foot (Λ (n j)) (interior (n j)) rot x b).symm p) -
                source (h (ψ j)) (n j) p|}) atTop (𝓝 0) := by
        simpa only [finite, Function.comp_def] using (hSource x b ε hε).comp hJoint
      obtain ⟨diag, hDiagLaw, _, _, hEvery⟩ := elitzur_lattice_exhaustion_weak_limit (X := X) haar foot
        (Λ ∘ n) (interior ∘ n) (fun j => hSub (n j)) (fun x => hnTop.eventually (hExhaust x))
        (exterior ∘ n) rot hLocal hCont hAction (fun j => base (n j)) (fun j => bulk (n j))
        (fun j => source (h (ψ j)) (n j)) (fun j => boundary (n j))
        (fun j => hL (h (ψ j)) (n j)) (fun j => hWeight (h (ψ j)) (n j))
        (fun j => hReference (n j)) (fun j => hBulk (n j))
        hDiagSource hDiagTight
      have hSame (j : ℕ) : diag j = states (h (ψ j)) (n j) :=
        ProbabilityMeasure.toMeasure_injective (hDiagLaw j)
      have hDiagWeak : Tendsto (diag ∘ id) atTop (𝓝 ω) := hDiag.congr (fun j => (hSame j).symm)
      exact hEvery ω id strictMono_id hDiagWeak

end Coelestis.QuantumFieldTheory
