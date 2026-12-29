import Coelestis.QuantumFieldTheory.ElitzurOpenCircleWilsonParent

/-!
# QF-29 · Ordered weak limits of the open U(1) Wilson ensemble

At every fixed source, compactness gives subsequential weak accumulation on
the bare-link space. For any zero-source sequence and any choices of these
fixed-source limits, the limit of a further weak subsequence can be
approximated by one joint volume and source sequence. The open-lattice
joint theorem then gives local gauge invariance and the single-link
Haar law for that same ordered limit.
QF-29.48–49. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open scoped Classical Topology ENNReal

namespace Coelestis.QuantumFieldTheory

/-- Limits of chosen row subsequential limits in a metric topology admit
a diagonal realization whose column indices tend to infinity. -/
theorem tendsto_diagonal_of_row_subsequences {X : Type*} [PseudoMetricSpace X]
    (laws : ℕ → ℕ → X) (fixed : ℕ → X) (limit : X)
    (hFixed : ∀ j, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (laws j ∘ φ) atTop (𝓝 (fixed j)))
    (hLimit : Tendsto fixed atTop (𝓝 limit)) :
    ∃ n : ℕ → ℕ, (∀ j, j ≤ n j) ∧ Tendsto (fun j => laws j (n j)) atTop (𝓝 limit) := by
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hExists (j : ℕ) : ∃ n, j ≤ n ∧ dist (laws j n) (fixed j) < ε j := by
    obtain ⟨φ, hφ, hφlim⟩ := hFixed j
    have hClose := Metric.tendsto_nhds.1 hφlim (ε j) (hε j)
    obtain ⟨k, hk, hNear⟩ := ((eventually_ge_atTop j).and hClose).exists
    exact ⟨φ k, hk.trans hφ.le_apply, hNear⟩
  choose n hn hClose using hExists
  refine ⟨n, hn, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hNear : Tendsto (fun j => dist (laws j (n j)) (fixed j)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun j => (hClose j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hDist := (tendsto_iff_dist_tendsto_zero.mp hLimit)
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun j => dist_triangle (laws j (n j)) (fixed j) limit)
  simpa only [add_zero] using hNear.add hDist

open private openU1Haar_probability openU1Log_continuous from
  Coelestis.QuantumFieldTheory.ElitzurOpenCircleWilsonParent

private theorem openU1Gibbs_probability (Λ : Finset OpenU1Site) (β t : ℝ) :
    IsProbabilityMeasure (openU1Gibbs Λ β t) := by
  let _ : IsProbabilityMeasure (openU1Reference Λ) := by
    unfold openU1Reference
    infer_instance
  have hW := openU1Log_continuous Λ β t
  have hInt : Integrable (fun u => Real.exp (openU1WilsonLog Λ β u + t * openU1LinkSource Λ u))
      (openU1Reference Λ) :=
    (Real.continuous_exp.comp hW).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact isProbabilityMeasure_tilted hInt

private theorem openU1Fill_measurable (Λ : Finset OpenU1Site) (outside : OpenU1Link → Circle) :
    Measurable (exhaustionFill openU1Foot Λ outside) := by
  apply measurable_pi_iff.mpr
  intro e
  by_cases he : openU1Foot e ⊆ Λ
  · simpa only [exhaustionFill, dite_eq_left he] using
      (measurable_pi_apply (⟨e, he⟩ : {e : OpenU1Link // openU1Foot e ⊆ Λ}))
  · simpa only [exhaustionFill, dite_eq_right he] using
      (measurable_const : Measurable (fun _ : OpenU1Field Λ => outside e))

/-- Every fixed-source bare-link family has thermodynamic weak accumulations.
For any choices of one such law at each vanishing source, every subsequent
weak accumulation preserves the local gauge rotations and has Haar law
and zero complex phase expectation on each individual link. -/
theorem open_u1_wilson_exhaustion_ordered_limit
    (Λ : ℕ → Finset OpenU1Site) (hExhaust : ∀ x, ∀ᶠ n in atTop, x ∈ Λ n)
    (exterior : ℕ → OpenU1Link → Circle) (β : ℕ → ℝ) :
    ∃ states : ℝ → ℕ → ProbabilityMeasure (OpenU1Link → Circle),
      (∀ t n, (states t n : Measure (OpenU1Link → Circle)) =
        (openU1Gibbs (Λ n) (β n) t).map (exhaustionFill openU1Foot (Λ n) (exterior n))) ∧
      let Acc := fun t (ω : ProbabilityMeasure (OpenU1Link → Circle)) =>
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (states t ∘ φ) atTop (𝓝 ω)
      (∀ t : ℝ, ∃ ω, Acc t ω) ∧
      ∀ (h : ℕ → ℝ), Tendsto h atTop (𝓝 0) →
        ∀ (fixed : ℕ → ProbabilityMeasure (OpenU1Link → Circle)), (∀ j, Acc (h j) (fixed j)) →
          (∃ (ω : ProbabilityMeasure (OpenU1Link → Circle)) (ψ : ℕ → ℕ),
            StrictMono ψ ∧ Tendsto (fixed ∘ ψ) atTop (𝓝 ω)) ∧
          ∀ (ω : ProbabilityMeasure (OpenU1Link → Circle)) (ψ : ℕ → ℕ), StrictMono ψ →
            Tendsto (fixed ∘ ψ) atTop (𝓝 ω) →
            (∀ x : OpenU1Site, ∀ b : Circle, MeasurePreserving
              (fun u : OpenU1Link → Circle => fun e => openU1Gauge x b e (u e))
              (ω : Measure (OpenU1Link → Circle)) (ω : Measure (OpenU1Link → Circle))) ∧
            ∀ e : OpenU1Link,
              (ω : Measure (OpenU1Link → Circle)).map (fun u => u e) = openU1Haar ∧
              (∫ u, ((u e : Circle) : ℂ) ∂(ω : Measure (OpenU1Link → Circle))) = 0 := by
  let Y := OpenU1Link → Circle
  let _ : MetricSpace (ProbabilityMeasure Y) := TopologicalSpace.metrizableSpaceMetric _
  let states (t : ℝ) (n : ℕ) : ProbabilityMeasure Y :=
    ⟨(openU1Gibbs (Λ n) (β n) t).map (exhaustionFill openU1Foot (Λ n) (exterior n)),
      (Measure.isProbabilityMeasure_map_iff (openU1Fill_measurable (Λ n) (exterior n)).aemeasurable).mpr
        (openU1Gibbs_probability (Λ n) (β n) t)⟩
  refine ⟨states, fun _ _ => rfl, ?_, ?_⟩
  · intro t
    obtain ⟨ω, _, φ, hφ, hWeak⟩ :=
      (isCompact_univ : IsCompact (univ : Set (ProbabilityMeasure Y))).tendsto_subseq
        (fun n : ℕ => Set.mem_univ (states t n))
    exact ⟨ω, φ, hφ, hWeak⟩
  · intro h hh fixed hFixed
    refine ⟨?_, ?_⟩
    · obtain ⟨ω, _, ψ, hψ, hWeak⟩ :=
        (isCompact_univ : IsCompact (univ : Set (ProbabilityMeasure Y))).tendsto_subseq
          (fun j : ℕ => Set.mem_univ (fixed j))
      exact ⟨ω, ψ, hψ, hWeak⟩
    · intro ω ψ hψ hWeak
      obtain ⟨n, hn, hDiag⟩ := tendsto_diagonal_of_row_subsequences
        (fun j => states (h (ψ j))) (fixed ∘ ψ) ω (fun j => hFixed (ψ j)) hWeak
      have hnTop : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
      obtain ⟨diag, hDiagLaw, _, hEvery⟩ :=
        open_u1_wilson_exhaustion_weak_limit (Λ ∘ n)
          (fun x => hnTop.eventually (hExhaust x)) (exterior ∘ n) (β ∘ n) (h ∘ ψ)
          (hh.comp hψ.tendsto_atTop)
      have hSame (j : ℕ) : diag j = states (h (ψ j)) (n j) :=
        ProbabilityMeasure.toMeasure_injective (hDiagLaw j)
      have hDiagWeak : Tendsto (diag ∘ id) atTop (𝓝 ω) :=
        hDiag.congr (fun j => (hSame j).symm)
      have hInv (x : OpenU1Site) (b : Circle) := (hEvery ω id strictMono_id hDiagWeak x).1 b
      exact ⟨hInv, open_u1_single_link_haar ω hInv⟩

end Coelestis.QuantumFieldTheory
