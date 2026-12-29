import Coelestis.QuantumFieldTheory.HiggsElitzurRadialMode
import Coelestis.QuantumFieldTheory.HaarGaugeSourceRemoval
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# QF-29 · Radial matter thermodynamic accumulation and source removal

The common configuration space has a compact metric component and countably
many real radial coordinates. Uniform finite first-moment bounds for each
coordinate give tightness by Markov's inequality on a compact product box.
For embedded finite-volume radial Higgs laws this produces actual weak
thermodynamic accumulation states at each requested source. The existing
volume-uniform extensive-source estimate passes to every such state. Along
sources tending to zero it forces the expectation of every bounded continuous
Haar-centred observable to vanish, including at every subsequent weak
accumulation state. The embedding, coordinate moment bounds and identification
with the finite-volume laws are explicit inputs.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Coelestis.QuantumFieldTheory

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Sitewise first-moment bounds control the weak closure of a family of laws
on a compact component times a countable real product. -/
theorem elitzur_radial_moment_weak_compact {I : Type*}
    (states : I → ProbabilityMeasure (K × (ℕ → ℝ))) (C : ℕ → ℝ≥0)
    (hMoment : ∀ i k, (∫⁻ x, ENNReal.ofReal |x.2 k| ∂(states i : Measure (K × (ℕ → ℝ)))) ≤ C k) :
    IsCompact (closure (range states)) := by
  apply isCompact_closure_of_isTightMeasureSet
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr ?_
  intro ε hε
  let δ : ℝ≥0∞ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  let share := fun k : ℕ => δ * (2⁻¹ : ℝ≥0∞) ^ (k + 1)
  have hShare (k : ℕ) : 0 < share k := by
    exact ENNReal.mul_pos_iff.mpr ⟨hδ, ENNReal.pow_pos (by simp) _⟩
  have hShares : (∑' k, share k) = δ := by
    simp only [share, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one,
      ENNReal.one_sub_inv_two, inv_inv]
    rw [ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one]
  have hRadius (k : ℕ) : ∃ r : ℕ, (C k : ℝ≥0∞) / share k < (r : ℝ≥0∞) :=
    ENNReal.exists_nat_gt (ENNReal.div_ne_top ENNReal.coe_ne_top (hShare k).ne')
  choose radius hradius using hRadius
  have hRadiusPos (k : ℕ) : (0 : ℝ≥0∞) < radius k :=
    lt_of_le_of_lt zero_le (hradius k)
  let boxes := fun k : ℕ => Icc (-(radius k : ℝ)) (radius k : ℝ)
  let B : Set (K × (ℕ → ℝ)) := univ ×ˢ (univ.pi boxes)
  refine ⟨B, isCompact_univ.prod (isCompact_univ_pi fun _ => isCompact_Icc), ?_⟩
  rintro _ ⟨μ, ⟨i, rfl⟩, rfl⟩
  let F := fun k (x : K × (ℕ → ℝ)) => ENNReal.ofReal |x.2 k|
  let T := fun k => {x | (radius k : ℝ≥0∞) ≤ F k x}
  have hOutside : Bᶜ ⊆ ⋃ k, T k := by
    intro x hx
    by_contra hn
    apply hx
    refine ⟨trivial, ?_⟩
    intro k _
    have hk : ¬ (radius k : ℝ≥0∞) ≤ ENNReal.ofReal |x.2 k| :=
      fun ht => hn (mem_iUnion.mpr ⟨k, ht⟩)
    have hAbs : |x.2 k| ≤ (radius k : ℝ) := by
      by_contra habs
      apply hk
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (le_of_not_ge habs)
    exact abs_le.mp hAbs
  have hTail (k : ℕ) : (states i : Measure (K × (ℕ → ℝ))) (T k) ≤ share k := by
    have hMeas : Measurable (F k) :=
      ENNReal.measurable_ofReal.comp (((measurable_pi_apply k).comp measurable_snd).abs)
    have hr0 : (radius k : ℝ≥0∞) ≠ 0 := (hRadiusPos k).ne'
    have hrt : (radius k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    calc
      _ ≤ (∫⁻ x, F k x ∂(states i : Measure (K × (ℕ → ℝ)))) / (radius k : ℝ≥0∞) :=
        meas_ge_le_lintegral_div hMeas.aemeasurable hr0 hrt
      _ ≤ (C k : ℝ≥0∞) / (radius k : ℝ≥0∞) :=
        ENNReal.div_le_div_right (hMoment i k) _
      _ ≤ share k := ENNReal.div_le_of_le_mul (by
        have hscaled := (ENNReal.div_lt_iff (.inl (hShare k).ne') (.inr ENNReal.coe_ne_top)).mp
          (hradius k)
        simpa only [mul_comm] using hscaled.le)
  calc
    _ ≤ (states i : Measure (K × (ℕ → ℝ))) (⋃ k, T k) := measure_mono hOutside
    _ ≤ ∑' k, (states i : Measure (K × (ℕ → ℝ))) (T k) := measure_iUnion_le T
    _ ≤ ∑' k, share k := tsum_le_tsum hTail
    _ = δ := hShares
    _ ≤ ε := min_le_left _ _

/-- The embedded finite-volume radial Higgs laws have weak accumulation states
at each fixed source. Every choice of those states has vanishing Haar-centred
expectations as the sources go to zero. Its weakly convergent subsequences
produce zero-source accumulation states with the same vanishing property. -/
theorem radial_higgs_elitzur_thermodynamic_parent {g : GaugeGroup}
    [MulAction g.image (K × (ℕ → ℝ))]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β κ lam h : ℕ → ℝ)
    (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hLam : ∀ n, 0 < lam n) (hSource : Tendsto h atTop (𝓝 0))
    (embed : ∀ n, Configuration g (L n) × (Site (L n) → RadialHiggsValue g) → K × (ℕ → ℝ))
    (hEmbed : ∀ n a p, embed n (higgsLocalTransform (v n) a p) = a • embed n p)
    (hMeas : ∀ n, Measurable (embed n))
    (states : ℕ → ℕ → ProbabilityMeasure (K × (ℕ → ℝ)))
    (hLaw : ∀ j n (A : (K × (ℕ → ℝ)) →ᵇ ℝ),
      (∫ x, A x ∂(states j n : Measure (K × (ℕ → ℝ)))) =
        higgsSourcedExpectation ν (radialHiggsMeasure ν τ) (β n) (h j)
          (radialHiggsAction (κ n) (lam n)) (fun p => wilsonLinkSource p.1) (A ∘ embed n))
    (C : ℕ → ℝ≥0)
    (hMoment : ∀ j n k, (∫⁻ x, ENNReal.ofReal |x.2 k| ∂(states j n : Measure (K × (ℕ → ℝ)))) ≤ C k) :
    let Acc := fun j (ω : ProbabilityMeasure (K × (ℕ → ℝ))) =>
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (L (φ n) : ℕ)) atTop atTop ∧
        Tendsto (states j ∘ φ) atTop (𝓝 ω)
    (∀ j, ∃ ω, Acc j ω) ∧
    ∀ (ω : ℕ → ProbabilityMeasure (K × (ℕ → ℝ))), (∀ j, Acc j (ω j)) →
      (∀ A : (K × (ℕ → ℝ)) →ᵇ ℝ, (∀ x, (∫ a, A (a • x) ∂ν) = 0) →
        Tendsto (fun j => ∫ x, A x ∂(ω j : Measure (K × (ℕ → ℝ)))) atTop (𝓝 0)) ∧
      (∃ (ω₀ : ProbabilityMeasure (K × (ℕ → ℝ))) (ψ : ℕ → ℕ),
        StrictMono ψ ∧ Tendsto (ω ∘ ψ) atTop (𝓝 ω₀)) ∧
      ∀ (ω₀ : ProbabilityMeasure (K × (ℕ → ℝ))) (ψ : ℕ → ℕ), StrictMono ψ →
        Tendsto (ω ∘ ψ) atTop (𝓝 ω₀) →
        ∀ A : (K × (ℕ → ℝ)) →ᵇ ℝ, (∀ x, (∫ a, A (a • x) ∂ν) = 0) →
          (∫ x, A x ∂(ω₀ : Measure (K × (ℕ → ℝ)))) = 0 := by
  let Ω := K × (ℕ → ℝ)
  letI : TopologicalSpace.SeparableSpace K :=
    TopologicalSpace.isSeparable_univ_iff.mp (isCompact_univ : IsCompact (univ : Set K)).isSeparable
  letI : SecondCountableTopology K := UniformSpace.secondCountable_of_separable K
  let S : Set (ProbabilityMeasure Ω) := closure (range fun p : ℕ × ℕ => states p.1 p.2)
  have hCompact : IsCompact S :=
    elitzur_radial_moment_weak_compact (fun p : ℕ × ℕ => states p.1 p.2) C
      (fun p k => hMoment p.1 p.2 k)
  have hMem (j n : ℕ) : states j n ∈ S := subset_closure ⟨(j, n), rfl⟩
  refine ⟨fun j => ?_, ?_⟩
  · obtain ⟨ω, _, φ, hφ, hLim⟩ := hCompact.tendsto_subseq (hMem j)
    exact ⟨ω, φ, hφ, hVolume.comp hφ.tendsto_atTop, hLim⟩
  intro ω hω
  have hStates (j : ℕ) : ω j ∈ S := by
    obtain ⟨φ, _, _, hφ⟩ := hω j
    exact isClosed_closure.mem_of_tendsto hφ (Eventually.of_forall fun n => hMem j (φ n))
  have hVanish (A : Ω →ᵇ ℝ) (hCentered : ∀ x, (∫ a, A (a • x) ∂ν) = 0) :
      Tendsto (fun j => ∫ x, A x ∂(ω j : Measure Ω)) atTop (𝓝 0) := by
    let D := 16 * ((g.n + 1 : ℕ) : ℝ)
    let δ : ℕ → ℝ := fun j => |h j| * D
    have hδ : Tendsto δ atTop (𝓝 0) := by
      simpa [δ] using (hSource.abs.mul_const D)
    apply haar_gauge_source_limit _ δ ‖A‖ hδ
    intro j
    obtain ⟨φ, _, _, hφ⟩ := hω j
    have hExp := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ A
    apply le_of_tendsto hExp.abs
    refine Eventually.of_forall fun n => ?_
    let m := φ n
    change |∫ x, A x ∂(states j m : Measure Ω)| ≤ (Real.exp (δ j) - 1) * ‖A‖
    rw [hLaw j m A]
    exact radial_higgs_elitzur_extensive_source_bound (v m) ν τ
      (β m) (h j) (κ m) (lam m) (hLam m) (A ∘ embed m) ‖A‖
      (A.continuous.measurable.comp (hMeas m))
      (fun p => by simpa only [Function.comp_apply, Real.norm_eq_abs] using A.norm_coe_le_norm (embed m p))
      (fun p => by simpa only [Function.comp_apply, hEmbed m] using hCentered (embed m p))
  refine ⟨hVanish, ?_, ?_⟩
  · obtain ⟨ω₀, _, ψ, hψ, hLim⟩ := hCompact.tendsto_subseq hStates
    exact ⟨ω₀, ψ, hψ, hLim⟩
  · intro ω₀ ψ hψ hLim A hCentered
    have hExp := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hLim A
    exact tendsto_nhds_unique hExp ((hVanish A hCentered).comp hψ.tendsto_atTop)

end Coelestis.QuantumFieldTheory
