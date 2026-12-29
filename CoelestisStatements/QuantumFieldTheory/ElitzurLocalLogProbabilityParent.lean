import CoelestisStatements.QuantumFieldTheory.ElitzurRadialJointLimitParent

/-!
# QF-29 · Small local log-weight changes in Gibbs probability

A local transformation preserving the reference probability changes the
tilted law by a positive density ratio with unit mean. The Gibbs probability
of a large logarithmic change controls its total variation from one. This
criterion passes to local symmetry and Haar cancellation in weak limits
through asymptotically intertwining observations.
QF-29.36–39. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction ContinuousMap

namespace Coelestis.QuantumFieldTheory

/-- Probability-small log-weight changes imply total-variation convergence.
The displayed L¹ density discrepancy bounds the expectation difference
uniformly over all bounded measurable probes on each finite space. -/
theorem gibbs_local_log_change_total_variation {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (base : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (base n)]
    (L : ∀ n, Ω n → ℝ) (T : ∀ n, Ω n ≃ᵐ Ω n)
    (hL : ∀ n, Measurable (L n))
    (hInv : ∀ n, MeasurePreserving (T n) (base n) (base n))
    (hWeight : ∀ n, Integrable (fun p => Real.exp (L n p)) (base n))
    (hProb : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ((base n).tilted (L n)).real
        {p | ε ≤ |L n ((T n).symm p) - L n p|}) atTop (𝓝 0)) :
    let Δ := fun n => ∫ p, |Real.exp (L n ((T n).symm p) - L n p) - 1| ∂((base n).tilted (L n))
    Tendsto Δ atTop (𝓝 0) ∧
    ∀ n (F : Ω n → ℝ) (M : ℝ), 0 ≤ M → Measurable F → (∀ p, |F p| ≤ M) →
      |(∫ p, F (T n p) ∂((base n).tilted (L n))) -
        ∫ p, F p ∂((base n).tilted (L n))| ≤ M * Δ n := by
  sorry

/-- Probability-small local log-weight changes pass to every weak limit
through asymptotically intertwined measure-determining observations.
The configuration space may be noncompact. -/
theorem gibbs_log_probability_weak_limit_invariant
    {G X : Type*} [MeasurableSpace G] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (haar : Measure G) [IsProbabilityMeasure haar]
    (base : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (base n)]
    (L : ∀ n, Ω n → ℝ) (T : G → ∀ n, Ω n ≃ᵐ Ω n)
    (hL : ∀ n, Measurable (L n))
    (hWeight : ∀ n, Integrable (fun p => Real.exp (L n p)) (base n))
    (hInv : ∀ b n, MeasurePreserving (T b n) (base n) (base n))
    (hProb : ∀ b (ε : ℝ), 0 < ε →
      Tendsto (fun n => ((base n).tilted (L n)).real
        {p | ε ≤ |L n ((T b n).symm p) - L n p|}) atTop (𝓝 0))
    (embed : ∀ n, Ω n → X) (hEmbed : ∀ n, Measurable (embed n))
    (act : G → X → X) (hCont : ∀ b, Continuous (act b))
    (hAct : Measurable (fun z : G × X => act z.1 z.2))
    (test : (X →ᵇ ℝ) → Prop)
    (hDetermine : ∀ (σ τ : ProbabilityMeasure X),
      (∀ F : X →ᵇ ℝ, test F →
        (∫ p, F p ∂(σ : Measure X)) = ∫ p, F p ∂(τ : Measure X)) → σ = τ)
    (hIntertwine : ∀ b (F : X →ᵇ ℝ), test F →
      Tendsto (fun n => ∫ p, |F (embed n (T b n p)) - F (act b (embed n p))|
        ∂((base n).tilted (L n))) atTop (𝓝 0))
    (states : ℕ → ProbabilityMeasure X)
    (hStates : ∀ n, (states n : Measure X) = ((base n).tilted (L n)).map (embed n))
    (ω : ProbabilityMeasure X) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hWeak : Tendsto (states ∘ φ) atTop (𝓝 ω)) :
    (∀ b, MeasurePreserving (act b) (ω : Measure X) (ω : Measure X)) ∧
    ∀ (F : X → ℝ), Integrable F (ω : Measure X) →
      (∀ᵐ p ∂(ω : Measure X), (∫ b, F (act b p) ∂haar) = 0) →
      (∫ p, F p ∂(ω : Measure X)) = 0 := by
  sorry

/-- The logarithmic weight in the unbounded radial site-source Gibbs law. -/
noncomputable def radialHiggsSiteSourceLog {g : GaugeGroup} {l : ℕ+} (P : g.image →ᵇ ℝ)
    (β h κ lam : ℝ) (p : RadialHiggsVolume g l) : ℝ :=
  -β * wilsonEnergy p.1 + radialHiggsAction κ lam p + h * radialHiggsSiteSource P p

/-- The extensive unbounded source meets the probability-small log-change
criterion for arbitrary chosen sites and local rotations. -/
theorem radial_higgs_site_source_log_change_in_probability {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (L : ℕ → ℕ+) (β κ lam h : ℕ → ℝ) (hSource : Tendsto h atTop (𝓝 0))
    (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U)
    (v : ∀ n, Site (L n)) (b : ℕ → g.image) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n =>
      let logW := radialHiggsSiteSourceLog (l := L n) P (β n) (h n) (κ n) (lam n)
      (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h n) (κ n) (lam n)).real
        {p | ε ≤ |logW (higgsLocalTransform (v n) (b n) p) - logW p|})
      atTop (𝓝 0) := by
  sorry

/-- Actual site-sourced radial Gibbs laws become locally invariant in total
variation as the source tends to zero, uniformly over bounded measurable
tests, with no restriction on the chosen sites, rotations or side lengths. -/
theorem radial_higgs_site_source_local_total_variation {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (L : ℕ → ℕ+) (β κ lam h : ℕ → ℝ) (hSource : Tendsto h atTop (𝓝 0))
    (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U)
    (v : ∀ n, Site (L n)) (b : ℕ → g.image) :
    let μ := fun n => radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h n) (κ n) (lam n)
    let Δ := fun n =>
      let logW := radialHiggsSiteSourceLog (l := L n) P (β n) (h n) (κ n) (lam n)
      ∫ p, |Real.exp (logW (higgsLocalTransform (v n) (b n)⁻¹ p) - logW p) - 1| ∂μ n
    Tendsto Δ atTop (𝓝 0) ∧
    ∀ n (F : RadialHiggsVolume g (L n) → ℝ) (M : ℝ), 0 ≤ M → Measurable F → (∀ p, |F p| ≤ M) →
      |(∫ p, F (higgsLocalTransform (v n) (b n) p) ∂μ n) - ∫ p, F p ∂μ n| ≤ M * Δ n := by
  sorry

end Coelestis.QuantumFieldTheory
