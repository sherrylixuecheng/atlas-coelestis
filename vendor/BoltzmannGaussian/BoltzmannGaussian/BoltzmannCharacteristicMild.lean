import BoltzmannGaussian.RawNonlinearSplit
import BoltzmannGaussian.CharacteristicMild

/-!
# Actual cutoff-Boltzmann characteristic mild equation

This module replaces the same-type spatial/velocity placeholder by an exact
phase-space mild-solution predicate.  Its frequency and gain contribution are
defined from the raw nonlinear collision operator.
-/

open MeasureTheory
open intervalIntegral

noncomputable section

namespace BoltzmannGaussian

/-- A phase-space characteristic representative with independent spatial and
velocity types. -/
structure KineticCharacteristicMildRepresentative (X V : Type*) where
  delta : ℝ
  lifespan : ℝ
  backward : ℝ → X → V → X
  initial : X → V → ℝ
  solution : ℝ → X → V → ℝ
  frequency : ℝ → X → V → ℝ
  gainContribution : ℝ → X → V → ℝ
  delta_pos : 0 < delta
  lifespan_nonneg : 0 ≤ lifespan
  solution_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) lifespan, ∀ x v, 0 ≤ solution t x v
  gain_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) lifespan, ∀ x v, 0 ≤ gainContribution t x v
  mild_identity : ∀ t ∈ Set.Icc (0 : ℝ) lifespan, ∀ x v,
    solution t x v =
      initial (backward t x v) v *
        Real.exp (-(∫ s in 0..t, frequency s (backward (t - s) x v) v) / delta) +
      gainContribution t x v

/-- The actual phase-space identity implies its characteristic lower bound. -/
theorem KineticCharacteristicMildRepresentative.lower
    {X V : Type*} (H : KineticCharacteristicMildRepresentative X V)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) H.lifespan) (x : X) (v : V) :
    H.initial (H.backward t x v) v *
        Real.exp (-(∫ s in 0..t, H.frequency s (H.backward (t - s) x v) v) /
          H.delta) ≤
      H.solution t x v := by
  rw [H.mild_identity t ht x v]
  exact le_add_of_nonneg_right (H.gain_nonneg t ht x v)

/-- Strict Gaussian contradiction directly for an independent phase space. -/
theorem kineticCharacteristicMildStrictQuadraticContradiction
    {X V : Type*} (H : KineticCharacteristicMildRepresentative X V)
    {r t : ℕ → ℝ} {x : ℕ → X} {v : ℕ → V} {lossCap : ℕ → ℝ}
    {initialError upperError lowerOrder : ℝ → ℝ} {ah ac : ℝ}
    (hgap : ah < ac)
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop)
    (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) H.lifespan)
    (hlowerOrder : Filter.Tendsto
      (fun y => lowerOrder y / y ^ (2 : ℝ)) Filter.atTop (nhds 0))
    (hlowerOrderEq : ∀ n,
      lowerOrder (r n) = initialError (r n) - upperError (r n) -
        lossCap n / H.delta)
    (hinit : ∀ n,
      Real.exp (-ah * r n ^ (2 : ℝ) + initialError (r n)) ≤
        H.initial (H.backward (t n) (x n) (v n)) (v n))
    (hloss : ∀ n,
      (∫ s in 0..t n,
        H.frequency s (H.backward (t n - s) (x n) (v n)) (v n)) ≤ lossCap n)
    (hupper : ∀ n,
      H.solution (t n) (x n) (v n) ≤
        Real.exp (-ac * r n ^ (2 : ℝ) + upperError (r n))) :
    False := by
  apply mildStrictQuadraticContradiction H.delta_pos hgap hr hlowerOrder
    hlowerOrderEq hinit hloss
  · intro n
    exact H.mild_identity (t n) (ht n) (x n) (v n)
  · intro n
    exact H.gain_nonneg (t n) (ht n) (x n) (v n)
  · exact hupper

/-- Raw nonlinear frequency sampled along one characteristic. -/
noncomputable def cutoffBoltzmannCharacteristicFrequency
    {X : Type*} (μv : Measure Velocity3) (μω : Measure Direction3)
    (γ : ℝ) (β : Direction3 → ℝ)
    (backward : ℝ → X → Velocity3 → X)
    (solution : ℝ → X → Velocity3 → ℝ)
    (t s : ℝ) (x : X) (v : Velocity3) : ℝ :=
  rawNonlinearFrequency μv μω γ β
    (solution s (backward (t - s) x v)) v

/-- Raw nonlinear gain sampled along one characteristic. -/
noncomputable def cutoffBoltzmannCharacteristicGain
    {X : Type*} (μv : Measure Velocity3) (μω : Measure Direction3)
    (γ : ℝ) (β : Direction3 → ℝ)
    (backward : ℝ → X → Velocity3 → X)
    (solution : ℝ → X → Velocity3 → ℝ)
    (t s : ℝ) (x : X) (v : Velocity3) : ℝ :=
  rawNonlinearGainOperator μv μω γ β
    (solution s (backward (t - s) x v)) v

/-- The actual Duhamel gain contribution, including attenuation from `s` to
`t`. -/
noncomputable def cutoffBoltzmannGainContribution
    {X : Type*} (μv : Measure Velocity3) (μω : Measure Direction3)
    (γ : ℝ) (β : Direction3 → ℝ) (delta : ℝ)
    (backward : ℝ → X → Velocity3 → X)
    (solution : ℝ → X → Velocity3 → ℝ)
    (t : ℝ) (x : X) (v : Velocity3) : ℝ :=
  (1 / delta) * ∫ s in 0..t,
    Real.exp (-(∫ q in s..t,
      cutoffBoltzmannCharacteristicFrequency μv μω γ β backward solution t q x v) /
        delta) *
      cutoffBoltzmannCharacteristicGain μv μω γ β backward solution t s x v

/-- Exact predicate for a nonnegative cutoff-Boltzmann mild solution.  Unlike
`CharacteristicMildRepresentative`, its frequency and gain are not arbitrary
fields. -/
structure CutoffBoltzmannMildSolution (X : Type*)
    (μv : Measure Velocity3) (μω : Measure Direction3)
    (γ : ℝ) (β : Direction3 → ℝ) where
  delta : ℝ
  lifespan : ℝ
  backward : ℝ → X → Velocity3 → X
  initial : X → Velocity3 → ℝ
  solution : ℝ → X → Velocity3 → ℝ
  delta_pos : 0 < delta
  lifespan_nonneg : 0 ≤ lifespan
  rate_nonneg : ∀ v vstar ω, 0 ≤ collisionRate γ β v vstar ω
  solution_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) lifespan, ∀ x v, 0 ≤ solution t x v
  mild_identity : ∀ t ∈ Set.Icc (0 : ℝ) lifespan, ∀ x v,
    solution t x v =
      initial (backward t x v) v *
        Real.exp (-(∫ s in 0..t,
          cutoffBoltzmannCharacteristicFrequency μv μω γ β backward solution t s x v) /
            delta) +
      cutoffBoltzmannGainContribution μv μω γ β delta backward solution t x v

/-- The actual raw Duhamel gain contribution is nonnegative. -/
theorem CutoffBoltzmannMildSolution.gainContribution_nonneg
    {X : Type*} {μv : Measure Velocity3} {μω : Measure Direction3}
    {γ : ℝ} {β : Direction3 → ℝ}
    (H : CutoffBoltzmannMildSolution X μv μω γ β)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) H.lifespan) (x : X) (v : Velocity3) :
    0 ≤ cutoffBoltzmannGainContribution μv μω γ β H.delta H.backward H.solution t x v := by
  unfold cutoffBoltzmannGainContribution
  apply mul_nonneg (div_nonneg zero_le_one H.delta_pos.le)
  apply intervalIntegral.integral_nonneg ht.1
  intro s hs
  apply mul_nonneg (Real.exp_pos _).le
  unfold cutoffBoltzmannCharacteristicGain
  apply rawNonlinearGainOperator_nonneg H.rate_nonneg
  intro w
  exact H.solution_nonneg s ⟨hs.1, hs.2.trans ht.2⟩ _ w

/-- Every actual raw cutoff mild solution canonically supplies the precise
phase-space representative used by Paper A. -/
noncomputable def CutoffBoltzmannMildSolution.toRepresentative
    {X : Type*} {μv : Measure Velocity3} {μω : Measure Direction3}
    {γ : ℝ} {β : Direction3 → ℝ}
    (H : CutoffBoltzmannMildSolution X μv μω γ β) :
    KineticCharacteristicMildRepresentative X Velocity3 where
  delta := H.delta
  lifespan := H.lifespan
  backward := H.backward
  initial := H.initial
  solution := H.solution
  frequency := fun s x v => rawNonlinearFrequency μv μω γ β (H.solution s x) v
  gainContribution := fun t x v =>
    cutoffBoltzmannGainContribution μv μω γ β H.delta H.backward H.solution t x v
  delta_pos := H.delta_pos
  lifespan_nonneg := H.lifespan_nonneg
  solution_nonneg := H.solution_nonneg
  gain_nonneg := fun _t ht x v => H.gainContribution_nonneg ht x v
  mild_identity := by
    intro t ht x v
    simpa [cutoffBoltzmannCharacteristicFrequency] using H.mild_identity t ht x v

/-- Paper A's strict obstruction specialized to the actual nonlinear cutoff
Boltzmann mild equation. -/
theorem cutoffBoltzmannMildStrictQuadraticContradiction
    {X : Type*} {μv : Measure Velocity3} {μω : Measure Direction3}
    {γ : ℝ} {β : Direction3 → ℝ}
    (H : CutoffBoltzmannMildSolution X μv μω γ β)
    {r t : ℕ → ℝ} {x : ℕ → X} {v : ℕ → Velocity3} {lossCap : ℕ → ℝ}
    {initialError upperError lowerOrder : ℝ → ℝ} {ah ac : ℝ}
    (hgap : ah < ac)
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop)
    (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) H.lifespan)
    (hlowerOrder : Filter.Tendsto
      (fun y => lowerOrder y / y ^ (2 : ℝ)) Filter.atTop (nhds 0))
    (hlowerOrderEq : ∀ n,
      lowerOrder (r n) = initialError (r n) - upperError (r n) -
        lossCap n / H.delta)
    (hinit : ∀ n,
      Real.exp (-ah * r n ^ (2 : ℝ) + initialError (r n)) ≤
        H.initial (H.backward (t n) (x n) (v n)) (v n))
    (hloss : ∀ n,
      (∫ s in 0..t n,
        rawNonlinearFrequency μv μω γ β
          (H.solution s (H.backward (t n - s) (x n) (v n))) (v n)) ≤ lossCap n)
    (hupper : ∀ n,
      H.solution (t n) (x n) (v n) ≤
        Real.exp (-ac * r n ^ (2 : ℝ) + upperError (r n))) :
    False := by
  exact kineticCharacteristicMildStrictQuadraticContradiction H.toRepresentative
    hgap hr ht hlowerOrder hlowerOrderEq hinit hloss hupper

end BoltzmannGaussian
