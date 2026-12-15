import BoltzmannGaussian.PaperAIntendedPreparedDatum
import BoltzmannGaussian.BoltzmannCharacteristicMild

/-! # Final Paper A application for the intended prepared datum -/

open MeasureTheory Filter Topology
noncomputable section
namespace BoltzmannGaussian

/-- The hot leading tail in the exact intended datum survives every correction
that is little-o relative to it along a supplied phase sequence. -/
theorem eventually_paperAIntendedPreparedDatum_hotTail
    {α ι : Type*} {J : ℕ} {l : Filter ι}
    {δ c AG : ℝ} {M G Φ : α → ℝ} {F : Fin J → α → ℝ}
    (z : ι → α) (hPhi : ∀ i, Φ (z i) = 0)
    (hleading : ∀ i, 0 < δ ^ 3 * c * G (z i))
    (hrelative : Tendsto (fun i =>
      (M (z i) + paperAFiniteHilbertCorrection δ F (z i)) /
        (δ ^ 3 * c * G (z i))) l (𝓝 0)) :
    ∀ᶠ i in l, δ ^ 3 * c * G (z i) / 2 ≤
      paperAIntendedPreparedDatum δ c AG M G Φ F (z i) := by
  have h := leadingTailSurvivesVanishingRelativeCorrection hleading hrelative
  filter_upwards [h] with i hi
  unfold paperAIntendedPreparedDatum massCorrectedRemainder
  rw [hPhi i]
  simp only [mul_zero, sub_zero]
  nlinarith

/-- Single theorem certifying unit mass, global nonnegativity, and genuine
non-equilibrium of the manuscript preparation. -/
theorem paperAIntendedPreparedDatum_certification
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {J : ℕ}
    (H : PaperAFiniteCoefficientDecayData α J)
    {δ c AG : ℝ} {M G Φ : α → ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc : 0 ≤ c)
    (hMInt : Integrable M μ) (hMmass : ∫ z, M z ∂μ = 1)
    (hFInt : ∀ j, Integrable (H.coefficient j) μ)
    (hFmass : ∀ j, ∫ z, H.coefficient j z ∂μ = 0)
    (hGInt : Integrable G μ) (hPhiInt : Integrable Φ μ)
    (hAG : ∫ z, G z ∂μ = AG) (hPhiMass : ∫ z, Φ z ∂μ = 1)
    (hM : ∀ z, 0 ≤ M z) (hG : ∀ z, 0 ≤ G z)
    (S : Set α) (hPhiOutside : ∀ z ∉ S, Φ z = 0)
    (hregion : ∀ z ∉ S,
      δ * (∑ j, H.constant j) * H.profile z ≤ M z ∨
      δ * (∑ j, H.constant j) * H.profile z ≤ δ ^ 3 * c * G z)
    {lower : α → ℝ} (hlower : ∀ z ∈ S, 0 < lower z)
    (hMlower : ∀ z ∈ S, lower z ≤ M z)
    (hpert : ∀ z ∈ S,
      |paperAFiniteHilbertCorrection δ H.coefficient z +
        δ ^ 3 * massCorrectedRemainder c AG G Φ z| ≤ lower z / 2)
    {z0 : α} (hne : paperAFiniteHilbertCorrection δ H.coefficient z0 +
      δ ^ 3 * massCorrectedRemainder c AG G Φ z0 ≠ 0) :
    (∫ z, paperAIntendedPreparedDatum δ c AG M G Φ H.coefficient z ∂μ = 1) ∧
    (∀ z, 0 ≤ paperAIntendedPreparedDatum δ c AG M G Φ H.coefficient z) ∧
    paperAIntendedPreparedDatum δ c AG M G Φ H.coefficient ≠ M := by
  refine ⟨integral_paperAIntendedPreparedDatum_eq_one
    hMInt hMmass hFInt hFmass hGInt hPhiInt hAG hPhiMass, ?_,
    paperAIntendedPreparedDatum_ne_base hne⟩
  intro z
  by_cases hz : z ∈ S
  · exact (paperAIntendedPreparedDatum_positive_on_compact S
      hlower hMlower hpert z hz).le
  · exact paperAIntendedPreparedDatum_nonnegative_outside H
      hδ0 hδ1 hc hM hG S hPhiOutside hregion z hz

/-- Product-phase specialization of the exact manuscript datum. -/
def paperAIntendedPreparedPhaseDatum
    {X : Type*} {J : ℕ} (δ c AG : ℝ)
    (M G Φ : X → Velocity3 → ℝ)
    (F : Fin J → X → Velocity3 → ℝ) (x : X) (v : Velocity3) : ℝ :=
  paperAIntendedPreparedDatum δ c AG
    (fun p : X × Velocity3 => M p.1 p.2)
    (fun p : X × Velocity3 => G p.1 p.2)
    (fun p : X × Velocity3 => Φ p.1 p.2)
    (fun j p => F j p.1 p.2) (x, v)

/-- Final Paper A obstruction specialized simultaneously to the exact intended
prepared datum and the actual raw nonlinear cutoff-Boltzmann mild equation. -/
theorem paperAIntendedPreparedDatum_cutoffMildStrictQuadraticContradiction
    {X : Type*} {μv : Measure Velocity3} {μω : Measure Direction3}
    {γ : ℝ} {β : Direction3 → ℝ}
    (H : CutoffBoltzmannMildSolution X μv μω γ β)
    {J : ℕ} {δ c AG : ℝ}
    {M G Φ : X → Velocity3 → ℝ}
    {F : Fin J → X → Velocity3 → ℝ}
    (hinitial : H.initial = paperAIntendedPreparedPhaseDatum δ c AG M G Φ F)
    {r t : ℕ → ℝ} {x : ℕ → X} {v : ℕ → Velocity3}
    {lossCap : ℕ → ℝ}
    {initialError upperError lowerOrder : ℝ → ℝ} {ah ac : ℝ}
    (hgap : ah < ac)
    (hr : Tendsto r atTop atTop)
    (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) H.lifespan)
    (hlowerOrder : Tendsto
      (fun y => lowerOrder y / y ^ (2 : ℝ)) atTop (𝓝 0))
    (hlowerOrderEq : ∀ n,
      lowerOrder (r n) = initialError (r n) - upperError (r n) -
        lossCap n / H.delta)
    (hpreparedTail : ∀ n,
      Real.exp (-ah * r n ^ (2 : ℝ) + initialError (r n)) ≤
        paperAIntendedPreparedPhaseDatum δ c AG M G Φ F
          (H.backward (t n) (x n) (v n)) (v n))
    (hloss : ∀ n,
      (∫ s in 0..t n,
        rawNonlinearFrequency μv μω γ β
          (H.solution s (H.backward (t n - s) (x n) (v n))) (v n)) ≤
        lossCap n)
    (hupper : ∀ n,
      H.solution (t n) (x n) (v n) ≤
        Real.exp (-ac * r n ^ (2 : ℝ) + upperError (r n))) :
    False := by
  apply cutoffBoltzmannMildStrictQuadraticContradiction H
    hgap hr ht hlowerOrder hlowerOrderEq
  · intro n
    rw [hinitial]
    exact hpreparedTail n
  · exact hloss
  · exact hupper

end BoltzmannGaussian
