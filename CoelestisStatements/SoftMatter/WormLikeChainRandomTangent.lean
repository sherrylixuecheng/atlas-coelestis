import CoelestisStatements.SoftMatter.WormLikeChain
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Mean-square end-to-end displacement of a continuum random tangent (PS-10)

For a jointly strongly measurable, unit-bounded tangent on a probability
space, the pathwise Bochner contour integral is the end-to-end displacement.
Moving the integral through the real inner product and applying Fubini turns
its expected squared norm into the two-point correlation integral. For an
exponential correlation this is the Kratky–Porod formula. In the planar model
a unit complex tangent whose angle increments are centered Gaussian with
variance 2|s-u|/P has exactly this correlation by the Gaussian characteristic
function. The length P is the correlation decay length. The theorem assumes
the angle process and its increment law. It derives neither a process
existence theorem nor the angle law from the bending Hamiltonian.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function
open scoped RealInnerProductSpace

namespace Coelestis.SoftMatter

/-- Fubini identity for a continuum tangent with norm at most one
on the contour, including the inextensible unit-tangent case. -/
theorem randomTangent_meanSq_eq_correlation_integral
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℝ} (hL : 0 ≤ L)
    (t : ℝ → Ω → E) (ht : StronglyMeasurable (uncurry t))
    (hBound : ∀ s ∈ Icc 0 L, ∀ ω, ‖t s ω‖ ≤ 1) :
    (∫ ω, ‖∫ s in (0 : ℝ)..L, t s ω‖ ^ 2 ∂μ) =
      ∫ s in (0 : ℝ)..L, ∫ u in (0 : ℝ)..L, ∫ ω, ⟪t s ω, t u ω⟫ ∂μ := by
  sorry

/-- The Kratky–Porod formula for the actual Bochner end-to-end displacement
of a continuum tangent process with exponential correlation. -/
theorem randomTangent_wlc_meanSq
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P L : ℝ} (hP : 0 < P) (hL : 0 ≤ L)
    (t : ℝ → Ω → E) (ht : StronglyMeasurable (uncurry t))
    (hBound : ∀ s ∈ Icc 0 L, ∀ ω, ‖t s ω‖ ≤ 1)
    (hCorr : ∀ s ∈ Icc 0 L, ∀ u ∈ Icc 0 L,
      (∫ ω, ⟪t s ω, t u ω⟫ ∂μ) = Real.exp (-|s - u| / P)) :
    (∫ ω, ‖∫ s in (0 : ℝ)..L, t s ω‖ ^ 2 ∂μ) =
      2 * P * L - 2 * P ^ 2 * (1 - Real.exp (-(L / P))) := by
  sorry

/-- The planar unit tangent encoded as a complex number of modulus one. -/
noncomputable def planarWlcTangent (angle : ℝ) : ℂ :=
  Complex.exp ((angle : ℂ) * Complex.I)

/-- Centered Gaussian planar angle increments of variance 2|s-u|/P
give the Kratky–Porod correlation decay length P. -/
theorem planarWlc_tangent_correlation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ℝ} (hP : 0 < P) (s u : ℝ) {a b : Ω → ℝ}
    (hLaw : HasLaw (fun ω => a ω - b ω)
      (gaussianReal 0 (Real.toNNReal (2 * |s - u| / P))) μ) :
    (∫ ω, ⟪planarWlcTangent (a ω), planarWlcTangent (b ω)⟫ ∂μ) =
      Real.exp (-|s - u| / P) := by
  sorry

/-- A jointly measurable planar angle process with the prescribed Gaussian
increment laws has the Kratky–Porod mean-square end-to-end displacement. -/
theorem planarWlc_gaussianAngle_meanSq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P L : ℝ} (hP : 0 < P) (hL : 0 ≤ L)
    (angle : ℝ → Ω → ℝ) (hAngle : Measurable (uncurry angle))
    (hLaw : ∀ s ∈ Icc 0 L, ∀ u ∈ Icc 0 L,
      HasLaw (fun ω => angle s ω - angle u ω)
        (gaussianReal 0 (Real.toNNReal (2 * |s - u| / P))) μ) :
    (∫ ω, ‖∫ s in (0 : ℝ)..L, planarWlcTangent (angle s ω)‖ ^ 2 ∂μ) =
      2 * P * L - 2 * P ^ 2 * (1 - Real.exp (-(L / P))) := by
  sorry

end Coelestis.SoftMatter
