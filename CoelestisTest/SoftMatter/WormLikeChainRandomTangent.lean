import Coelestis.SoftMatter.WormLikeChainRandomTangent

/-!
# Checks for the continuum random-tangent formula

A length-two straight chain with Gaussian-distributed global angle has
squared end-to-end displacement 4. The identity equates this expectation
to its integrated two-point correlation. For a separate nonzero-separation
test, an angle at separation one relative to a fixed initial direction has
centered Gaussian law of variance two, giving correlation exp(−1) at P=1.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Function Set
open scoped RealInnerProductSpace

namespace Coelestis.SoftMatter

example :
    (∫ _s in (0 : ℝ)..2, ∫ _u in (0 : ℝ)..2,
      ∫ ω, ⟪planarWlcTangent ω, planarWlcTangent ω⟫ ∂gaussianReal 0 1) = 4 := by
  have ht : StronglyMeasurable (uncurry (fun (_ : ℝ) ω => planarWlcTangent ω)) :=
    (show Continuous planarWlcTangent by unfold planarWlcTangent; fun_prop).measurable.comp
      measurable_snd |>.stronglyMeasurable
  have hNorm (ω : ℝ) : ‖planarWlcTangent ω‖ = 1 := Complex.norm_exp_ofReal_mul_I ω
  rw [← randomTangent_meanSq_eq_correlation_integral
    (μ := gaussianReal 0 1) (by norm_num) (fun _ ω => planarWlcTangent ω) ht (fun _ _ ω => (hNorm ω).le)]
  simp_rw [intervalIntegral.integral_const, norm_smul, hNorm]
  norm_num

example :
    (∫ ω, ⟪planarWlcTangent ω, planarWlcTangent 0⟫ ∂gaussianReal 0 2) = Real.exp (-1) := by
  have hLaw : HasLaw (fun ω : ℝ => ω - 0)
      (gaussianReal 0 (Real.toNNReal (2 * |1 - 0| / 1))) (gaussianReal 0 2) := by
    norm_num
  simpa using (planarWlc_tangent_correlation (μ := gaussianReal 0 2)
    (P := 1) zero_lt_one 1 0 hLaw)

example :
    (∫ ω, ‖∫ s in (0 : ℝ)..(0 : ℝ), planarWlcTangent ((fun _ _ : ℝ => 0) s ω)‖ ^ 2
      ∂gaussianReal 0 1) = 0 := by
  have hLaw : ∀ s ∈ Icc (0 : ℝ) 0, ∀ u ∈ Icc (0 : ℝ) 0,
      HasLaw (fun _ : ℝ => (0 : ℝ) - 0)
        (gaussianReal 0 (Real.toNNReal (2 * |s - u| / 1))) (gaussianReal 0 1) := by
    intro s hs u hu
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    subst s
    subst u
    refine ⟨measurable_const.aemeasurable, ?_⟩
    simp [Measure.map_const, gaussianReal_zero_var]
  have h := planarWlc_gaussianAngle_meanSq (μ := gaussianReal 0 1)
    (P := 1) zero_lt_one (L := 0) le_rfl (fun _ _ => 0) measurable_const hLaw
  have hZero : (2 : ℝ) * 1 * 0 - 2 * 1 ^ 2 * (1 - Real.exp (-(0 / 1))) = 0 := by norm_num
  rw [hZero] at h
  exact h

end Coelestis.SoftMatter
