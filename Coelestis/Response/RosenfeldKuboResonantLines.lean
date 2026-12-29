import Coelestis.Response.RosenfeldKuboResponse
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# RS-14 · Weak resonant lines of the switched microscopic response

For a finite energy basis, Hermitian dipoles, and purely imaginary summed
transition products, the real switched trace gives two Lorentzian lines of the
same signed weight for each transition. After the infinite observation-time
limit, a bounded continuous detector has an adiabatic limit given by the
corresponding two point evaluations. Degenerate frequencies add their signed
weights. The proof rescales each line to the unit Cauchy density and applies
dominated convergence. This is a weak frequency limit through positive
switch rates. It does not assign a pointwise value to an undamped pole.

Catalogue ID RS-14. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate

namespace Coelestis.Response

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def line (η a x : ℝ) : ℝ :=
  η / ((x - a) ^ 2 + η ^ 2)

private theorem line_eq_pdf (a x : ℝ) {η : ℝ} (hη : 0 < η) :
    line η a x = Real.pi * ProbabilityTheory.cauchyPDFReal a η.toNNReal x := by
  rw [ProbabilityTheory.cauchyPDFReal_def, Real.coe_toNNReal η hη.le]
  change η / ((x - a) ^ 2 + η ^ 2) =
    Real.pi * (Real.pi⁻¹ * η * ((x - a) ^ 2 + η ^ 2)⁻¹)
  rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]

private theorem line_integrable (a : ℝ) {η : ℝ} (hη : 0 < η) :
    Integrable (line η a) := by
  change Integrable (fun x => line η a x)
  simp_rw [line_eq_pdf a _ hη]
  exact (ProbabilityTheory.integrable_cauchyPDFReal a (γ := η.toNNReal)).const_mul Real.pi

private theorem line_mass_one_scale : (∫ x, line 1 0 x) = Real.pi := by
  have hscale : (1 : ℝ).toNNReal ≠ 0 := by simp
  simp_rw [line_eq_pdf _ _ (show 0 < (1 : ℝ) from one_pos)]
  rw [integral_const_mul, ProbabilityTheory.integral_cauchyPDFReal_eq_one _ hscale, mul_one]

private theorem line_scale (a u : ℝ) {η : ℝ} (hη : 0 < η) :
    η * line η a (η * u + a) = line 1 0 u := by
  unfold line
  rw [add_sub_cancel_right, sub_zero, one_pow]
  have hfact : (η * u) ^ 2 + η ^ 2 = η ^ 2 * (u ^ 2 + 1) := by ring
  rw [hfact, ← mul_div_assoc, ← pow_two]
  simpa only [mul_one] using mul_div_mul_left (1 : ℝ) (u ^ 2 + 1) (pow_ne_zero 2 hη.ne')

private theorem test_line_integrable (φ : ℝ → ℝ) (hφ : Continuous φ)
    (C : ℝ) (hBound : ∀ x, |φ x| ≤ C) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    Integrable (fun x => φ x * line η a x) := by
  have hLine := line_integrable a hη
  apply (hLine.norm.const_mul C).mono'
  · exact hφ.aestronglyMeasurable.mul hLine.aestronglyMeasurable
  · exact ae_of_all _ fun x => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _)

private theorem tendsto_test_line (φ : ℝ → ℝ) (hφ : Continuous φ)
    (C : ℝ) (hBound : ∀ x, |φ x| ≤ C) (a : ℝ) :
    Tendsto (fun η => ∫ x, φ x * line η a x) (𝓝[>] (0 : ℝ))
      (𝓝 (φ a * Real.pi)) := by
  have hLine := line_integrable 0 (η := 1) one_pos
  have hlim : Tendsto (fun η : ℝ => ∫ u, φ (η * u + a) * line 1 0 u) (𝓝 0)
      (𝓝 (∫ u, φ a * line 1 0 u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => C * ‖line 1 0 u‖)
      ?_ ?_ (hLine.norm.const_mul C) ?_
    · exact Eventually.of_forall fun η =>
        (hφ.comp (by fun_prop : Continuous fun u : ℝ => η * u + a)).aestronglyMeasurable.mul
          hLine.aestronglyMeasurable
    · exact Eventually.of_forall fun η => ae_of_all _ fun u => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hBound _) (norm_nonneg _)
    · apply ae_of_all
      intro u
      have hAffine : Continuous (fun η : ℝ => η * u + a) := by fun_prop
      have hPoint : Tendsto (fun η : ℝ => η * u + a) (𝓝 0) (𝓝 a) := by
        simpa only [zero_mul, zero_add] using hAffine.tendsto 0
      exact ((hφ.tendsto a).comp hPoint).mul_const _
  rw [integral_const_mul, line_mass_one_scale] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  change 0 < η at hη
  have hScale := Measure.integral_comp_mul_left
    (fun y => φ (y + a) * line η a (y + a)) η
  rw [abs_inv, abs_of_pos hη, smul_eq_mul] at hScale
  rw [eq_inv_mul_iff_mul_eq₀ hη.ne', ← integral_const_mul] at hScale
  calc
    (∫ u, φ (η * u + a) * line 1 0 u) =
        ∫ u, η * (φ (η * u + a) * line η a (η * u + a)) := by
      apply integral_congr_ae
      exact ae_of_all _ fun u => by
        change φ (η * u + a) * line 1 0 u = η * (φ (η * u + a) * line η a (η * u + a))
        rw [← line_scale a u hη]
        ring
    _ = ∫ y, φ (y + a) * line η a (y + a) := hScale
    _ = ∫ x, φ x * line η a x :=
      integral_add_right_eq_self (μ := volume) (fun x => φ x * line η a x) a

private theorem damped_real_lines
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι)
    (hμ : ∀ a, (μ a).IsHermitian) (hm : ∀ a, (m a).IsHermitian)
    (hImag : ∀ n ≠ g, (∑ a, μ a g n * m a n g).re = 0)
    (η ω : ℝ) :
    (rosenfeldDampedTrace e μ m g η ω).re =
      ∑ n ∈ Finset.univ.erase g, -rotatoryStrength μ m g n *
        (line η (e n - e g) ω + line η (-(e n - e g)) ω) := by
  rw [rosenfeldDampedTrace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n hn
  let q : ℂ := ∑ a, μ a g n * m a n g
  let d : ℝ := e n - e g
  have hConj : (∑ a, μ a n g * m a g n) = conj q := by
    unfold q
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_mul]
    exact congrArg₂ (· * ·) ((hμ a).apply n g).symm ((hm a).apply g n).symm
  have hZero : q.re = 0 := hImag n (Finset.mem_erase.mp hn).1
  change (q / Complex.mk (d - ω) (-η) + _ / Complex.mk (d + ω) η).re =
    -q.im * (line η d ω + line η (-d) ω)
  rw [hConj, Complex.add_re, Complex.div_re, Complex.div_re, Complex.conj_re,
    Complex.conj_im, hZero]
  simp only [Complex.normSq_apply, neg_mul_neg, zero_mul, zero_div, zero_add]
  have hFirst : (d - ω) * (d - ω) + η * η = (ω - d) ^ 2 + η ^ 2 := by ring
  have hSecond : (d + ω) * (d + ω) + η * η = (ω - -d) ^ 2 + η ^ 2 := by ring
  change (q.im * -η) / ((d - ω) * (d - ω) + η * η) +
      (-q.im * η) / ((d + ω) * (d + ω) + η * η) = _
  rw [hFirst, hSecond, line, line, mul_add, mul_div_assoc, mul_div_assoc]
  ring

/-- The positive-switch limit of the actual long-window quadratures exists at
each probe, and their real trace converges against a bounded continuous
detector to the signed transition lines at both frequencies. -/
theorem rosenfeld_switched_real_trace_resonant_lines
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι)
    (hμ : ∀ a, (μ a).IsHermitian) (hm : ∀ a, (m a).IsHermitian)
    (hImag : ∀ n ≠ g, (∑ a, μ a g n * m a n g).re = 0)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (C : ℝ) (hBound : ∀ ω, |φ ω| ≤ C) :
    (∀ η > 0, ∀ ω : ℝ,
      Tendsto (fun T => (rosenfeldSwitchedTrace e μ m g η ω T).re) atTop
        (𝓝 (rosenfeldDampedTrace e μ m g η ω).re)) ∧
    (∀ η > 0, Integrable (fun ω => φ ω * (rosenfeldDampedTrace e μ m g η ω).re)) ∧
    Tendsto (fun η => ∫ ω, φ ω * (rosenfeldDampedTrace e μ m g η ω).re)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ n ∈ Finset.univ.erase g, -Real.pi * rotatoryStrength μ m g n *
        (φ (e n - e g) + φ (-(e n - e g))))) := by
  let d (n : ι) := e n - e g
  let r (n : ι) := rotatoryStrength μ m g n
  have hActual (η : ℝ) (hη : 0 < η) (ω : ℝ) :
      Tendsto (fun T => (rosenfeldSwitchedTrace e μ m g η ω T).re) atTop
        (𝓝 (rosenfeldDampedTrace e μ m g η ω).re) :=
    (Complex.continuous_re.tendsto _).comp
      (rosenfeld_switchedTrace_tendsto_atTop e μ m g η ω hη)
  have hTested (η ω : ℝ) :
      φ ω * (rosenfeldDampedTrace e μ m g η ω).re =
        ∑ n ∈ Finset.univ.erase g, -r n *
          (φ ω * line η (d n) ω + φ ω * line η (-(d n)) ω) := by
    rw [damped_real_lines e μ m g hμ hm hImag, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [r, d]
    ring
  have hPair (η : ℝ) (hη : 0 < η) (n : ι) :
      Integrable (fun ω => -r n *
          (φ ω * line η (d n) ω + φ ω * line η (-(d n)) ω)) :=
    ((test_line_integrable φ hφ C hBound (d n) hη).add
      (test_line_integrable φ hφ C hBound (-(d n)) hη)).const_mul _
  refine ⟨hActual, ?_, ?_⟩
  · intro η hη
    simp_rw [hTested]
    exact integrable_finsetSum _ fun n _ => hPair η hη n
  · have hMode (n : ι) :
        Tendsto (fun η => -r n *
          ((∫ ω, φ ω * line η (d n) ω) + (∫ ω, φ ω * line η (-(d n)) ω)))
          (𝓝[>] (0 : ℝ)) (𝓝 (-Real.pi * r n * (φ (d n) + φ (-(d n))))) := by
      have h := ((tendsto_test_line φ hφ C hBound (d n)).add
        (tendsto_test_line φ hφ C hBound (-(d n)))).const_mul (-r n)
      convert h using 2
      ring
    refine (tendsto_finsetSum (Finset.univ.erase g) fun n _ => hMode n).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    change 0 < η at hη
    simp_rw [hTested]
    rw [integral_finsetSum _ (fun n _ => hPair η hη n)]
    apply Finset.sum_congr rfl
    intro n _
    rw [integral_const_mul, integral_add (test_line_integrable φ hφ C hBound (d n) hη)
      (test_line_integrable φ hφ C hBound (-(d n)) hη)]

end Coelestis.Response
