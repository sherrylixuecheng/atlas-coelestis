import Coelestis.Response.RosenfeldKuboResponse
import Coelestis.Spectroscopy.KramersKronigAnalytic

/-! # RS-14 and SP-08 · Dispersion of the switched microscopic Rosenfeld trace

For a finite stationary reference state and positive switching, extend the
actual two-quadrature response to the closed upper frequency half-plane by
adding the imaginary frequency to the observation-window switch rate.
The resulting two-pole response is holomorphic at and above every real
observation frequency, and decays uniformly in the closed upper half-plane.
The checked Kramers–Kronig theorem therefore gives both signed principal-value
relations, with independent outer and inner cutoffs, for the actual
positive-switch trace. The switch is held strictly positive throughout. -/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.Response

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Upper-frequency continuation at positive switch rate η. -/
noncomputable def rosenfeldUpperTrace (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ)
    (g : ι) (η : ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.univ.erase g,
    ((∑ a, μ a g n * m a n g) / ((((e n - e g : ℝ) : ℂ) - η * Complex.I) - z) +
     (∑ a, μ a n g * m a g n) / ((((e n - e g : ℝ) : ℂ) + η * Complex.I) + z))

private theorem rosenfeldUpperTrace_eq_dampedTrace
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι) (η : ℝ) (z : ℂ) :
    rosenfeldUpperTrace e μ m g η z = rosenfeldDampedTrace e μ m g (η + z.im) z.re := by
  have h₁ (Δ : ℝ) : ((Δ : ℂ) - η * Complex.I) - z =
      Complex.mk (Δ - z.re) (-(η + z.im)) := by
    apply Complex.ext <;>
      simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im] <;> ring
  have h₂ (Δ : ℝ) : ((Δ : ℂ) + η * Complex.I) + z =
      Complex.mk (Δ + z.re) (η + z.im) := by
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  simp only [rosenfeldUpperTrace, rosenfeldDampedTrace, h₁, h₂]

private theorem lowerPole_denominators_ne_zero (η Δ : ℝ) (hη : 0 < η)
    (z : ℂ) (hz : 0 ≤ z.im) :
    ((Δ : ℂ) - η * Complex.I) - z ≠ 0 ∧ ((Δ : ℂ) + η * Complex.I) + z ≠ 0 := by
  constructor <;> intro h
  · have hIm := congrArg Complex.im h
    simp [Complex.sub_im, Complex.mul_im] at hIm
    linarith
  · have hIm := congrArg Complex.im h
    simp [Complex.add_im, Complex.mul_im] at hIm
    linarith

private theorem rosenfeldUpperTrace_differentiableAt
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι)
    (η : ℝ) (hη : 0 < η) (z : ℂ) (hz : 0 ≤ z.im) :
    DifferentiableAt ℂ (rosenfeldUpperTrace e μ m g η) z := by
  let f (n : ι) (x : ℂ) :=
    (∑ a, μ a g n * m a n g) / ((((e n - e g : ℝ) : ℂ) - η * Complex.I) - x) +
      (∑ a, μ a n g * m a g n) / ((((e n - e g : ℝ) : ℂ) + η * Complex.I) + x)
  have hf (n : ι) : DifferentiableAt ℂ (f n) z := by
    let Δ := e n - e g
    obtain ⟨h₁, h₂⟩ := lowerPole_denominators_ne_zero η Δ hη z hz
    have hNeg : DifferentiableAt ℂ (fun x : ℂ => ((Δ : ℂ) - η * Complex.I) - x) z := by fun_prop
    have hPos : DifferentiableAt ℂ (fun x : ℂ => ((Δ : ℂ) + η * Complex.I) + x) z := by fun_prop
    have hA : DifferentiableAt ℂ (fun _ : ℂ => ∑ a, μ a g n * m a n g) z :=
      differentiableAt_const _
    have hB : DifferentiableAt ℂ (fun _ : ℂ => ∑ a, μ a n g * m a g n) z :=
      differentiableAt_const _
    exact (hA.fun_div hNeg h₁).fun_add (hB.fun_div hPos h₂)
  have hSum : DifferentiableAt ℂ (∑ n ∈ Finset.univ.erase g, f n) z :=
    DifferentiableAt.sum fun n _ => hf n
  have hFun : rosenfeldUpperTrace e μ m g η = ∑ n ∈ Finset.univ.erase g, f n := by
    funext x
    simp only [rosenfeldUpperTrace, Finset.sum_apply, f]
  rwa [hFun]

private theorem rosenfeldUpperTrace_uniform_decay
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι) (η : ℝ) :
    ∀ δ > 0, ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.im → B ≤ ‖z‖ →
      ‖rosenfeldUpperTrace e μ m g η z‖ ≤ δ := by
  intro δ hδ
  let S := Finset.univ.erase g
  let a (n : ι) := ∑ j, μ j g n * m j n g
  let b (n : ι) := ∑ j, μ j n g * m j g n
  let P (n : ι) : ℂ := ((e n - e g : ℝ) : ℂ) - η * Complex.I
  let Q (n : ι) : ℂ := ((e n - e g : ℝ) : ℂ) + η * Complex.I
  let M := ∑ n ∈ S, (‖P n‖ + ‖Q n‖)
  let N := ∑ n ∈ S, (‖a n‖ + ‖b n‖)
  let K := N / δ + 1
  have hN : 0 ≤ N := Finset.sum_nonneg fun n _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨M + K, fun z _ hz => ?_⟩
  have hPole (n : ι) (hn : n ∈ S) : ‖P n‖ + ‖Q n‖ ≤ M :=
    Finset.single_le_sum (f := fun n => ‖P n‖ + ‖Q n‖)
      (fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) hn
  have hDen₁ (n : ι) (hn : n ∈ S) : K ≤ ‖P n - z‖ := by
    have hTriangle := norm_sub_le (P n) (P n - z)
    rw [sub_sub_cancel] at hTriangle
    linarith [hPole n hn, norm_nonneg (Q n)]
  have hDen₂ (n : ι) (hn : n ∈ S) : K ≤ ‖Q n + z‖ := by
    have hTriangle := norm_sub_le (Q n + z) (Q n)
    rw [add_sub_cancel_left] at hTriangle
    linarith [hPole n hn, norm_nonneg (P n)]
  change ‖∑ n ∈ S, (a n / (P n - z) + b n / (Q n + z))‖ ≤ δ
  calc
    _ ≤ ∑ n ∈ S, ‖a n / (P n - z) + b n / (Q n + z)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S, (‖a n‖ / K + ‖b n‖ / K) := by
      apply Finset.sum_le_sum
      intro n hn
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hK (hDen₁ n hn)
      · rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hK (hDen₂ n hn)
    _ = N / K := by simp only [N, ← add_div, ← Finset.sum_div]
    _ ≤ δ := by
      apply (div_le_iff₀ hK).2
      rw [show δ * K = N + δ by dsimp only [K]; field_simp]
      linarith

/-- For a complex probe in the closed upper half-plane, the actual
finite-history trace uses its real frequency and the adjusted real switch. -/
theorem rosenfeld_upperTrace_tendsto_atTop
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι)
    (η : ℝ) (hη : 0 < η) (z : ℂ) (hz : 0 ≤ z.im) :
    Tendsto (rosenfeldSwitchedTrace e μ m g (η + z.im) z.re) atTop
      (𝓝 (rosenfeldUpperTrace e μ m g η z)) := by
  rw [rosenfeldUpperTrace_eq_dampedTrace]
  exact rosenfeld_switchedTrace_tendsto_atTop e μ m g (η + z.im) z.re (by linarith)

/-- The finite positive-switch microscopic trace satisfies both
Kramers–Kronig component relations, including at undamped resonances. -/
theorem rosenfeld_dampedTrace_kramersKronig
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι)
    (η : ℝ) (hη : 0 < η) (ω : ℝ) :
    let χ := rosenfeldDampedTrace e μ m g η
    Tendsto (fun p : ℝ × ℝ => (Coelestis.Spectroscopy.dispersionCutoff χ ω p.1 p.2).im)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * (χ ω).re)) ∧
      Tendsto (fun p : ℝ × ℝ => (Coelestis.Spectroscopy.dispersionCutoff χ ω p.1 p.2).re)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (-Real.pi * (χ ω).im)) := by
  dsimp only
  let χ := rosenfeldUpperTrace e μ m g η
  have hd (z : ℂ) (hz : 0 ≤ z.im) : DifferentiableAt ℂ χ z :=
    rosenfeldUpperTrace_differentiableAt e μ m g η hη z hz
  have hCont : ContinuousOn χ {z | 0 ≤ z.im} :=
    fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hDiff : DifferentiableOn ℂ χ {z | 0 < z.im} :=
    fun z hz => (hd z (le_of_lt hz)).differentiableWithinAt
  have hBoundary : DifferentiableAt ℂ χ (ω : ℂ) := hd ω (by simp)
  have hDecay := rosenfeldUpperTrace_uniform_decay e μ m g η
  have hPV := Coelestis.Spectroscopy.analytic_kramersKronig_components χ ω hCont hDiff hBoundary hDecay
  have hReal : (fun x : ℝ => χ x) = rosenfeldDampedTrace e μ m g η := by
    funext x
    simpa only [χ, Complex.ofReal_re, Complex.ofReal_im, add_zero] using
      rosenfeldUpperTrace_eq_dampedTrace e μ m g η (x : ℂ)
  simpa only [hReal, show χ (ω : ℂ) = rosenfeldDampedTrace e μ m g η ω from congrFun hReal ω] using hPV

end Coelestis.Response
