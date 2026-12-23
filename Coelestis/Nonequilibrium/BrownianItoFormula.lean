import StochasticCalculus.GeometricBrownianMotion

/-!
# Itô formula for real Brownian motion, left-sum form (NE-60)

**Theory.** For a real Brownian motion `B` and a function `f` with two continuous derivatives,
`f(B_t) - f(B_0) = ∫₀ᵗ f'(B_s) dB_s + ½ ∫₀ᵗ f''(B_s) ds` almost surely. The time-dependent
version for `f(s, x)` of class `C^{1,2}` adds the term `∫₀ᵗ ∂ₛf(s, B_s) ds`.

**Version.** The stochastic term is the one of the upstream general Itô formula
(`StochasticCalculus.exists_ito_formula_of_characteristics`, lean-stochastic-calculus,
`WeightedBracketRiemann.lean`): a random variable `I` that is the limit in probability of the
left-endpoint sums `∑ᵢ f'(B_{tᵢ}) (B_{tᵢ₊₁} - B_{tᵢ})` over the uniform partitions
`tᵢ = t i / (n + 1)`, `i = 0, …, n + 1` (upstream `uniformPartitionTime t (n + 1) i`). The time
`t ≥ 0` is fixed; the identity holds almost surely for that `t`.

**Setting and assumptions.**
* `P` is a finite measure on a measurable sample space `W` and `B : ℝ≥0 → W → ℝ` satisfies
  Mathlib's `IsBrownianReal B P` (Gaussian finite-dimensional laws of Brownian motion and almost
  surely continuous paths). No filtration appears.
* `ito_formula_brownian_timeDependent` keeps every regularity hypothesis of the upstream theorem
  on `f : ℝ → ℝ → ℝ` unchanged: `(s, x) ↦ f s x` continuous, every time slice differentiable,
  every space slice `C²`, and the three partial derivatives `∂ₛf`, `∂ₓf`, `∂ₓ²f` (upstream
  `itoTimeDerivative`, `itoSpaceDerivative`, `itoSpaceSecondDerivative`, all `deriv`-based)
  jointly continuous.
* `ito_formula_brownian` is the time-independent case; its only hypothesis is
  `ContDiff ℝ 2 f`, which implies all the upstream regularity hypotheses for `(s, x) ↦ f x`.

**Proof sketch.** Instantiate the upstream theorem with `X = Y = J = B`, drift `μ = 0` and
diffusion `σ = 1`, discharging its side conditions as upstream does for geometric Brownian
motion (`exists_geometricBrownianMotion_linearSDE_identity`): `B` is its own continuous
modification, `B_s = B_0 + 0 + B_s` uses `B_0 = 0` almost surely, the stopped quadratic-variation
hypothesis is `quadraticVariationBeforeStop_brownian_characteristic`, and the constant `σ² = 1`
is integrable on bounded intervals. For time-independent `f` the time-derivative integral is
zero and `σ² = 1` drops out of the second-order term.

**Not covered.**
* The identification of `I` with the natural-filtration Itô integral
  `StochasticCalculus.naturalItoIntegral` of `f'(B)` (NE-58). It is not a short step: for a general
  `C²` function the integrand `s ↦ f'(B_s)` need not lie in predictable `L²(ds × P)` (for example
  `f' = exp(x²)` on a long horizon), so the identification needs an extra growth or integrability
  hypothesis, a proof that `f'(B)` restricted to `[0, t]` is a predictable `L²` element in the
  natural filtration, and an `L²` (hence in-probability) convergence of the left sums to the
  `naturalItoIntegral` of that element. None of these is in the vendored library as a lemma.
* Almost-sure statements simultaneous in `t`, the integral as a process, stopping times,
  multidimensional Brownian motion, general semimartingales (see NE-59 for the upstream parent).

Catalogue id: NE-60. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory StochasticCalculus
open scoped NNReal

namespace Coelestis.Nonequilibrium

/-- **Time-dependent Itô formula for Brownian motion** (upstream left-sum form). For `f(s, x)`
with the upstream `C^{1,2}` regularity and a real Brownian motion `B`, there is a random variable
`I`, the limit in probability of the left-endpoint sums `∑ᵢ ∂ₓf(tᵢ, B_{tᵢ}) (B_{tᵢ₊₁} - B_{tᵢ})`,
with `f(t, B_t) = f(0, B_0) + ∫₀ᵗ ∂ₛf(s, B_s) ds + I + ½ ∫₀ᵗ ∂ₓ²f(s, B_s) · 1² ds` almost surely. -/
theorem ito_formula_brownian_timeDependent
    {W : Type*} [MeasurableSpace W] {P : Measure W} [IsFiniteMeasure P]
    {B : ℝ≥0 → W → ℝ} (hB : IsBrownianReal B P)
    (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (htdiff : ∀ x, Differentiable ℝ (fun s => f s x))
    (hslice : ∀ s, ContDiff ℝ 2 (f s))
    (hdt : Continuous (fun p : ℝ × ℝ => itoTimeDerivative f p.1 p.2))
    (hdx : Continuous (fun p : ℝ × ℝ => itoSpaceDerivative f p.1 p.2))
    (hsecond : Continuous (fun p : ℝ × ℝ => itoSpaceSecondDerivative f p.1 p.2))
    (t : ℝ≥0) :
    ∃ I : W → ℝ,
      TendstoInMeasure P (fun n => generalItoSpaceApprox f B t (n + 1)) Filter.atTop I ∧
      ∀ᵐ w ∂P,
        f t (B t w) = f 0 (B 0 w) + generalItoTimeIntegral f B t w + I w +
          generalItoQuadraticIntegral f B (fun _ _ => 1) t w := by
  have hmeas : ∀ s, AEStronglyMeasurable (B s) P := fun s =>
    (hB.toIsPreBrownianReal.aemeasurable s).aestronglyMeasurable
  have hmod : IsContinuousProcessModification B B P :=
    ⟨fun _ => Filter.EventuallyEq.rfl, hB.cont⟩
  have hdecomp : ∀ s, B s =ᵐ[P] fun w =>
      B 0 w + integratedDrift (fun _ _ => (0 : ℝ)) s w + B s w := by
    intro s
    filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hzero
    simp only [integratedDrift, integral_zero, add_zero, hzero, zero_add]
  have hsigmaInt : ∀ T, ∀ᵐ w ∂P, IntegrableOn
      (fun _s : ℝ≥0 => ((1 : ℝ) ^ 2)) (Set.Ioc 0 T) nonnegativeLebesgueMeasure := by
    intro T
    filter_upwards with w
    exact integrableOn_const (nonnegativeLebesgueMeasure_Ioc_ne_top 0 T)
  exact exists_ito_formula_of_characteristics
    B (fun _ _ => (0 : ℝ)) (fun _ _ => (1 : ℝ)) B B hmeas hmeas measurable_const
    (fun _ _ => integrableOn_const (μ := volume) measure_Icc_lt_top.ne) hmod hdecomp
    (quadraticVariationBeforeStop_brownian_characteristic hB) hsigmaInt
    f hf htdiff hslice hdt hdx hsecond t

/-- **Itô formula for Brownian motion** (time-independent `C²` case, left-sum form). For a real
Brownian motion `B`, `f ∈ C²(ℝ)` and a fixed time `t ≥ 0`, the left-endpoint sums
`∑_{i ≤ n} f'(B_{tᵢ}) (B_{tᵢ₊₁} - B_{tᵢ})` on the uniform partitions `tᵢ = t i / (n + 1)` converge
in probability to a random variable `I`, and almost surely
`f(B_t) - f(B_0) = I + ½ ∫₀ᵗ f''(B_s) ds`. -/
theorem ito_formula_brownian
    {W : Type*} [MeasurableSpace W] {P : Measure W} [IsFiniteMeasure P]
    {B : ℝ≥0 → W → ℝ} (hB : IsBrownianReal B P)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (t : ℝ≥0) :
    ∃ I : W → ℝ,
      TendstoInMeasure P
        (fun n w => ∑ i ∈ Finset.range (n + 1),
          deriv f (B (uniformPartitionTime t (n + 1) i) w) *
            (B (uniformPartitionTime t (n + 1) (i + 1)) w -
              B (uniformPartitionTime t (n + 1) i) w))
        Filter.atTop I ∧
      ∀ᵐ w ∂P,
        f (B t w) - f (B 0 w) =
          I w + (1 / 2 : ℝ) * ∫ s in Set.Icc (0 : ℝ) (t : ℝ), deriv (deriv f) (B s.toNNReal w) := by
  have h11 : ContDiff ℝ (1 + 1) f := by
    rw [one_add_one_eq_two]
    exact hf
  have hd1 : ContDiff ℝ 1 (deriv f) := h11.deriv'
  have hd2 : Continuous (deriv (deriv f)) := hd1.continuous_deriv_one
  have hdt : Continuous (fun p : ℝ × ℝ => itoTimeDerivative (fun _ : ℝ => f) p.1 p.2) := by
    have hzero : (fun p : ℝ × ℝ => itoTimeDerivative (fun _ : ℝ => f) p.1 p.2) =
        fun _ => (0 : ℝ) := by
      funext p
      simp [itoTimeDerivative]
    rw [hzero]
    exact continuous_const
  have hdx : Continuous (fun p : ℝ × ℝ => itoSpaceDerivative (fun _ : ℝ => f) p.1 p.2) :=
    hd1.continuous.comp continuous_snd
  have hsecond : Continuous
      (fun p : ℝ × ℝ => itoSpaceSecondDerivative (fun _ : ℝ => f) p.1 p.2) :=
    hd2.comp continuous_snd
  obtain ⟨I, hI, hformula⟩ := ito_formula_brownian_timeDependent hB (fun _ : ℝ => f)
    (hf.continuous.comp continuous_snd) (fun _ => differentiable_const _) (fun _ => hf)
    hdt hdx hsecond t
  refine ⟨I, hI, ?_⟩
  filter_upwards [hformula] with w hw
  beta_reduce at hw
  have htime : generalItoTimeIntegral (fun _ : ℝ => f) B t w = 0 := by
    simp [generalItoTimeIntegral, itoTimeDerivative]
  have hquad : generalItoQuadraticIntegral (fun _ : ℝ => f) B (fun _ _ => 1) t w =
      (1 / 2 : ℝ) * ∫ s in Set.Icc (0 : ℝ) (t : ℝ), deriv (deriv f) (B s.toNNReal w) := by
    simp only [generalItoQuadraticIntegral, itoSpaceSecondDerivative, one_pow, mul_one]
  linarith [hw, htime, hquad]

end Coelestis.Nonequilibrium
