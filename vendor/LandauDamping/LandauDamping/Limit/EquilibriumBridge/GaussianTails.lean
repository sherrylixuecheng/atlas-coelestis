import LandauDamping.Limit.EquilibriumBridge.Datum
import LandauDamping.Limit.AdmissibleWitness
import LandauDamping.Base.FieldTrace.FiberSobolev.GaussianKernelBounds
import LandauDamping.Base.GevreySymbol.WeightCoordDeriv
import LandauDamping.Base.CoordSobolev.LeibnizProduct

/-!
# Analytic-weighted tails of the Gaussian velocity profile

One idea: **every coordinate multi-index derivative of `f̂⁰(η) = e^{-‖η‖²/2}`, multiplied by the
analytic weight `e^{λ⟨η⟩}`, is in `L¹ ∩ L²`.** That is the single analytic fact
`Limit.AnalyticMomentDatum`'s `hreg` and `hL2` fields need at the Gaussian equilibrium, and it is
what `EquilibriumBridge/PhysicalDatum.lean` consumes.

## The mechanism, in three steps

1. **The Gaussian is a coordinate product on `Geometry.X d`.**
   `witnessGaussianX_eq_prodCoordFun`: `e^{-‖ζ‖²/2} = ∏ᵢ e^{-ζᵢ²/2}`, using
   `FieldTrace.normSq_xToEuclidean`. So `FieldTrace.iteratedCoordDerivX_prodCoordFun` factors every
   multi-index derivative coordinatewise, and `FieldTrace.iterate_deriv_constGauss` (the Hermite
   closure) makes each 1-D factor `(polynomial)·e^{-t²/2}`. This is the same route
   `Base/FieldTrace/FiberSobolev/GaussianKernelBounds.lean` takes for the mollifier kernel, reused
   here at rate `1/2` and prefactor `1`; the `X d` carrier is what makes `volume_pi` and
   `Integrable.fintype_prod` apply, which is that module's own recorded reason for living there.

2. **The analytic weight is absorbed into the Gaussian, not fought.**
   `mul_le_two_sq_add_sq_div_eight` is `λ·s ≤ 2λ² + s²/8` (i.e. `(s - 4λ)² ≥ 0`), so
   `e^{λ⟨ζ⟩} ≤ e^{λ + 2λ²}·e^{‖ζ‖²/8}` (`exp_mul_jbr_le_exp_normSq_div_eight`) and the surviving
   Gaussian rate is `1/2 - 1/8 = 3/8 > 0`. **No radius condition on `λ`**: a Gaussian beats every
   exponential-linear weight, so the statements below hold for every `0 ≤ λ`, which is what lets
   the witness be built at cleanLD's own `λ₀` with nothing reserved.

3. **`n = 1` and `n = 2` in one statement.** `integrable_expMulJbr_mul_normPow_gaussDeriv` carries
   the power `n` so that the `L¹` field is its `n = 1` instance at radius `λ₀` and the `L²` field is
   its `n = 2` instance at radius `2λ₀` (`‖e^{λ₀⟨·⟩}g‖² = e^{2λ₀⟨·⟩}‖g‖²`). Only `1 ≤ n` is needed,
   because the requirement is `1/8 < n/2`.

## Interval and regime

No time variable, no `ε`, no mode: every dimension `d`, every multi-index, every `0 ≤ λ`, every
`1 ≤ n`. Global on `X d`.

## Faithfulness

`helper` throughout — no labelled source statement is formalized here. These are the decay
estimates behind the inhabitation witness of `PhysicalDatum.lean`, in this repository's
established shape for such witnesses (`Limit.unregProfileSolution_of_zeroMode`).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex

open scoped ContDiff

variable {d : ℕ}

/-! ## The Gaussian as a coordinate product -/

/-- The single-coordinate Gaussian factor at rate `1/2`, in the exact shape
`FieldTrace.iterate_deriv_constGauss` consumes (prefactor `1`, so `∏ᵢ` of it is `e^{-‖ζ‖²/2}`). -/
noncomputable def gaussCoordFactor : ℝ → ℂ :=
  fun t => (1 : ℂ) * ((Real.exp (-(1 / 2 : ℝ) * t ^ 2) : ℝ) : ℂ)

theorem contDiff_gaussCoordFactor : ContDiff ℝ ∞ gaussCoordFactor := by
  unfold gaussCoordFactor
  refine contDiff_const.mul ?_
  exact Complex.ofRealCLM.contDiff.comp (ContDiff.exp (contDiff_const.mul (contDiff_id.pow 2)))

/-- Every iterated 1-D derivative of the factor is smooth. -/
theorem contDiff_iterate_deriv_gaussCoordFactor (m : ℕ) :
    ContDiff ℝ ∞ (deriv^[m] gaussCoordFactor) :=
  ContDiff.iterate_deriv m contDiff_gaussCoordFactor

/-- **The Gaussian velocity profile is a coordinate product**: `e^{-‖ζ‖²/2} = ∏ᵢ e^{-ζᵢ²/2}`,
by `FieldTrace.normSq_xToEuclidean`. Everything in this file follows from this line. -/
theorem witnessGaussianX_eq_prodCoordFun :
    witnessGaussianX d = prodCoordFun (fun _ : Fin d => gaussCoordFactor) := by
  funext ζ
  change ((Real.exp (-(‖xToEuclidean ζ‖ ^ 2 / 2)) : ℝ) : ℂ)
      = ∏ i, (1 : ℂ) * ((Real.exp (-(1 / 2 : ℝ) * (ζ i) ^ 2) : ℝ) : ℂ)
  simp only [one_mul]
  rw [← Complex.ofReal_prod, ← Real.exp_sum]
  congr 1
  rw [normSq_xToEuclidean, ← Finset.mul_sum]
  ring_nf

/-- **Multi-index derivatives of the Gaussian factor coordinatewise.** -/
theorem iteratedCoordDerivX_witnessGaussianX (μ : Fin d → ℕ) :
    iteratedCoordDerivX μ (witnessGaussianX d)
      = prodCoordFun (fun i => deriv^[μ i] gaussCoordFactor) := by
  rw [witnessGaussianX_eq_prodCoordFun,
    iteratedCoordDerivX_prodCoordFun μ (fun _ : Fin d => gaussCoordFactor)
      (fun _ => contDiff_gaussCoordFactor)]

/-- **Multi-index derivatives compose additively on the Gaussian**, which is what lets the
`|β| ≤ 1` shifted families of `AnalyticMomentDatum` be handled by the same estimate as `β = 0`.
Coordinatewise this is `Function.iterate_add_apply` on `deriv`. -/
theorem iteratedCoordDerivX_witnessGaussianX_add (μ β : Fin d → ℕ) :
    iteratedCoordDerivX μ (iteratedCoordDerivX β (witnessGaussianX d))
      = iteratedCoordDerivX (μ + β) (witnessGaussianX d) := by
  rw [iteratedCoordDerivX_witnessGaussianX β,
    iteratedCoordDerivX_prodCoordFun μ (fun i => deriv^[β i] gaussCoordFactor)
      (fun i => contDiff_iterate_deriv_gaussCoordFactor (β i)),
    iteratedCoordDerivX_witnessGaussianX (μ + β)]
  congr 1
  funext i
  exact (Function.iterate_add_apply deriv (μ i) (β i) gaussCoordFactor).symm

theorem contDiff_witnessGaussianX_deriv (μ : Fin d → ℕ) :
    ContDiff ℝ ∞ (iteratedCoordDerivX μ (witnessGaussianX d)) :=
  contDiff_iteratedCoordDerivX μ (contDiff_witnessGaussianX d)

/-! ## One-dimensional weighted integrability -/

/-- **The 1-D estimate.** `‖(d/dt)^m e^{-t²/2}‖^n · e^{b t²}` is integrable whenever `b < n/2`:
the Hermite closure makes the derivative `(polynomial)·e^{-t²/2}`, its `n`-th power a polynomial
against `e^{-n t²/2}`, and `b < n/2` leaves a positive Gaussian rate. -/
theorem integrable_normPow_deriv_gaussCoordFactor (m n : ℕ) {b : ℝ} (hb : b < (n : ℝ) / 2) :
    Integrable (fun t : ℝ => ‖deriv^[m] gaussCoordFactor t‖ ^ n * Real.exp (b * t ^ 2)) := by
  obtain ⟨p, hp⟩ := iterate_deriv_constGauss (1 : ℂ) (1 / 2 : ℝ) m
  have hpf : deriv^[m] gaussCoordFactor
      = fun t : ℝ => Polynomial.eval (↑t : ℂ) p * ((Real.exp (-(1 / 2 : ℝ) * t ^ 2) : ℝ) : ℂ) := hp
  have hrate : (0 : ℝ) < (n : ℝ) / 2 - b := by linarith
  refine ((integrable_polyGauss (p ^ n) hrate).norm).congr
    (Filter.Eventually.of_forall fun t => ?_)
  have hnorm : ‖deriv^[m] gaussCoordFactor t‖
      = ‖Polynomial.eval (↑t : ℂ) p‖ * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    rw [hpf]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  have hexp : (Real.exp (-(1 / 2 : ℝ) * t ^ 2)) ^ n * Real.exp (b * t ^ 2)
      = Real.exp (-((n : ℝ) / 2 - b) * t ^ 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  calc ‖Polynomial.eval (↑t : ℂ) (p ^ n)
          * ((Real.exp (-((n : ℝ) / 2 - b) * t ^ 2) : ℝ) : ℂ)‖
      = ‖Polynomial.eval (↑t : ℂ) p‖ ^ n * Real.exp (-((n : ℝ) / 2 - b) * t ^ 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
          Polynomial.eval_pow, norm_pow]
    _ = ‖deriv^[m] gaussCoordFactor t‖ ^ n * Real.exp (b * t ^ 2) := by
        rw [hnorm, mul_pow, mul_assoc, hexp]

/-! ## The `d`-dimensional weighted integrability -/

/-- **The `d`-dimensional estimate**, from the 1-D one by the coordinate product: for `b < n/2`,

    ζ ↦ ‖∂^μ e^{-‖ζ‖²/2}‖^n · e^{b ∑ᵢ ζᵢ²}

is integrable on `X d`. `volume_pi` and `Integrable.fintype_prod` are exactly why this file works
on the sup-normed carrier rather than on `EuclideanSpace`. -/
theorem integrable_normPow_gaussDeriv (μ : Fin d → ℕ) (n : ℕ) {b : ℝ} (hb : b < (n : ℝ) / 2) :
    Integrable (fun ζ : X d =>
      ‖iteratedCoordDerivX μ (witnessGaussianX d) ζ‖ ^ n * Real.exp (b * ∑ i, (ζ i) ^ 2)) := by
  have hfac : (fun ζ : X d =>
        ‖iteratedCoordDerivX μ (witnessGaussianX d) ζ‖ ^ n * Real.exp (b * ∑ i, (ζ i) ^ 2))
      = fun ζ : X d => ∏ i, (‖deriv^[μ i] gaussCoordFactor (ζ i)‖ ^ n
          * Real.exp (b * (ζ i) ^ 2)) := by
    funext ζ
    rw [iteratedCoordDerivX_witnessGaussianX μ]
    rw [Finset.prod_mul_distrib]
    congr 1
    · change ‖∏ i, deriv^[μ i] gaussCoordFactor (ζ i)‖ ^ n
          = ∏ i, ‖deriv^[μ i] gaussCoordFactor (ζ i)‖ ^ n
      rw [norm_prod, ← Finset.prod_pow]
    · rw [Finset.mul_sum, Real.exp_sum]
  rw [hfac, volume_pi]
  exact Integrable.fintype_prod
    (f := fun (i : Fin d) (x : ℝ) =>
      ‖deriv^[μ i] gaussCoordFactor x‖ ^ n * Real.exp (b * x ^ 2))
    (μ := fun _ => (volume : Measure ℝ))
    (fun i => integrable_normPow_deriv_gaussCoordFactor (μ i) n hb)

/-! ## Absorbing the analytic weight -/

/-- `λ·s ≤ 2λ² + s²/8`, which is `(s - 4λ)² ≥ 0`. The one scalar inequality that makes a Gaussian
beat an exponential-linear weight, at every real `λ` and `s`. -/
theorem mul_le_two_sq_add_sq_div_eight (lam s : ℝ) : lam * s ≤ 2 * lam ^ 2 + s ^ 2 / 8 := by
  nlinarith [sq_nonneg (s - 4 * lam)]

/-- **The weight absorption.** `e^{λ⟨ζ⟩} ≤ e^{λ + 2λ²}·e^{(∑ᵢ ζᵢ²)/8}` for `0 ≤ λ`: the bracket is
at most `1 + ‖ζ‖` (`jbr_le_one_add_norm`), and `λ‖ζ‖ ≤ 2λ² + ‖ζ‖²/8`. The surviving Gaussian rate
is `1/8`, which is `< 1/2`. -/
theorem exp_mul_jbr_le_exp_normSq_div_eight {lam : ℝ} (hlam : 0 ≤ lam) (ζ : X d) :
    Real.exp (lam * jbr (xToEuclidean ζ))
      ≤ Real.exp (lam + 2 * lam ^ 2) * Real.exp ((∑ i, (ζ i) ^ 2) / 8) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : jbr (xToEuclidean ζ) ≤ 1 + ‖xToEuclidean ζ‖ := jbr_le_one_add_norm _
  have h2 : lam * jbr (xToEuclidean ζ) ≤ lam * (1 + ‖xToEuclidean ζ‖) :=
    mul_le_mul_of_nonneg_left h1 hlam
  have h3 : lam * ‖xToEuclidean ζ‖ ≤ 2 * lam ^ 2 + ‖xToEuclidean ζ‖ ^ 2 / 8 :=
    mul_le_two_sq_add_sq_div_eight lam _
  have h4 : ‖xToEuclidean ζ‖ ^ 2 = ∑ i, (ζ i) ^ 2 := normSq_xToEuclidean ζ
  rw [h4] at h3
  nlinarith [h2, h3]

/-! ## The deliverable -/

/-- **The one analytic fact `PhysicalDatum.lean` consumes.** For `0 ≤ λ` and `1 ≤ n`,

    ζ ↦ e^{λ⟨ζ⟩} · ‖∂^μ e^{-‖ζ‖²/2}‖^n

is integrable on `X d`, at **every** multi-index `μ` and **every** radius `λ`. The `L¹` field of
the datum is `n = 1` at `λ = λ₀`; the `L²` field is `n = 2` at `λ = 2λ₀`. -/
theorem integrable_expMulJbr_mul_normPow_gaussDeriv {lam : ℝ} (hlam : 0 ≤ lam)
    (μ : Fin d → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ζ : X d => Real.exp (lam * jbr (xToEuclidean ζ))
      * ‖iteratedCoordDerivX μ (witnessGaussianX d) ζ‖ ^ n) := by
  have hb : (1 : ℝ) / 8 < (n : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hdom := (integrable_normPow_gaussDeriv μ n hb).const_mul
    (Real.exp (lam + 2 * lam ^ 2))
  have hmeas : AEStronglyMeasurable (fun ζ : X d => Real.exp (lam * jbr (xToEuclidean ζ))
      * ‖iteratedCoordDerivX μ (witnessGaussianX d) ζ‖ ^ n) (volume : Measure (X d)) := by
    have hjbr : Continuous (fun ζ : X d => jbr (xToEuclidean ζ)) :=
      continuous_jbr_euclid.comp (piLpCLE d).symm.continuous
    exact ((Real.continuous_exp.comp (hjbr.const_mul lam)).mul
      (((contDiff_witnessGaussianX_deriv μ).continuous.norm).pow n)).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hw := exp_mul_jbr_le_exp_normSq_div_eight hlam ζ
  have hg : (0 : ℝ) ≤ ‖iteratedCoordDerivX μ (witnessGaussianX d) ζ‖ ^ n := by positivity
  calc Real.exp (lam * jbr (xToEuclidean ζ))
        * ‖iteratedCoordDerivX μ (witnessGaussianX d) ζ‖ ^ n
      ≤ (Real.exp (lam + 2 * lam ^ 2) * Real.exp ((∑ i, (ζ i) ^ 2) / 8))
        * ‖iteratedCoordDerivX μ (witnessGaussianX d) ζ‖ ^ n := by gcongr
    _ = Real.exp (lam + 2 * lam ^ 2)
        * (‖iteratedCoordDerivX μ (witnessGaussianX d) ζ‖ ^ n
            * Real.exp ((1 : ℝ) / 8 * ∑ i, (ζ i) ^ 2)) := by
        rw [show (1 : ℝ) / 8 * ∑ i, (ζ i) ^ 2 = (∑ i, (ζ i) ^ 2) / 8 by ring]
        ring

/-- Continuity of the weighted derivative, used for the measurability side conditions below. -/
theorem continuous_expMulJbr_mul_gaussDeriv (lam : ℝ) (μ : Fin d → ℕ) :
    Continuous (fun ζ : X d => Real.exp (lam * jbr (xToEuclidean ζ))
      * ‖iteratedCoordDerivX μ (witnessGaussianX d) ζ‖) := by
  have hjbr : Continuous (fun ζ : X d => jbr (xToEuclidean ζ)) :=
    continuous_jbr_euclid.comp (piLpCLE d).symm.continuous
  exact (Real.continuous_exp.comp (hjbr.const_mul lam)).mul
    (contDiff_witnessGaussianX_deriv μ).continuous.norm

/-- **`L¹`.** `e^{λ⟨ζ⟩}‖∂^μ e^{-‖ζ‖²/2}‖` is integrable, at every `μ` and every `0 ≤ λ`. -/
theorem integrable_expMulJbr_mul_gaussDeriv {lam : ℝ} (hlam : 0 ≤ lam) (μ : Fin d → ℕ) :
    Integrable (fun ζ : X d => Real.exp (lam * jbr (xToEuclidean ζ))
      * ‖iteratedCoordDerivX μ (witnessGaussianX d) ζ‖) := by
  refine (integrable_expMulJbr_mul_normPow_gaussDeriv hlam μ (n := 1) le_rfl).congr
    (Filter.Eventually.of_forall fun ζ => ?_)
  simp only [pow_one]

/-- **`L²`.** The same function is in `L²`: its square is the `n = 2` instance at radius `2λ`,
because `(e^{λ⟨ζ⟩}‖g‖)² = e^{2λ⟨ζ⟩}‖g‖²`. -/
theorem memLp_expMulJbr_mul_gaussDeriv {lam : ℝ} (hlam : 0 ≤ lam) (μ : Fin d → ℕ) :
    MemLp (fun ζ : X d => Real.exp (lam * jbr (xToEuclidean ζ))
      * ‖iteratedCoordDerivX μ (witnessGaussianX d) ζ‖) 2 (volume : Measure (X d)) := by
  rw [memLp_two_iff_integrable_sq_norm
    (continuous_expMulJbr_mul_gaussDeriv lam μ).aestronglyMeasurable]
  refine (integrable_expMulJbr_mul_normPow_gaussDeriv (lam := 2 * lam) (by linarith) μ
    (n := 2) (by norm_num)).congr (Filter.Eventually.of_forall fun ζ => ?_)
  have h2 : Real.exp (2 * lam * jbr (xToEuclidean ζ))
      = Real.exp (lam * jbr (xToEuclidean ζ)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  change Real.exp (2 * lam * jbr (xToEuclidean ζ))
        * ‖iteratedCoordDerivX μ (witnessGaussianX d) ζ‖ ^ 2
      = ‖Real.exp (lam * jbr (xToEuclidean ζ))
        * ‖iteratedCoordDerivX μ (witnessGaussianX d) ζ‖‖ ^ 2
  rw [h2, Real.norm_of_nonneg (by positivity), mul_pow]

end Limit

end LandauDamping
