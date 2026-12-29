import Coelestis.SoftMatter.TubeMidpointResetDiffusion
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# PS-11 · Discrete fixed-tube reptation with Rouse drag and Gaussian coil resets

A coherent curvilinear hop of length `a` moves all `N` beads. Each bead
contributes linear drag with coefficient `ζ`. Force-local detailed balance
at thermal energy `θ` sets the ratio of forward and backward rates. Combining
the derivative of this ratio with the sum of bead drags determines the rates
at zero force. The unbiased walk uses its exponential holding law. A fresh
coil at each midpoint reset uses independent Gaussian statistical segments,
with coordinate variance `b²/3` per segment.

The clock and coil models feed the actual stopped displacement of PS-87.
Independent complete resets and their independent Gaussian coil displacements
are model inputs. There is no continuum passage, contour-length fluctuation
or constraint release in this lattice model.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Coelestis.SoftMatter

/-- The coordinate law of the sum of the equilibrium Gaussian segment projections. -/
noncomputable def tubeGaussianCoilLaw (N : ℕ) (b : ℝ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin N => gaussianReal 0 (Real.toNNReal (b ^ 2 / 3)))).map
    (fun segments : Fin N → ℝ => ∑ i, segments i)

/-- The nonnegative waiting law of the total rate of the two competing hops. -/
noncomputable def tubeExponentialHopLaw (rate : ℝ) : Measure ℝ≥0∞ :=
  (expMeasure rate).map ENNReal.ofReal

/-- Local detailed balance and the derivative of the beadwise drag balance fix
the common unbiased rate. The test force couples to signed hop length. -/
theorem tube_rouse_unbiased_rate {N : ℕ} (hN : 0 < N)
    (a ζ θ : ℝ) (ha : 0 < a) (hζ : 0 < ζ) (hθ : 0 < θ)
    (forward backward : ℝ → ℝ) (hBack : DifferentiableAt ℝ backward 0)
    (hBalance : forward =ᶠ[𝓝 (0 : ℝ)] fun f => Real.exp (a * f / θ) * backward f)
    (hDrag : HasDerivAt
      (fun f => ∑ _ : Fin N, ζ * (a * (forward f - backward f))) 1 0) :
    forward 0 = θ / (a ^ 2 * ζ * (N : ℝ)) ∧ backward 0 = forward 0 := by
  have hZero := hBalance.eq_of_nhds
  simp at hZero
  have hExponent : HasDerivAt (fun f : ℝ => a * f / θ) (a / θ) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul a |>.div_const θ).congr_deriv (by simp)
  have hForward : HasDerivAt forward (a / θ * backward 0 + deriv backward 0) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq _ hBalance
    simpa only [Pi.mul_def, mul_zero, zero_div, Real.exp_zero, one_mul] using
      (hExponent.exp.mul hBack.hasDerivAt)
  have hBead : HasDerivAt (fun f => ζ * (a * (forward f - backward f)))
      (ζ * (a * (a / θ * backward 0))) 0 := by
    simpa using ((hForward.sub hBack.hasDerivAt).const_mul a).const_mul ζ
  have hSum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) (fun _ _ => hBead)
  have hEquation := hSum.unique hDrag
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hEquation
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hRate : backward 0 = θ / (a ^ 2 * ζ * (N : ℝ)) := by
    apply (eq_div_iff (show a ^ 2 * ζ * (N : ℝ) ≠ 0 by positivity)).2
    have h := (div_eq_iff hθ.ne').mp (show (N : ℝ) * (ζ * (a * (a * backward 0))) / θ = 1 by
      calc
        _ = (N : ℝ) * (ζ * (a * (a / θ * backward 0))) := by
          field_simp [hθ.ne']
        _ = 1 := hEquation)
    linear_combination h
  exact ⟨hZero.trans hRate, hZero.symm⟩

/-- The exponential waiting law has finite mean equal to the reciprocal of its rate. -/
theorem tube_exponential_hop_mean (rate : ℝ) (hRate : 0 < rate) :
    (∫⁻ t, t ∂tubeExponentialHopLaw rate) = ENNReal.ofReal (1 / rate) := by
  have hMeasPDF : Measurable (exponentialPDF rate) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal rate)
  have hGamma : Real.Gamma (2 : ℝ) = 1 := by simp
  have hMeasGamma : Measurable (gammaPDF 2 rate) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 2 rate)
  have hPDF (x : ℝ) : exponentialPDF rate x * ENNReal.ofReal x =
      ENNReal.ofReal (1 / rate) * gammaPDF 2 rate x := by
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ rate * Real.exp (-(rate * x))),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / rate),
        Real.rpow_two, hGamma, div_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      congr 1
      field_simp [hRate.ne']
    · have hx' := lt_of_not_ge hx
      rw [exponentialPDF_of_neg hx', gammaPDF_of_neg hx', zero_mul, mul_zero]
  calc
    (∫⁻ t, t ∂tubeExponentialHopLaw rate) =
        ∫⁻ x : ℝ, ENNReal.ofReal x ∂expMeasure rate :=
      lintegral_map measurable_id ENNReal.measurable_ofReal
    _ = ∫⁻ x, exponentialPDF rate x * ENNReal.ofReal x := by
      exact lintegral_withDensity_eq_lintegral_mul volume hMeasPDF ENNReal.measurable_ofReal
    _ = ∫⁻ x, ENNReal.ofReal (1 / rate) * gammaPDF 2 rate x := lintegral_congr hPDF
    _ = _ := by
      rw [lintegral_const_mul _ hMeasGamma,
        lintegral_gammaPDF_eq_one (by norm_num) hRate, mul_one]

/-- The Gaussian coil law is centered and has one-coordinate variance `N b² / 3`. -/
theorem tube_gaussian_coil_moments (N : ℕ) (b : ℝ) :
    MemLp (id : ℝ → ℝ) 2 (tubeGaussianCoilLaw N b) ∧
    (∫ x, x ∂tubeGaussianCoilLaw N b) = 0 ∧
    (∫ x, x ^ 2 ∂tubeGaussianCoilLaw N b) = (N : ℝ) * b ^ 2 / 3 := by
  let v := Real.toNNReal (b ^ 2 / 3)
  let g := gaussianReal 0 v
  let μ := Measure.pi (fun _ : Fin N => g)
  let X (i : Fin N) (x : Fin N → ℝ) := x i
  let S : (Fin N → ℝ) → ℝ := ∑ i : Fin N, X i
  have hEval (i : Fin N) : MeasurePreserving (X i) μ g :=
    measurePreserving_eval (fun _ : Fin N => g) i
  have hX (i : Fin N) : MemLp (X i) 2 μ :=
    (memLp_id_gaussianReal 2).comp_measurePreserving (hEval i)
  have hS : MemLp S 2 μ := memLp_finsetSum' _ (fun i _ => hX i)
  have hXMean (i : Fin N) : (∫ x, X i x ∂μ) = 0 :=
    (hEval i).hasLaw.integral_eq.trans integral_id_gaussianReal
  have hXVar (i : Fin N) : variance (X i) μ = v :=
    (hEval i).hasLaw.variance_eq.trans variance_id_gaussianReal
  have hMean : (∫ x, S x ∂μ) = 0 := by
    simp only [S, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
    simp [hXMean]
  have hIndep : iIndepFun X μ :=
    iIndepFun_pi (X := fun _ : Fin N => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)
  have hVar : variance S μ = (N : ℝ) * (b ^ 2 / 3) := by
    have hv := IndepFun.variance_sum (s := (Finset.univ : Finset (Fin N)))
      (fun i _ => hX i) (fun _ _ _ _ hij => hIndep.indepFun hij)
    have hvReal : (v : ℝ) = b ^ 2 / 3 := Real.coe_toNNReal _ (by positivity)
    simpa only [S, hXVar, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hvReal] using hv
  have hLaw : tubeGaussianCoilLaw N b = μ.map S := by
    unfold tubeGaussianCoilLaw
    congr 1
    funext x
    simp only [S, X, Finset.sum_apply]
  rw [hLaw]
  refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id hS.aemeasurable).2 hS, ?_, ?_⟩
  · exact (integral_map hS.aemeasurable (f := fun x : ℝ => x)
      aestronglyMeasurable_id).trans hMean
  · have hSquare : Continuous (fun x : ℝ => x ^ 2) := continuous_id.pow 2
    have hSqInt : (∫ x : ℝ, x ^ 2 ∂μ.map S) = ∫ x : Fin N → ℝ, S x ^ 2 ∂μ :=
      integral_map (μ := μ) (φ := S) (f := fun x : ℝ => x ^ 2)
        hS.aemeasurable hSquare.aestronglyMeasurable
    rw [hSqInt, ← variance_of_integral_eq_zero hS.aemeasurable hMean, hVar]
    ring

/-- The Rouse-calibrated hopping law and Gaussian coil resets give the cubic
mean disengagement time and the inverse-square coordinate diffusivity. -/
theorem tube_rouse_reptation (N : ℕ) (hN : 0 < N)
    (a b ζ θ : ℝ) (ha : 0 < a) (hζ : 0 < ζ) (hθ : 0 < θ)
    (forward backward : ℝ → ℝ) (hBack : DifferentiableAt ℝ backward 0)
    (hBalance : forward =ᶠ[𝓝 (0 : ℝ)] fun f => Real.exp (a * f / θ) * backward f)
    (hDrag : HasDerivAt
      (fun f => ∑ _ : Fin N, ζ * (a * (forward f - backward f))) 1 0)
    (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hHoldLaw : ν = tubeExponentialHopLaw (forward 0 + backward 0))
    (hCoilLaw : ρ = tubeGaussianCoilLaw N b) :
    let μ := tubeResetMeasure ν
    let Q := tubeResetStepMeasure ρ
    let D := tubeMidpointResetWait N
    (∫ runs, D 0 runs ∂μ) = (a ^ 2 * ζ / (2 * θ)) * (N : ℝ) ^ 3 ∧
      ∃ P : ℝ → (ℕ → TubeResetState) → ℕ, (∀ t, Measurable (P t)) ∧
        (∀ᵐ runs ∂μ, ∀ t : ℝ, 0 ≤ t →
          tubeRenewalEpoch D (P t runs) runs ≤ t ∧ t < tubeRenewalEpoch D (P t runs + 1) runs) ∧
        (∀ t : ℝ, 0 ≤ t →
          Integrable (fun state => tubeResetDisplacement P t state ^ 2) (μ.prod Q)) ∧
        Tendsto (fun t : ℝ => (∫ runs, (P t runs : ℝ) ∂μ) / t) atTop
          (𝓝 (1 / ((a ^ 2 * ζ / (2 * θ)) * (N : ℝ) ^ 3))) ∧
        Tendsto (fun t : ℝ => (∫ state, tubeResetDisplacement P t state ^ 2 ∂μ.prod Q) / (2 * t))
          atTop (𝓝 ((θ * b ^ 2 / (3 * a ^ 2 * ζ)) / (N : ℝ) ^ 2)) := by
  obtain ⟨hForward, hBackward⟩ :=
    tube_rouse_unbiased_rate hN a ζ θ ha hζ hθ forward backward hBack hBalance hDrag
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hRate : 0 < forward 0 + backward 0 := by
    rw [hBackward, hForward]
    positivity
  have hHold := tube_exponential_hop_mean (forward 0 + backward 0) hRate
  rw [← hHoldLaw] at hHold
  have hFinite : (∫⁻ s, s ∂ν) ≠ ∞ := hHold.trans_ne ENNReal.ofReal_ne_top
  have hMean : (∫⁻ s, s ∂ν).toReal = a ^ 2 * ζ * (N : ℝ) / (2 * θ) := by
    rw [hHold, ENNReal.toReal_ofReal (by positivity), hBackward, hForward]
    field_simp [ha.ne', hζ.ne', hθ.ne', hNreal.ne']; ring
  obtain ⟨hSteps, hCenter, hSecond⟩ := tube_gaussian_coil_moments N b
  rw [← hCoilLaw] at hSteps hCenter hSecond
  exact tube_midpoint_reset_diffusion ν ρ N hN a b ζ θ ha hζ hθ hFinite hMean hSteps hCenter hSecond

end Coelestis.SoftMatter
