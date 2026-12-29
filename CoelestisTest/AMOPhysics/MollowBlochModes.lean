import Coelestis.AMOPhysics.MollowBlochModes
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Tests for AM-21: a nonzero resonant drive and an underdamped mode with exact frequency. -/

namespace Coelestis.AMOPhysics.Test

open Matrix

/-- At Γ = Ω = 1, the steady-state quadrature is 2/3 and inversion is −1/3. -/
example : IsResonantBlochSteady 1 1 0 (2 / 3) (-1 / 3) := by
  norm_num [IsResonantBlochSteady]

/-- With Γ = 12 and Ω = 5 the underdamped frequency is exactly 4. -/
example : (((-9 : ℂ) + 4 * Complex.I) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
    resonantBlochGenerator 12 5).det = 0 := by
  have h := resonant_bloch_modes 12 5 (by norm_num) (-9 + 4 * Complex.I)
  have hFreq : Real.sqrt ((5 : ℝ) ^ 2 - (12 / 4) ^ 2) = 4 := by
    rw [show (5 : ℝ) ^ 2 - (12 / 4) ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h, hFreq]
  right
  left
  push_cast
  ring

-- ==== appended: R-LEDGER-E (Claude Opus 5.5 medium, 2026-12-25) ====

section QuantumRegression

open MeasureTheory Set Complex

/-- Non-vacuity: at `Γ = Ω = 1` (underdamped, `1/16 < 1`) the decaying coherence
`x = e^{-τ/2}`, `y = z = 0` satisfies the regression hypothesis. -/
lemma mollow_witness :
    IsResonantBlochCorrelation 1 1 (fun t : ℝ => cexp (-(1 / 2 : ℂ) * t)) 0 0 := by
  refine ⟨(Continuous.continuousWithinAt (by fun_prop)), continuousWithinAt_const,
    continuousWithinAt_const, fun t _ => ⟨?_, ?_, ?_⟩⟩
  · have hlin : HasDerivAt (fun t : ℝ => (-(1 / 2 : ℂ)) * (t : ℂ)) (-(1 / 2 : ℂ)) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-(1 / 2 : ℂ))
    convert hlin.cexp using 1
    push_cast; ring
  · simp
  · simp

example : 0 < (1 : ℝ) ∧ ((1 : ℝ) / 4) ^ 2 < 1 ^ 2 ∧
    IsResonantBlochCorrelation 1 1 (fun t : ℝ => cexp (-(1 / 2 : ℂ) * t)) 0 0 :=
  ⟨one_pos, by norm_num, mollow_witness⟩

/-- Known answer: the central line. For `x = e^{-τ/2}` the resolvent identity gives the
Lorentzian amplitude `∫₀^∞ e^{iωτ} e^{-τ/2} dτ = 1 / (1/2 - iω)`. -/
example (ω : ℝ) :
    ∫ t in Ioi (0 : ℝ), cexp (ω * I * t) * cexp (-(1 / 2 : ℂ) * t) = 1 / (1 / 2 - ω * I) := by
  have h := (resonantBlochCorrelation_resolvent one_pos mollow_witness ω).1
  have hne : (1 / 2 - ω * I : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  rw [eq_div_iff hne]
  simp only [ofReal_one] at h
  simpa [mul_comm] using h

/-- Known answer: the same transform computed directly with Mathlib's exponential integral. -/
example (ω : ℝ) :
    ∫ t in Ioi (0 : ℝ), cexp (ω * I * t) * cexp (-(1 / 2 : ℂ) * t) = 1 / (1 / 2 - ω * I) := by
  have hre : ((ω * I - 1 / 2 : ℂ)).re < 0 := by simp
  have h := integral_exp_mul_complex_Ioi hre 0
  simp only [ofReal_zero, mul_zero, Complex.exp_zero] at h
  have : (fun t : ℝ => cexp (ω * I * t) * cexp (-(1 / 2 : ℂ) * t)) =
      fun t : ℝ => cexp ((ω * I - 1 / 2) * t) := by
    funext t; rw [← Complex.exp_add]; ring_nf
  rw [this, h, show (ω * I - 1 / 2 : ℂ) = -(1 / 2 - ω * I) by ring, div_neg, neg_div, neg_neg]

end QuantumRegression

-- ==== appended: R-AM21 (Claude Opus 5.5 medium, 2026-12-26) ====

section IncoherentSpectrum

open MeasureTheory Set Complex

lemma mollow_hasDerivAt_cexp (c : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (c * t)) (cexp (c * t) * c) t := by
  have hlin : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul c
  exact hlin.cexp

/-- In the underdamped regime every initial vector is the start of a regression solution
(a sum of the three Bloch modes), so the initial-value hypotheses are satisfiable. -/
lemma mollow_solution_exists {Γ Ω : ℝ} (hUnder : (Γ / 4) ^ 2 < Ω ^ 2) (x₀ y₀ z₀ : ℂ) :
    ∃ x y z : ℝ → ℂ, IsResonantBlochCorrelation Γ Ω x y z ∧ x 0 = x₀ ∧ y 0 = y₀ ∧ z 0 = z₀ := by
  set μ := Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) with hμdef
  have hμpos : 0 < μ := Real.sqrt_pos.2 (sub_pos.2 hUnder)
  have hμ0 : (μ : ℂ) ≠ 0 := by exact_mod_cast hμpos.ne'
  have hμ : (μ : ℂ) ^ 2 = (Ω : ℂ) ^ 2 - ((Γ : ℂ) / 4) ^ 2 := by
    have := Real.sq_sqrt (sub_nonneg.2 hUnder.le); rw [← hμdef] at this; exact_mod_cast this
  have hΩ0 : (Ω : ℂ) ≠ 0 := by
    have : Ω ≠ 0 := by rintro rfl; nlinarith [sq_nonneg (Γ / 4)]
    exact_mod_cast this
  set lp : ℂ := -(3 * (Γ : ℂ) / 4) + μ * I with hlp
  set lm : ℂ := -(3 * (Γ : ℂ) / 4) - μ * I with hlm
  set s : ℂ := y₀ / Ω with hs
  set d : ℂ := (Γ * y₀ / (4 * Ω) - z₀) / (μ * I) with hd
  set a : ℂ := (s + d) / 2 with ha
  set b : ℂ := (s - d) / 2 with hb
  clear_value a b
  refine ⟨fun t => x₀ * cexp (-(Γ : ℂ) / 2 * t),
    fun t => Ω * (a * cexp (lp * t) + b * cexp (lm * t)),
    fun t => a * ((Γ : ℂ) / 4 - μ * I) * cexp (lp * t) + b * ((Γ : ℂ) / 4 + μ * I) * cexp (lm * t),
    ⟨Continuous.continuousWithinAt (by fun_prop), Continuous.continuousWithinAt (by fun_prop),
      Continuous.continuousWithinAt (by fun_prop), fun t _ => ⟨?_, ?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · convert (mollow_hasDerivAt_cexp (-(Γ : ℂ) / 2) t).const_mul x₀ using 1; ring
  · convert (((mollow_hasDerivAt_cexp lp t).const_mul a).add
      ((mollow_hasDerivAt_cexp lm t).const_mul b)).const_mul (Ω : ℂ) using 1
    simp only [hlp, hlm]; ring
  · convert ((mollow_hasDerivAt_cexp lp t).const_mul (a * ((Γ : ℂ) / 4 - μ * I))).add
      ((mollow_hasDerivAt_cexp lm t).const_mul (b * ((Γ : ℂ) / 4 + μ * I))) using 1
    simp only [hlp, hlm]
    linear_combination ((a * cexp (lp * t) + b * cexp (lm * t)) * (μ : ℂ) ^ 2) * I_sq -
      (a * cexp (lp * t) + b * cexp (lm * t)) * hμ
  · simp
  · simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ha, hb, hs]
    field_simp; ring
  · simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ha, hb, hs, hd]
    field_simp; ring_nf

/-- Non-vacuity: at `Γ = Ω = 1` the steady state, the regression hypothesis and the
steady-state starting values of `mollow_incoherent_spectrum` hold together. -/
example : IsResonantBlochSteady 1 1 0 (2 / 3) (-1 / 3) ∧
    ∃ x y z : ℝ → ℂ, IsResonantBlochCorrelation 1 1 x y z ∧
      x 0 = blochFluctuation 0 (2 / 3) (-1 / 3) mollowSigmaX ∧
      y 0 = blochFluctuation 0 (2 / 3) (-1 / 3) mollowSigmaY ∧
      z 0 = blochFluctuation 0 (2 / 3) (-1 / 3) mollowSigmaZ :=
  ⟨by norm_num [IsResonantBlochSteady], mollow_solution_exists (by norm_num) _ _ _⟩

/-- Known answer: at `Γ = Ω = 1` the initial correlations are `1/3`, `-i/9`, `2i/9`. -/
example : blochFluctuation 0 (2 / 3) (-1 / 3) mollowSigmaX = 1 / 3 ∧
    blochFluctuation 0 (2 / 3) (-1 / 3) mollowSigmaY = -I / 9 ∧
    blochFluctuation 0 (2 / 3) (-1 / 3) mollowSigmaZ = 2 * I / 9 := by
  obtain ⟨h1, h2, h3⟩ := mollow_initial_correlations (Γ := 1) (Ω := 1) (xs := 0) (ys := 2 / 3) (zs := -1 / 3) one_pos
    (by norm_num [IsResonantBlochSteady])
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; norm_num
  · rw [h2]; push_cast; ring
  · rw [h3]; push_cast; ring

/-- Known answer (sum rule): at `Γ = Ω = 1` the line weights `A₀ + 2 Re A±` equal the incoherent
intensity `⟨δσ₊ δσ₋⟩ = ρₑₑ - |⟨σ₋⟩|² = 1/3 - 1/9 = 2/9`. -/
example : mollowCentralCoeff 1 1 + 2 * mollowSidebandRe 1 1 = 2 / 9 ∧
    (blochFluctuation 0 (2 / 3) (-1 / 3) mollowSigmaX +
      I * blochFluctuation 0 (2 / 3) (-1 / 3) mollowSigmaY) / 2 = 2 / 9 := by
  obtain ⟨h1, h2, -⟩ := mollow_initial_correlations (Γ := 1) (Ω := 1) (xs := 0) (ys := 2 / 3) (zs := -1 / 3) one_pos
    (by norm_num [IsResonantBlochSteady])
  refine ⟨by norm_num [mollowCentralCoeff, mollowSidebandRe], ?_⟩
  rw [h1, h2]; push_cast
  linear_combination (-(1 : ℂ) / 18) * I_sq

end IncoherentSpectrum

end Coelestis.AMOPhysics.Test
