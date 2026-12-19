import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Harmonic forcing and the displacement resonance (CM-40)

For the scalar oscillator with mass m, damping γ, and stiffness k, a sinusoidal force
has a sinusoidal particular solution. Solving for the cosine and sine coefficients
gives a squared amplitude with denominator (k − mω²)² + (γω)². Completing the square
in ω² places the displacement resonance below the natural frequency when damping
is positive and weak enough. No claim about the time-domain transients is needed.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

/-- The real sinusoidal particular solution satisfies the damped driven equation. -/
theorem driven_damped_oscillator_ode
    (m γ k F ω : ℝ) (hγ : 0 < γ) (hω : 0 < ω) :
    let detuning := k - m * ω ^ 2
    let damping := γ * ω
    let denom := detuning ^ 2 + damping ^ 2
    let a := F * detuning / denom
    let b := F * damping / denom
    let x := fun t => a * Real.cos (ω * t) + b * Real.sin (ω * t)
    ∀ t, m * deriv (deriv x) t + γ * deriv x t + k * x t = F * Real.cos (ω * t) := by
  dsimp only
  let d := k - m * ω ^ 2
  let q := γ * ω
  let Q := d ^ 2 + q ^ 2
  let a := F * d / Q
  let b := F * q / Q
  let x := fun t => a * Real.cos (ω * t) + b * Real.sin (ω * t)
  let v := fun t => a * (-Real.sin (ω * t) * ω) + b * (Real.cos (ω * t) * ω)
  change ∀ t, m * deriv (deriv x) t + γ * deriv x t + k * x t = F * Real.cos (ω * t)
  have hVel (t : ℝ) : HasDerivAt x (v t) t := by
    have hArg := (hasDerivAt_id' t).const_mul ω
    simpa only [x, v, Pi.add_def, mul_one] using ((hArg.cos).const_mul a).add ((hArg.sin).const_mul b)
  have hAcc (t : ℝ) : HasDerivAt v (-(ω ^ 2) * x t) t := by
    have hArg := (hasDerivAt_id' t).const_mul ω
    exact ((((hArg.sin).fun_neg).mul_const ω |>.const_mul a).add
      (((hArg.cos).mul_const ω).const_mul b)).congr_deriv (by dsimp [x]; ring)
  have hQ : Q ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg d)
    (sq_pos_of_pos (mul_pos hγ hω))).ne'
  intro t
  rw [show deriv x = v from funext fun s => (hVel s).deriv, (hAcc t).deriv]
  dsimp [x, v, a, b]
  field_simp [hQ]
  dsimp [Q, d, q]
  ring

/-- The squared Euclidean norm of the two quadrature coefficients is the squared amplitude. -/
theorem driven_damped_oscillator_amplitude_sq
    (m γ k F ω : ℝ) (hγ : 0 < γ) (hω : 0 < ω) :
    let d := k - m * ω ^ 2
    let q := γ * ω
    let Q := d ^ 2 + q ^ 2
    (F * d / Q) ^ 2 + (F * q / Q) ^ 2 = F ^ 2 / Q := by
  dsimp only
  have hQ : (k - m * ω ^ 2) ^ 2 + (γ * ω) ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hγ hω))).ne'
  field_simp

/-- Under weak damping, the positive displacement resonance maximizes squared amplitude. -/
theorem driven_damped_oscillator_displacement_resonance
    (m γ k F : ℝ) (hm : 0 < m) (hγ : 0 < γ) (hWeak : γ ^ 2 < 2 * m * k) :
    let ωPeak := Real.sqrt (k / m - γ ^ 2 / (2 * m ^ 2))
    let ampSq := fun ω : ℝ => F ^ 2 / ((k - m * ω ^ 2) ^ 2 + (γ * ω) ^ 2)
    0 < ωPeak ∧ ∀ ω > 0, ampSq ω ≤ ampSq ωPeak := by
  let y := k / m - γ ^ 2 / (2 * m ^ 2)
  have hm2 : 0 < 2 * m ^ 2 := by positivity
  have hy : 0 < y := by
    have hExpr : y = (2 * m * k - γ ^ 2) / (2 * m ^ 2) := by
      dsimp [y]
      field_simp
    rw [hExpr]
    exact div_pos (sub_pos.mpr hWeak) hm2
  refine ⟨Real.sqrt_pos.mpr hy, ?_⟩
  intro ω _
  dsimp only
  change F ^ 2 / ((k - m * ω ^ 2) ^ 2 + (γ * ω) ^ 2) ≤
    F ^ 2 / ((k - m * (Real.sqrt y) ^ 2) ^ 2 + (γ * Real.sqrt y) ^ 2)
  have hγPeak : 0 < γ * Real.sqrt y := mul_pos hγ (Real.sqrt_pos.mpr hy)
  have hPeak : 0 < (k - m * (Real.sqrt y) ^ 2) ^ 2 + (γ * Real.sqrt y) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hγPeak)
  apply div_le_div_of_nonneg_left (sq_nonneg F) hPeak
  rw [mul_pow γ (Real.sqrt y), Real.sq_sqrt hy.le]
  have hLinear : 2 * m ^ 2 * y = 2 * m * k - γ ^ 2 := by
    dsimp [y]
    field_simp
  have hSquare : (k - m * ω ^ 2) ^ 2 + (γ * ω) ^ 2 -
      ((k - m * y) ^ 2 + γ ^ 2 * y) = (m * (ω ^ 2 - y)) ^ 2 := by
    linear_combination (ω ^ 2 - y) * hLinear
  linarith [sq_nonneg (m * (ω ^ 2 - y))]

end Coelestis.ClassicalMechanics
