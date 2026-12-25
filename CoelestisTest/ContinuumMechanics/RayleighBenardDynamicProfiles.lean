import Coelestis.ContinuumMechanics.RayleighBenardDynamicProfiles

/-! FL-20 · Tests for the nondecaying vertical normal-mode theorem.

Known answers: the vertical operator sends a purely imaginary constant `i` to `-k² i`, and sends
the real sine profile `sin(πz)` at `k = π` to `-2π² sin(πz)`.
Witness: the marginal stationary mode `σ = 0`, `Pr = 1`, `k = π`, `Ra = 8π⁴`,
`w = sin(πz)`, `θ = sin(πz)/(2π²)` satisfies the boundary conditions and both vertical
equations; the theorem returns `σ.im = 0` and `27π⁴/4 ≤ 8π⁴`. -/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics

open Coelestis.ContinuumMechanics

example (z : ℝ) : rayleighComplexVertical 2 (fun _ => Complex.I) z = -4 * Complex.I := by
  apply Complex.ext <;>
    norm_num [rayleighComplexVertical, rayleighBenardVertical, Complex.mul_re, Complex.mul_im]

private theorem sine_deriv_two (n : ℕ) (A : ℝ) (z : ℝ) :
    deriv (deriv (rayleighBenardSine n A)) z =
      -((n : ℝ) * Real.pi) ^ 2 * rayleighBenardSine n A z := by
  let α := (n : ℝ) * Real.pi
  have hArg (x : ℝ) : HasDerivAt (fun y : ℝ => α * y) α x := by
    simpa using (hasDerivAt_id x).const_mul α
  have hD : deriv (rayleighBenardSine n A) =
      fun x => (A * α) * Real.cos (α * x) := by
    funext x
    have hSin := ((hArg x).sin.const_mul A).deriv
    unfold rayleighBenardSine
    change deriv (fun y => A * Real.sin (α * y)) x = _
    rw [hSin]
    ring
  rw [hD]
  have hCos := ((hArg z).cos.const_mul (A * α)).deriv
  rw [hCos]
  unfold rayleighBenardSine
  change _ = -α ^ 2 * (A * Real.sin (α * z))
  ring

private theorem vertical_sine (n : ℕ) (k A : ℝ) :
    rayleighBenardVertical k (rayleighBenardSine n A) =
      rayleighBenardSine n (-(k ^ 2 + ((n : ℝ) * Real.pi) ^ 2) * A) := by
  funext z
  rw [rayleighBenardVertical, sine_deriv_two]
  unfold rayleighBenardSine
  ring

/-- On real profiles the complex operator is the real one. -/
private theorem complex_vertical_ofReal (k : ℝ) (u : ℝ → ℝ) :
    rayleighComplexVertical k (fun z => (u z : ℂ)) =
      fun z => ((rayleighBenardVertical k u z : ℝ) : ℂ) := by
  funext z
  apply Complex.ext
  · simp only [rayleighComplexVertical, Complex.ofReal_re]
  · simp only [rayleighComplexVertical, Complex.ofReal_im]
    simp [rayleighBenardVertical]

private theorem sine_contDiff (A : ℝ) : ContDiff ℝ 2 (rayleighBenardSine 1 A) := by
  unfold rayleighBenardSine
  fun_prop

/-- Known answer: `(D² - π²) sin(πz) = -2π² sin(πz)`. -/
example (z : ℝ) :
    rayleighComplexVertical Real.pi (fun y => ((rayleighBenardSine 1 1 y : ℝ) : ℂ)) z =
      -2 * Real.pi ^ 2 * Real.sin (Real.pi * z) := by
  rw [complex_vertical_ofReal, vertical_sine]
  simp only [rayleighBenardSine]
  push_cast
  ring

/-- Witness: a marginal stationary mode above threshold satisfies every hypothesis. -/
example : (0 : ℂ).im = 0 ∧ 27 * Real.pi ^ 4 / 4 ≤ 8 * Real.pi ^ 4 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsin0 : ∀ A, rayleighBenardSine 1 A 0 = 0 := by simp [rayleighBenardSine]
  have hsin1 : ∀ A, rayleighBenardSine 1 A 1 = 0 := by simp [rayleighBenardSine]
  refine rayleigh_benard_nondamped_vertical_profile Real.pi 1 (8 * Real.pi ^ 4) 0
    Real.pi_pos one_pos (by simp)
    (fun z => ((rayleighBenardSine 1 1 z : ℝ) : ℂ))
    (fun z => ((rayleighBenardSine 1 (1 / (2 * Real.pi ^ 2)) z : ℝ) : ℂ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa using sine_contDiff 1
  · simpa using (contDiff_const : ContDiff ℝ 2 fun _ : ℝ => (0 : ℝ))
  · simpa using sine_contDiff _
  · simpa using (contDiff_const : ContDiff ℝ 2 fun _ : ℝ => (0 : ℝ))
  · simpa [complex_vertical_ofReal, vertical_sine] using sine_contDiff _
  · simpa [complex_vertical_ofReal] using (contDiff_const : ContDiff ℝ 2 fun _ : ℝ => (0 : ℝ))
  · simp [hsin0]
  · simp [hsin1]
  · simp [hsin0]
  · simp [hsin1]
  · simp [complex_vertical_ofReal, vertical_sine, hsin0]
  · simp [complex_vertical_ofReal, vertical_sine, hsin1]
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [Ne, Complex.ofReal_eq_zero]
    unfold rayleighBenardSine
    rw [show ((1 : ℕ) : ℝ) * Real.pi * (1 / 2) = Real.pi / 2 by push_cast; ring,
      Real.sin_pi_div_two]
    norm_num
  · intro z
    simp only [complex_vertical_ofReal, vertical_sine]
    simp only [rayleighBenardSine]
    push_cast
    field_simp
    ring
  · intro z
    simp only [complex_vertical_ofReal, vertical_sine]
    simp only [rayleighBenardSine]
    push_cast
    field_simp
    ring

end CoelestisTest.ContinuumMechanics
