import CoelestisStatements.ContinuumMechanics.RayleighBenard
import Mathlib

/-!
# Free-free Boussinesq sine modes (FL-20)

After horizontal Fourier separation, the stationary vertical equations are
L²w = Ra k²θ and −Lθ = w, with L = d²/dz² − k². The sine profiles satisfy
both plate conditions on w, its second derivative, and θ. Evaluating
these profiles at their first interior antinode shows that the vertical
equations within the specified sine ansatz are equivalent to the modal
amplitude equations. Completeness of the vertical sine expansion for
the underlying PDE remains separate.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- Vertical Laplacian after horizontal Fourier separation. -/
noncomputable def rayleighBenardVertical (k : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (deriv u) z - k ^ 2 * u z

/-- A sine profile in a layer of unit height. -/
noncomputable def rayleighBenardSine (n : ℕ) (A : ℝ) (z : ℝ) : ℝ :=
  A * Real.sin (((n : ℝ) * Real.pi) * z)

private theorem rayleighBenardSine_deriv_two (n : ℕ) (A : ℝ) (z : ℝ) :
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

private theorem rayleighBenardVertical_sine (n : ℕ) (k A : ℝ) :
    rayleighBenardVertical k (rayleighBenardSine n A) =
      rayleighBenardSine n (-(k ^ 2 + ((n : ℝ) * Real.pi) ^ 2) * A) := by
  funext z
  rw [rayleighBenardVertical, rayleighBenardSine_deriv_two]
  unfold rayleighBenardSine
  ring

/-- In the sine ansatz, the stationary vertical equations and the amplitude equations are equivalent. -/
theorem rayleigh_benard_sine_mode_iff (n : ℕ) (hn : 0 < n) (k Ra w θ : ℝ) :
    let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
    (∀ z : ℝ,
      rayleighBenardVertical k (rayleighBenardVertical k (rayleighBenardSine n w)) z =
        Ra * k ^ 2 * rayleighBenardSine n θ z ∧
      -rayleighBenardVertical k (rayleighBenardSine n θ) z = rayleighBenardSine n w z) ↔
      q ^ 2 * w = Ra * k ^ 2 * θ ∧ q * θ = w := by
  dsimp only
  simp_rw [rayleighBenardVertical_sine, rayleighBenardSine]
  let α := (n : ℝ) * Real.pi
  have hα : α ≠ 0 := mul_ne_zero (by exact_mod_cast hn.ne') Real.pi_ne_zero
  constructor
  · intro h
    have hArg : α * (Real.pi / (2 * α)) = Real.pi / 2 := by field_simp [hα] <;> ring
    have hAntinode := h (Real.pi / (2 * α))
    rw [show (n : ℝ) * Real.pi = α by rfl, hArg, Real.sin_pi_div_two] at hAntinode
    obtain ⟨h1, h2⟩ := hAntinode
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩ z
    exact ⟨by linear_combination Real.sin (α * z) * h1,
      by linear_combination Real.sin (α * z) * h2⟩

/-- The sine profile and its second derivative vanish at both free plates. -/
theorem rayleigh_benard_sine_plate_conditions (n : ℕ) (A : ℝ) :
    rayleighBenardSine n A 0 = 0 ∧ rayleighBenardSine n A 1 = 0 ∧
    deriv (deriv (rayleighBenardSine n A)) 0 = 0 ∧
    deriv (deriv (rayleighBenardSine n A)) 1 = 0 := by
  have hz : rayleighBenardSine n A 0 = 0 := by simp [rayleighBenardSine]
  have ho : rayleighBenardSine n A 1 = 0 := by
    simp [rayleighBenardSine, Real.sin_nat_mul_pi]
  exact ⟨hz, ho, by rw [rayleighBenardSine_deriv_two, hz, mul_zero],
    by rw [rayleighBenardSine_deriv_two, ho, mul_zero]⟩

end Coelestis.ContinuumMechanics
