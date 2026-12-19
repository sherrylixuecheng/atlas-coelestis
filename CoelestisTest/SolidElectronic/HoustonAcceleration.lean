import Coelestis.SolidElectronic.HoustonAcceleration

/-!
# Tests for the Houston-state acceleration theorem

Non-vacuity witnesses for the hypotheses of the Schrödinger, acceleration, Bloch-period and
amplitude theorems at concrete parameters, and known-answer checks of the definitions:
the band edges `ε(0) = −2t`, `ε(π) = 2t`, the Bloch period `2π` at `ħ = F = a = 1`,
the initial Bloch plane wave, and unit modulus of the Houston state at every site.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic.HoustonAccelerationTest

open Coelestis.SolidElectronic

/-- Known answer: band bottom `ε(0) = −2t`. -/
example (t : ℝ) : houstonBand t 0 = -2 * t := by
  simp [houstonBand]

/-- Known answer: band top `ε(π) = 2t`. -/
example (t : ℝ) : houstonBand t Real.pi = 2 * t := by
  simp [houstonBand]

/-- Known answer: the Bloch period at `ħ = F = a = 1` is `2π`. -/
example : houstonBlochPeriod 1 1 1 = 2 * Real.pi := by
  simp [houstonBlochPeriod]

/-- Known answer: with `θ₀ = 0`, the Houston state starts as the uniform state `ψₙ(0) = 1`. -/
example (hbar t F a : ℝ) (n : ℤ) : houstonState hbar t F a 0 0 n = 1 := by
  rw [houstonState_zero_time]; simp

/-- Known answer: the crystal momentum at `ħ = F = a = 1` grows linearly, `θ(τ) = θ₀ + τ`. -/
example (θ₀ τ : ℝ) : houstonPhase 1 1 1 θ₀ τ = θ₀ + τ := by
  simp [houstonPhase]

/-- The Houston state has unit modulus at every site and time (a plane wave). -/
example (hbar t F a θ₀ τ : ℝ) (n : ℤ) : ‖houstonState hbar t F a θ₀ τ n‖ = 1 := by
  rw [houstonState, Complex.norm_exp]
  simp

/-- Known answer: BS-30's chain velocity at the band centre `θ = π/2` is `2ta/ħ`. -/
example (hbar t a : ℝ) : houstonVelocity hbar t a (Real.pi / 2) = hbar⁻¹ * (2 * t * a) := by
  simp [houstonVelocity]

/-- Non-vacuity: the Schrödinger equation at `ħ = t = F = a = 1`. -/
example (θ₀ τ : ℝ) (n : ℤ) :
    Complex.I * ((1 : ℝ) : ℂ) * deriv (fun s => houstonState 1 1 1 1 θ₀ s n) τ =
      forceChainHamiltonian 1 1 1 (houstonState 1 1 1 1 θ₀ τ) n :=
  houstonState_schrodinger 1 1 1 1 θ₀ τ one_ne_zero n

/-- Non-vacuity: the acceleration theorem with `ħ = 1`, `a = 2`, `F = 3`. -/
example (θ₀ τ : ℝ) : (1 : ℝ) * deriv (fun s => houstonPhase 1 3 2 θ₀ s / 2) τ = 3 :=
  acceleration_theorem 1 3 2 θ₀ τ one_ne_zero two_ne_zero

/-- Non-vacuity: the Bloch-period return at `ħ = F = a = 1`. -/
example (θ₀ τ : ℝ) :
    houstonPhase 1 1 1 θ₀ (τ + houstonBlochPeriod 1 1 1) = houstonPhase 1 1 1 θ₀ τ + 2 * Real.pi :=
  houstonPhase_add_blochPeriod 1 1 1 θ₀ τ one_ne_zero (by norm_num)

/-- Non-vacuity and known answer: at `t = 1`, `F = 2` the peak-to-peak amplitude `4|t|/|F|` is `2`. -/
example (θ₀ x₀ : ℝ) : ∃ τ τ' : ℝ,
    |semiclassicalPosition 1 1 2 1 θ₀ x₀ τ - semiclassicalPosition 1 1 2 1 θ₀ x₀ τ'| = 2 := by
  obtain ⟨τ, τ', h⟩ := semiclassicalPosition_amplitude 1 1 2 1 θ₀ x₀ one_ne_zero (by norm_num)
  exact ⟨τ, τ', by rw [h]; norm_num⟩

end Coelestis.SolidElectronic.HoustonAccelerationTest
