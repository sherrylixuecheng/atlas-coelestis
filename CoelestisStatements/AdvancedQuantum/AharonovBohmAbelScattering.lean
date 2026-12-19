import Mathlib

/-!
# QA-11 · Abel resummation of Aharonov–Bohm partial waves

Use the partial-wave prescription in which the scattering character for
angular momentum m is exp(iπ(|m|−|m−α|)). On the principal flux interval
the orders split into the nonpositive and positive ladders. Abel damping
makes each ladder geometric. Away from the forward point z = 1, their sum
has a finite limit with squared modulus 4 sin²(πα)/|1−z|². Flux is taken
modulo integers in the chosen angular momentum gauge.
The radial scattering construction supplying the partial-wave prescription
and the forward distribution are outside this result.
-/

set_option autoImplicit false
open Complex Filter
open scoped Topology
namespace Coelestis.AdvancedQuantum

/-- Scattering phase prescribed by the flux-shifted cylindrical order. -/
noncomputable def abPlanarCharacter (α : ℝ) (m : ℤ) : ℂ :=
  Complex.exp (((Real.pi * (|(m : ℝ)| - |(m : ℝ) - α|) : ℝ) : ℂ) * I)

/-- Two integer ladders with damping by powers of the radius r. -/
noncomputable def abAbelPartialWaves (α r : ℝ) (z : ℂ) : ℂ :=
  (∑' n : ℕ, (abPlanarCharacter α (-(n : ℤ)) - 1) * ((r : ℂ) * z⁻¹) ^ n) +
  (∑' n : ℕ, (abPlanarCharacter α (n + 1 : ℤ) - 1) * ((r : ℂ) * z) ^ (n + 1))

/-- The principal-flux amplitude away from the forward direction. -/
noncomputable def abAbelAmplitude (α : ℝ) (z : ℂ) : ℂ :=
  2 * I * (Real.sin (Real.pi * Int.fract α) : ℂ) * z / (1 - z)

/-- The regulated signature of both partial-wave ladders has an exact sum. -/
theorem ab_abel_partial_waves_sum {α r : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hr : 0 ≤ r) (hr₁ : r < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    abAbelPartialWaves α r z =
      (Complex.exp (-(↑(Real.pi * α) : ℂ) * I) - 1) * (1 - (r : ℂ) * z⁻¹)⁻¹ +
      (Complex.exp ((↑(Real.pi * α) : ℂ) * I) - 1) *
        ((r : ℂ) * z) * (1 - (r : ℂ) * z)⁻¹ := by
  sorry

/-- The normalized away-forward scattering amplitude is the Abel limit. -/
theorem ab_abel_scattering_limit (α : ℝ) {z : ℂ} (hz : ‖z‖ = 1) (hz₁ : z ≠ 1)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n < 1)
    (hlim : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => abAbelPartialWaves (Int.fract α) (r n) z) atTop
      (𝓝 (abAbelAmplitude α z)) := by
  sorry

/-- The normalized differential cross section has the characteristic
Aharonov–Bohm dependence away from the forward point. -/
theorem ab_abel_amplitude_modulus (α : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖abAbelAmplitude α z‖ ^ 2 =
      4 * Real.sin (Real.pi * Int.fract α) ^ 2 / ‖1 - z‖ ^ 2 := by
  sorry

/-- Integer flux shifts preserve the normalized scattering amplitude in the
principal gauge. -/
theorem ab_abel_amplitude_integer_shift (α : ℝ) (k : ℤ) (z : ℂ) :
    abAbelAmplitude (α + k) z = abAbelAmplitude α z := by
  sorry

end Coelestis.AdvancedQuantum
