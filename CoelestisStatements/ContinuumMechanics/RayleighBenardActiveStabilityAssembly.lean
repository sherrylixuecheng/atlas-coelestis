import CoelestisStatements.ContinuumMechanics.RayleighBenardThreeDimensionalTorus

/-!
# FL-20 · Below-onset energy of the constructed active evolution

Rayleigh's continuous neutral-curve lower bound controls a common Lyapunov
energy in normalized longitudinal and temperature amplitudes, including
negative and zero Rayleigh parameters. The estimates apply to the actual
periodic active dynamics and sum by the Hilbert Fourier expansion.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- The neutral-curve lower bound gives one coercive weighted energy for
all active kinetic-temperature coefficients, uniformly in horizontal
wavenumber and positive vertical mode. -/
theorem rayleigh_benard_active_lyapunov (Pr Ra : ℝ) (hPr : 0 < Pr)
    (hRa : Ra < 27 * Real.pi ^ 4 / 4) :
    ∃ γ > 0, ∃ μ > 0, ∀ (k : ℝ) (n : ℕ), 0 < k → 1 ≤ n →
      let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
      let s := k / Real.sqrt q
      ∀ a b : ℝ, -(Pr * q) * a ^ 2 + (Pr * Ra + γ) * s * a * b - γ * q * b ^ 2 ≤
        -(μ * q) * (a ^ 2 + γ * b ^ 2) := by
  sorry

/-- The kinetic-temperature square norm of the actual active modal
trajectory decays below the continuous free-free onset threshold. -/
theorem rayleigh_benard_active_modal_decay (Pr Ra : ℝ) (hPr : 0 < Pr)
    (hRa : Ra < 27 * Real.pi ^ 4 / 4) :
    ∃ γ > 0, ∃ μ > 0, ∀ (k : ℝ) (n : ℕ), 0 < k → 1 ≤ n →
      let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
      let s := k / Real.sqrt q
      ∀ A T : ℝ → ℂ,
        (∀ t, HasDerivAt A (((-(Pr * q) : ℝ) : ℂ) * A t + ((Pr * Ra * s : ℝ) : ℂ) * T t) t ∧
          HasDerivAt T ((s : ℂ) * A t - (q : ℂ) * T t) t) →
        ∀ t ≥ 0, ‖A t‖ ^ 2 + γ * ‖T t‖ ^ 2 ≤
          (‖A 0‖ ^ 2 + γ * ‖T 0‖ ^ 2) * Real.exp (-(2 * μ * q) * t) := by
  sorry

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal lp

local notation "SpatialLayer" => Lp ℂ 2
  (Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ))))

/-- The uniform active-mode bound sums to the Hilbert energy bound.
The square-summable initial data and modal estimate give actual summed
energy at every nonnegative time. -/
theorem rayleigh_benard_spatial_active_torus_total_energy (γ c : ℝ) (hγ : 0 ≤ γ)
    (a₀ θ₀ : SpatialLayer) (A T : (Fin 3 → ℤ) → ℝ → ℂ)
    (hMode : ∀ (j : Fin 3 → ℤ) (t : ℝ), 0 ≤ t →
      ‖A j t‖ ^ 2 + γ * ‖T j t‖ ^ 2 ≤
        (‖mFourierBasis.repr a₀ j‖ ^ 2 + γ * ‖mFourierBasis.repr θ₀ j‖ ^ 2) * Real.exp (-c * t)) :
    ∀ t ≥ 0, Summable (fun j => ‖A j t‖ ^ 2 + γ * ‖T j t‖ ^ 2) ∧
      (∑' j, (‖A j t‖ ^ 2 + γ * ‖T j t‖ ^ 2)) ≤
        (‖a₀‖ ^ 2 + γ * ‖θ₀‖ ^ 2) * Real.exp (-c * t) := by
  sorry

/-- The below-onset energy bound applies to the actual longitudinal
and temperature amplitudes constructed on the three-dimensional
periodic torus. At axes where the active sector vanishes both
amplitudes are identically zero. -/
theorem rayleigh_benard_spatial_active_torus_decay (step₁ step₂ Pr Ra : ℝ)
    (hs₁ : 0 < step₁) (hs₂ : 0 < step₂) (hPr : 0 < Pr)
    (hRa : Ra < 27 * Real.pi ^ 4 / 4) :
    ∃ γ : ℝ, γ > 0 ∧ ∃ c : ℝ, c > 0 ∧
      ∀ (a₀ θ₀ : SpatialLayer),
        (∀ j : Fin 3 → ℤ, (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 →
          mFourierBasis.repr a₀ j = 0 ∧ mFourierBasis.repr θ₀ j = 0) →
        ∃ (A T : (Fin 3 → ℤ) → ℝ → ℂ) (θ : ℝ≥0 → SpatialLayer),
          Continuous θ ∧ θ 0 = θ₀ ∧
          (∀ (t : ℝ≥0) (j : Fin 3 → ℤ), mFourierBasis.repr (θ t) j = T j t) ∧
          (∀ j, A j 0 = mFourierBasis.repr a₀ j ∧ T j 0 = mFourierBasis.repr θ₀ j) ∧
          (∀ j, (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 → ∀ t, A j t = 0 ∧ T j t = 0) ∧
          (∀ j, (j 0 ≠ 0 ∨ j 1 ≠ 0) → j 2 ≠ 0 → ∀ t,
            let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
            let k := Real.sqrt (x ^ 2 + y ^ 2)
            let q := k ^ 2 + z ^ 2
            let s := k / Real.sqrt q
            HasDerivAt (A j) (((-(Pr * q) : ℝ) : ℂ) * A j t +
              ((Pr * Ra * s : ℝ) : ℂ) * T j t) t ∧
            HasDerivAt (T j) ((s : ℂ) * A j t - (q : ℂ) * T j t) t) ∧
          (∀ (j : Fin 3 → ℤ) (t : ℝ), 0 ≤ t →
            ‖A j t‖ ^ 2 + γ * ‖T j t‖ ^ 2 ≤
              (‖mFourierBasis.repr a₀ j‖ ^ 2 + γ * ‖mFourierBasis.repr θ₀ j‖ ^ 2) *
                Real.exp (-c * t)) ∧
          ∀ t ≥ 0, Summable (fun j => ‖A j t‖ ^ 2 + γ * ‖T j t‖ ^ 2) ∧
            (∑' j, (‖A j t‖ ^ 2 + γ * ‖T j t‖ ^ 2)) ≤
              (‖a₀‖ ^ 2 + γ * ‖θ₀‖ ^ 2) * Real.exp (-c * t) := by
  sorry

end Coelestis.ContinuumMechanics
