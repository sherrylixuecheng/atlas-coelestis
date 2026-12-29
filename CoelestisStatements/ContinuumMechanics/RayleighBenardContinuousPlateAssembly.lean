import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousMomentumAssembly

/-!
# FL-20 · Cartesian fields in the continuous horizontal layer

The normalized positive vertical modes give two horizontal cosine
velocities, a vertical sine velocity, a sine temperature, and a cosine
pressure. The horizontal polarizations and pressure are bounded Fourier
multipliers and preserve strong L² time continuity.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory AddCircle
open scoped BigOperators ENNReal Matrix NNReal lp

namespace Coelestis.ContinuumMechanics

/-- Cartesian coefficients in the normalized positive sine/cosine convention.
The two horizontal velocities and pressure use cosines; vertical velocity
and temperature use sines. Horizontal Fourier derivatives use `2πη`. -/
noncomputable def rayleighContinuousPlateSymbols (Pr Ra : ℝ)
    (q : RayleighContinuousFrequency) : Fin 5 → Fin 3 → ℂ :=
  let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • q.1
  let z := ((q.2 : ℝ) + 1) * Real.pi
  let l := rayleighLongitudinalPolarization (ξ 0) (ξ 1) z
  let r := rayleighTransversePolarization (ξ 0) (ξ 1)
  let a := rayleighContinuousA (ξ, q.2)
  ![![-Complex.I * l.1, 0, Complex.I * r.1],
    ![-Complex.I * l.2.1, 0, Complex.I * r.2.1],
    ![l.2.2, 0, 0],
    ![0, 1, 0],
    ![0, -(Pr * Ra * z / a : ℝ), 0]]

/-- The bounded Cartesian polarization and pressure multipliers give
strongly continuous physical-horizontal trajectories in the five positive
vertical Cartesian coefficient spaces. -/
theorem rayleigh_continuous_positive_plate_reconstruction (Pr Ra : ℝ)
    (u : ℝ≥0 → Fin 3 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2)
    (hu : Continuous u) :
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    ∃ v : ℝ≥0 → Fin 5 → H, Continuous v ∧ ∀ t : ℝ≥0,
      ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency), ∀ (n : ℕ) (i : Fin 5),
        Fourier (v t i) ξ n = ∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra (ξ, n) i j *
          Fourier (u t j) ξ n := by
  sorry

/-- The two positive-mode velocity polarizations span the compatible
Cartesian velocity coefficients. The sine/cosine divergence constraint is
`i x U + i y V + z W = 0`. -/
theorem rayleigh_continuous_plate_polarization_inverse (x y z : ℝ)
    (hξ : 0 < x ^ 2 + y ^ 2) (U V W : ℂ)
    (hDiv : Complex.I * (x : ℂ) * U + Complex.I * (y : ℂ) * V + (z : ℂ) * W = 0) :
    let l := rayleighLongitudinalPolarization x y z
    let r := rayleighTransversePolarization x y
    let A := (l.1 : ℂ) * (Complex.I * U) + (l.2.1 : ℂ) * (Complex.I * V) + (l.2.2 : ℂ) * W
    let B := -Complex.I * ((r.1 : ℂ) * U + (r.2.1 : ℂ) * V)
    U = (-Complex.I * l.1) * A + (Complex.I * r.1) * B ∧
    V = (-Complex.I * l.2.1) * A + (Complex.I * r.2.1) * B ∧
    W = (l.2.2 : ℂ) * A := by
  sorry

set_option maxHeartbeats 1300000 in
/-- Every compatible positive-vertical Cartesian datum is attained at time
zero by the reconstructed coefficient trajectory. Compatibility is the
Fourier divergence constraint for horizontal cosine and vertical sine data. -/
theorem rayleigh_continuous_positive_cartesian_initial_value (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (w₀ : Fin 4 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2)
    (hDiv : let F := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
      ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), ∀ n : ℕ,
        let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
        let z := ((n : ℝ) + 1) * Real.pi
        Complex.I * (ξ 0 : ℂ) * F (w₀ 0) η n + Complex.I * (ξ 1 : ℂ) * F (w₀ 1) η n +
          (z : ℂ) * F (w₀ 2) η n = 0) :
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    ∃ (u₀ : Fin 3 → H) (w : ℝ≥0 → Fin 5 → H), Continuous w ∧
      (∀ i : Fin 4, w 0 i.castSucc = w₀ i) ∧ ∀ t : ℝ≥0,
        ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), ∀ (n : ℕ) (i : Fin 5),
          Fourier (w t i) η n = ∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra (η, n) i j *
            rayleighPositiveUnpack
              (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • η, n)
                (rayleighPositivePack (fun k => Fourier (u₀ k) η n))) j := by
  sorry

end Coelestis.ContinuumMechanics
