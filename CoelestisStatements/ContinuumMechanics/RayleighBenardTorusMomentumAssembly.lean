import CoelestisStatements.ContinuumMechanics.RayleighBenardProductTorus

/-!
# FL-20 · Planar product-torus momentum and pressure

The actual planar active-sector initial-value solution is reconstructed in
the Fourier representation of the linear Boussinesq equations. The
velocity coefficients are solenoidal. The pressure multiplier enforces the
horizontal and vertical momentum equations and the pressure Poisson equation
at each active Fourier index.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal

namespace Coelestis.ContinuumMechanics

local notation "FourierLayer" => Lp ℂ 2
  (Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle (T := (1 : ℝ))))

/-- The reconstructed planar Fourier coefficients satisfy both momentum equations,
the heat equation, and the pressure equation with physical horizontal and vertical
wavenumbers. This is the coefficientwise system on the active sector. -/
theorem rayleigh_benard_product_torus_momentum_mode (step Pr Ra : ℝ) (j : Fin 2 → ℤ)
    (hx : rayleighLayerHorizontal step j ≠ 0)
    (A B : ℝ → ℂ) (t : ℝ)
    (hA : let x := rayleighLayerHorizontal step j
      let z := rayleighLayerVertical j
      let q := x ^ 2 + z ^ 2
      let s := (rayleighLayerVelocity step j).2
      HasDerivAt A (((-(Pr * q) : ℝ) : ℂ) * A t + ((Pr * Ra * s : ℝ) : ℂ) * B t) t)
    (hB : let x := rayleighLayerHorizontal step j
      let z := rayleighLayerVertical j
      let q := x ^ 2 + z ^ 2
      let s := (rayleighLayerVelocity step j).2
      HasDerivAt B ((s : ℂ) * A t - (q : ℂ) * B t) t) :
    let x := rayleighLayerHorizontal step j
    let z := rayleighLayerVertical j
    let q := x ^ 2 + z ^ 2
    let u := fun s => ((rayleighLayerVelocity step j).1 : ℂ) * A s
    let w := fun s => ((rayleighLayerVelocity step j).2 : ℂ) * A s
    let p := rayleighLayerPressureMultiplier step Pr Ra j * B t
    HasDerivAt u (-(Complex.I * (x : ℂ)) * p - ((Pr * q : ℝ) : ℂ) * u t) t ∧
      HasDerivAt w (-(Complex.I * (z : ℂ)) * p - ((Pr * q : ℝ) : ℂ) * w t +
        ((Pr * Ra : ℝ) : ℂ) * B t) t ∧
      HasDerivAt B (w t - (q : ℂ) * B t) t ∧
      (-(q : ℂ)) * p = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * B t := by
  sorry

/-- The active planar torus data determine the evolved Fourier coefficients of
both velocities, the temperature and pressure, with the coefficientwise
momentum, heat and pressure equations. -/
theorem rayleigh_benard_product_torus_momentum_ivp (step Pr Ra : ℝ) (hStep : 0 < step)
    (hPr : 0 < Pr) (v₀ θ₀ : FourierLayer)
    (hSupport : ∀ j : Fin 2 → ℤ, j 0 = 0 ∨ j 1 = 0 →
      mFourierBasis.repr v₀ j = 0 ∧ mFourierBasis.repr θ₀ j = 0) :
    ∃ (u w θ p : ℝ≥0 → FourierLayer) (U W T P : (Fin 2 → ℤ) → ℝ → ℂ),
      Continuous u ∧ Continuous w ∧ Continuous θ ∧ Continuous p ∧ θ 0 = θ₀ ∧
      (∀ (t : ℝ≥0) (j : Fin 2 → ℤ),
        mFourierBasis.repr (u t) j = U j t ∧ mFourierBasis.repr (w t) j = W j t ∧
        mFourierBasis.repr (θ t) j = T j t ∧ mFourierBasis.repr (p t) j = P j t ∧
        (rayleighLayerHorizontal step j : ℂ) * U j t +
          (rayleighLayerVertical j : ℂ) * W j t = 0) ∧
      ∀ j : Fin 2 → ℤ, j 0 ≠ 0 → j 1 ≠ 0 → ∀ t,
        let x := rayleighLayerHorizontal step j
        let z := rayleighLayerVertical j
        let q := x ^ 2 + z ^ 2
        HasDerivAt (U j) (-(Complex.I * (x : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * U j t) t ∧
        HasDerivAt (W j) (-(Complex.I * (z : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * W j t +
          ((Pr * Ra : ℝ) : ℂ) * T j t) t ∧
        HasDerivAt (T j) (W j t - (q : ℂ) * T j t) t ∧
        (-(q : ℂ)) * P j t = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T j t := by
  sorry

end Coelestis.ContinuumMechanics
