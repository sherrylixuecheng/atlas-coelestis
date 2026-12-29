import CoelestisStatements.ContinuumMechanics.RayleighBenardPlanarModes
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# FL-20 · Product-torus synthesis of the active solenoidal sector

The horizontal and doubled vertical coordinates of a planar periodic layer are
represented by a product of two unit circles. The active Boussinesq sector has
nonzero horizontal and vertical Fourier indices. From square-integrable
kinetic-normalized velocity and temperature data in this sector, the product
Fourier basis reconstructs actual strongly continuous velocity and temperature
fields. Incompressibility holds in the Fourier coefficients of the reconstructed
velocity. The normalized coefficient uses the full kinetic weight of the two
velocity components.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal

namespace Coelestis.ContinuumMechanics

local notation "FourierLayer" => Lp ℂ 2
  (Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle (T := (1 : ℝ))))

/-- Physical horizontal wavenumber on a normalized product torus. -/
def rayleighLayerHorizontal (step : ℝ) (j : Fin 2 → ℤ) : ℝ := step * (j 0 : ℝ)

/-- Physical vertical wavenumber on the reflected unit layer. -/
noncomputable def rayleighLayerVertical (j : Fin 2 → ℤ) : ℝ := Real.pi * (j 1 : ℝ)

/-- The kinetic-normalization multipliers for horizontal and vertical velocity. -/
noncomputable def rayleighLayerVelocity (step : ℝ) (j : Fin 2 → ℤ) : ℝ × ℝ :=
  let x := rayleighLayerHorizontal step j
  let z := rayleighLayerVertical j
  let d := Real.sqrt (x ^ 2 + z ^ 2)
  (-(z * (x / |x|)) / d, |x| / d)

/-- Reconstruct the solenoidal planar velocity and temperature on the product torus.
The input `v₀` is the normalized longitudinal amplitude and `θ₀` is temperature.
Vanishing coefficients on the excluded axes express membership in the active sector. -/
theorem rayleigh_benard_product_torus_active_ivp (step Pr Ra : ℝ) (hStep : 0 < step)
    (hPr : 0 < Pr) (v₀ θ₀ : FourierLayer)
    (hSupport : ∀ j : Fin 2 → ℤ, j 0 = 0 ∨ j 1 = 0 →
      mFourierBasis.repr v₀ j = 0 ∧ mFourierBasis.repr θ₀ j = 0) :
    ∃ (A B : (Fin 2 → ℤ) → ℝ → ℂ) (u w θ : ℝ≥0 → FourierLayer),
      (∀ j, A j 0 = mFourierBasis.repr v₀ j ∧ B j 0 = mFourierBasis.repr θ₀ j) ∧
      (∀ j, j 0 ≠ 0 → j 1 ≠ 0 → ∀ t,
        let x := rayleighLayerHorizontal step j
        let z := rayleighLayerVertical j
        let q := x ^ 2 + z ^ 2
        let s := (rayleighLayerVelocity step j).2
        HasDerivAt (A j) (((-(Pr * q) : ℝ) : ℂ) * A j t +
          (((Pr * Ra * s : ℝ) : ℂ) * B j t)) t ∧
        HasDerivAt (B j) ((s : ℂ) * A j t - (q : ℂ) * B j t) t) ∧
      (∀ j t, 0 ≤ t →
        let x := rayleighLayerHorizontal step j
        let z := rayleighLayerVertical j
        let q := x ^ 2 + z ^ 2
        ‖A j t‖ ^ 2 + ‖B j t‖ ^ 2 ≤
          (‖mFourierBasis.repr v₀ j‖ ^ 2 + ‖mFourierBasis.repr θ₀ j‖ ^ 2) *
            Real.exp ((|Pr * Ra + 1| - 2 * min Pr 1 * q) * t)) ∧
      Continuous u ∧ Continuous w ∧ Continuous θ ∧ θ 0 = θ₀ ∧
      ∀ (t : ℝ≥0) (j : Fin 2 → ℤ),
        mFourierBasis.repr (u t) j = ((rayleighLayerVelocity step j).1 : ℂ) * A j t ∧
        mFourierBasis.repr (w t) j = ((rayleighLayerVelocity step j).2 : ℂ) * A j t ∧
        mFourierBasis.repr (θ t) j = B j t ∧
        (rayleighLayerHorizontal step j : ℂ) * mFourierBasis.repr (u t) j +
          (rayleighLayerVertical j : ℂ) * mFourierBasis.repr (w t) j = 0 := by
  sorry

/-- The pressure multiplier obtained by solving the Poisson equation in the gauge with
zero pressure at frequency zero. -/
noncomputable def rayleighLayerPressureMultiplier (step Pr Ra : ℝ) (j : Fin 2 → ℤ) : ℂ :=
  let x := rayleighLayerHorizontal step j
  let z := rayleighLayerVertical j
  ((-(Pr * Ra * z / (x ^ 2 + z ^ 2)) : ℝ) : ℂ) * Complex.I

/-- Every continuous product-torus temperature trajectory has a continuous pressure
trajectory whose Fourier coefficients solve the pressure Poisson equation. -/
theorem rayleigh_benard_product_torus_pressure (step Pr Ra : ℝ)
    (θ : ℝ≥0 → FourierLayer) (hθ : Continuous θ) :
    ∃ p : ℝ≥0 → FourierLayer, Continuous p ∧
      ∀ (t : ℝ≥0) (j : Fin 2 → ℤ),
        mFourierBasis.repr (p t) j =
          rayleighLayerPressureMultiplier step Pr Ra j * mFourierBasis.repr (θ t) j := by
  sorry

end Coelestis.ContinuumMechanics
