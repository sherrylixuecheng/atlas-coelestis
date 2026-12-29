import CoelestisStatements.ContinuumMechanics.RayleighBenardProductTorus
import CoelestisStatements.ContinuumMechanics.RayleighBenardSolenoidalGeometry

/-!
# FL-20 · Three-dimensional nonzero-horizontal Fourier synthesis

Two horizontal periodic coordinates and the reflected vertical coordinate
form a product torus. The longitudinal velocity and temperature coefficients
evolve by the two-component Boussinesq equations, while the transverse
coefficients diffuse independently. The longitudinal and transverse
polarizations reconstruct the Cartesian velocity. The pressure is obtained
by a bounded Fourier multiplier. Horizontal-mean data have their separate
heat evolution.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal

namespace Coelestis.ContinuumMechanics

local notation "SpatialLayer" => Lp ℂ 2
  (Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ))))

/-- Physical wavenumbers obtained from the three unit-circle coordinates. -/
noncomputable def rayleighSpatialWavenumbers (step₁ step₂ : ℝ) (j : Fin 3 → ℤ) : ℝ × ℝ × ℝ :=
  (step₁ * (j 0 : ℝ), step₂ * (j 1 : ℝ), Real.pi * (j 2 : ℝ))

/-- The nonzero-horizontal Fourier dynamics on a three-dimensional product torus,
from arbitrary longitudinal, transverse and temperature data in their indicated
sectors. The coefficientwise Cartesian velocity is solenoidal. -/
theorem rayleigh_benard_spatial_torus_ivp (step₁ step₂ Pr Ra : ℝ)
    (hs₁ : 0 < step₁) (hs₂ : 0 < step₂) (hPr : 0 < Pr)
    (a₀ b₀ θ₀ : SpatialLayer)
    (hActive : ∀ j : Fin 3 → ℤ, (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 →
      mFourierBasis.repr a₀ j = 0 ∧ mFourierBasis.repr θ₀ j = 0)
    (hTransverse : ∀ j : Fin 3 → ℤ, j 0 = 0 → j 1 = 0 → mFourierBasis.repr b₀ j = 0) :
    ∃ (A T : (Fin 3 → ℤ) → ℝ → ℂ) (u v w θ p : ℝ≥0 → SpatialLayer),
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
      (∀ j t, 0 ≤ t →
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let q := x ^ 2 + y ^ 2 + z ^ 2
        ‖A j t‖ ^ 2 + ‖T j t‖ ^ 2 ≤
          (‖mFourierBasis.repr a₀ j‖ ^ 2 + ‖mFourierBasis.repr θ₀ j‖ ^ 2) *
            Real.exp ((|Pr * Ra + 1| - 2 * min Pr 1 * q) * t)) ∧
      Continuous u ∧ Continuous v ∧ Continuous w ∧ Continuous θ ∧ Continuous p ∧ θ 0 = θ₀ ∧
      ∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let q := x ^ 2 + y ^ 2 + z ^ 2
        let l := rayleighLongitudinalPolarization x y z
        let r := rayleighTransversePolarization x y
        let B := (Real.exp (-(Pr * q) * t) : ℂ) * mFourierBasis.repr b₀ j
        mFourierBasis.repr (u t) j = (l.1 : ℂ) * A j t + (r.1 : ℂ) * B ∧
        mFourierBasis.repr (v t) j = (l.2.1 : ℂ) * A j t + (r.2.1 : ℂ) * B ∧
        mFourierBasis.repr (w t) j = (l.2.2 : ℂ) * A j t ∧
        mFourierBasis.repr (θ t) j = T j t ∧
        mFourierBasis.repr (p t) j = (((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I) * T j t ∧
        (j 0 = 0 → j 1 = 0 → B = 0) ∧
        (x : ℂ) * mFourierBasis.repr (u t) j + (y : ℂ) * mFourierBasis.repr (v t) j +
          (z : ℂ) * mFourierBasis.repr (w t) j = 0 := by
  sorry

end Coelestis.ContinuumMechanics
