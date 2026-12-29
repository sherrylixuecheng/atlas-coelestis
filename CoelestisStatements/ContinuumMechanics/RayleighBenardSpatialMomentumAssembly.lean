import CoelestisStatements.ContinuumMechanics.RayleighBenardThreeDimensionalTorus

/-!
# FL-20 · Three-dimensional periodic Cartesian momentum

The initial velocity is specified in Cartesian components on a layer with two
periodic horizontal coordinates and a reflected vertical coordinate. The
Fourier divergence constraint gives the active longitudinal amplitude and the
independent transverse amplitude. Their strongly continuous evolutions attain
the Cartesian initial fields and solve every nonzero-horizontal Fourier
momentum, heat and pressure equation, including the vertically constant
transverse modes. The horizontal mean has its separate shear and thermal
evolution.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus
open scoped NNReal lp

namespace Coelestis.ContinuumMechanics

local notation "SpatialLayer" => Lp ℂ 2
  (Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ))))

/-- Project physical velocity data in the nonzero-horizontal sector to
longitudinal and transverse amplitudes. The vertical-zero coefficient of
the vertical velocity vanishes in the odd plate sector. -/
theorem rayleigh_benard_spatial_initial_amplitudes (step₁ step₂ : ℝ)
    (hs₁ : 0 < step₁) (hs₂ : 0 < step₂) (u₀ v₀ w₀ : SpatialLayer)
    (hMean : ∀ j : Fin 3 → ℤ, j 0 = 0 → j 1 = 0 →
      mFourierBasis.repr u₀ j = 0 ∧ mFourierBasis.repr v₀ j = 0 ∧
      mFourierBasis.repr w₀ j = 0)
    (hOdd : ∀ j : Fin 3 → ℤ, j 2 = 0 → mFourierBasis.repr w₀ j = 0)
    (hDiv : ∀ j : Fin 3 → ℤ,
      let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
      (x : ℂ) * mFourierBasis.repr u₀ j + (y : ℂ) * mFourierBasis.repr v₀ j +
        (z : ℂ) * mFourierBasis.repr w₀ j = 0) :
    ∃ a₀ b₀ : SpatialLayer,
      (∀ j : Fin 3 → ℤ, (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 → mFourierBasis.repr a₀ j = 0) ∧
      (∀ j : Fin 3 → ℤ, j 0 = 0 → j 1 = 0 → mFourierBasis.repr b₀ j = 0) ∧
      ∀ j : Fin 3 → ℤ,
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let l := rayleighLongitudinalPolarization x y z
        let r := rayleighTransversePolarization x y
        mFourierBasis.repr u₀ j = (l.1 : ℂ) * mFourierBasis.repr a₀ j +
          (r.1 : ℂ) * mFourierBasis.repr b₀ j ∧
        mFourierBasis.repr v₀ j = (l.2.1 : ℂ) * mFourierBasis.repr a₀ j +
          (r.2.1 : ℂ) * mFourierBasis.repr b₀ j ∧
        mFourierBasis.repr w₀ j = (l.2.2 : ℂ) * mFourierBasis.repr a₀ j := by
  sorry

/-- Reconstruct all Cartesian momentum equations at a nonzero horizontal
frequency from the longitudinal, transverse and temperature mode equations. -/
theorem rayleigh_benard_spatial_momentum_mode (x y z Pr Ra : ℝ)
    (hξ : 0 < x ^ 2 + y ^ 2) (A B T : ℝ → ℂ) (t : ℝ)
    (hA : let k := Real.sqrt (x ^ 2 + y ^ 2)
      let q := k ^ 2 + z ^ 2
      let s := k / Real.sqrt q
      HasDerivAt A (((-(Pr * q) : ℝ) : ℂ) * A t + ((Pr * Ra * s : ℝ) : ℂ) * T t) t)
    (hB : HasDerivAt B (((-(Pr * (x ^ 2 + y ^ 2 + z ^ 2)) : ℝ) : ℂ) * B t) t)
    (hT : let k := Real.sqrt (x ^ 2 + y ^ 2)
      let q := k ^ 2 + z ^ 2
      let s := k / Real.sqrt q
      HasDerivAt T ((s : ℂ) * A t - (q : ℂ) * T t) t) :
    let q := x ^ 2 + y ^ 2 + z ^ 2
    let l := rayleighLongitudinalPolarization x y z
    let r := rayleighTransversePolarization x y
    let U := fun t => (l.1 : ℂ) * A t + (r.1 : ℂ) * B t
    let V := fun t => (l.2.1 : ℂ) * A t + (r.2.1 : ℂ) * B t
    let W := fun t => (l.2.2 : ℂ) * A t
    let P := (((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I) * T t
    HasDerivAt U (-(Complex.I * (x : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * U t) t ∧
    HasDerivAt V (-(Complex.I * (y : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * V t) t ∧
    HasDerivAt W (-(Complex.I * (z : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * W t +
      ((Pr * Ra : ℝ) : ℂ) * T t) t ∧
    HasDerivAt T (W t - (q : ℂ) * T t) t ∧
    (-(q : ℂ)) * P = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T t := by
  sorry

/-- The Cartesian momentum trajectory from nonzero-horizontal data remains
in that sector. It therefore has zero horizontal-mean pressure, velocity
and temperature throughout the evolution. -/
theorem rayleigh_benard_spatial_momentum_ivp_preserves_support (step₁ step₂ Pr Ra : ℝ)
    (hs₁ : 0 < step₁) (hs₂ : 0 < step₂) (hPr : 0 < Pr) (u₀ v₀ w₀ θ₀ : SpatialLayer)
    (hMean : ∀ j : Fin 3 → ℤ, j 0 = 0 → j 1 = 0 →
      mFourierBasis.repr u₀ j = 0 ∧ mFourierBasis.repr v₀ j = 0 ∧
      mFourierBasis.repr w₀ j = 0)
    (hOdd : ∀ j : Fin 3 → ℤ, j 2 = 0 → mFourierBasis.repr w₀ j = 0)
    (hThermal : ∀ j : Fin 3 → ℤ, (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 →
      mFourierBasis.repr θ₀ j = 0)
    (hDiv : ∀ j : Fin 3 → ℤ,
      let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
      (x : ℂ) * mFourierBasis.repr u₀ j + (y : ℂ) * mFourierBasis.repr v₀ j +
        (z : ℂ) * mFourierBasis.repr w₀ j = 0) :
    ∃ (u v w θ p : ℝ≥0 → SpatialLayer) (U V W T P : (Fin 3 → ℤ) → ℝ → ℂ),
      Continuous u ∧ Continuous v ∧ Continuous w ∧ Continuous θ ∧ Continuous p ∧
      u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀ ∧ θ 0 = θ₀ ∧
      (∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        mFourierBasis.repr (u t) j = U j t ∧ mFourierBasis.repr (v t) j = V j t ∧
        mFourierBasis.repr (w t) j = W j t ∧ mFourierBasis.repr (θ t) j = T j t ∧
        mFourierBasis.repr (p t) j = P j t ∧
        (x : ℂ) * U j t + (y : ℂ) * V j t + (z : ℂ) * W j t = 0) ∧
      (∀ j : Fin 3 → ℤ, j 0 = 0 → j 1 = 0 → ∀ t,
        U j t = 0 ∧ V j t = 0 ∧ W j t = 0 ∧ T j t = 0 ∧ P j t = 0) ∧
      ∀ j : Fin 3 → ℤ, (j 0 ≠ 0 ∨ j 1 ≠ 0) → ∀ t,
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let q := x ^ 2 + y ^ 2 + z ^ 2
        HasDerivAt (U j) (-(Complex.I * (x : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * U j t) t ∧
        HasDerivAt (V j) (-(Complex.I * (y : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * V j t) t ∧
        HasDerivAt (W j) (-(Complex.I * (z : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * W j t +
          ((Pr * Ra : ℝ) : ℂ) * T j t) t ∧
        HasDerivAt (T j) (W j t - (q : ℂ) * T j t) t ∧
        (-(q : ℂ)) * P j t = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T j t := by
  sorry

/-- The nonzero-horizontal three-dimensional periodic initial-value solution
attains its Cartesian velocity and temperature data in (L^2). The actual
Fourier coefficients solve all momentum and heat equations, including
the independent, vertically constant transverse modes. -/
theorem rayleigh_benard_spatial_momentum_ivp (step₁ step₂ Pr Ra : ℝ)
    (hs₁ : 0 < step₁) (hs₂ : 0 < step₂) (hPr : 0 < Pr) (u₀ v₀ w₀ θ₀ : SpatialLayer)
    (hMean : ∀ j : Fin 3 → ℤ, j 0 = 0 → j 1 = 0 →
      mFourierBasis.repr u₀ j = 0 ∧ mFourierBasis.repr v₀ j = 0 ∧
      mFourierBasis.repr w₀ j = 0)
    (hOdd : ∀ j : Fin 3 → ℤ, j 2 = 0 → mFourierBasis.repr w₀ j = 0)
    (hThermal : ∀ j : Fin 3 → ℤ, (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 →
      mFourierBasis.repr θ₀ j = 0)
    (hDiv : ∀ j : Fin 3 → ℤ,
      let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
      (x : ℂ) * mFourierBasis.repr u₀ j + (y : ℂ) * mFourierBasis.repr v₀ j +
        (z : ℂ) * mFourierBasis.repr w₀ j = 0) :
    ∃ (u v w θ p : ℝ≥0 → SpatialLayer) (U V W T P : (Fin 3 → ℤ) → ℝ → ℂ),
      Continuous u ∧ Continuous v ∧ Continuous w ∧ Continuous θ ∧ Continuous p ∧
      u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀ ∧ θ 0 = θ₀ ∧
      (∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        mFourierBasis.repr (u t) j = U j t ∧ mFourierBasis.repr (v t) j = V j t ∧
        mFourierBasis.repr (w t) j = W j t ∧ mFourierBasis.repr (θ t) j = T j t ∧
        mFourierBasis.repr (p t) j = P j t ∧
        (x : ℂ) * U j t + (y : ℂ) * V j t + (z : ℂ) * W j t = 0) ∧
      ∀ j : Fin 3 → ℤ, (j 0 ≠ 0 ∨ j 1 ≠ 0) → ∀ t,
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let q := x ^ 2 + y ^ 2 + z ^ 2
        HasDerivAt (U j) (-(Complex.I * (x : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * U j t) t ∧
        HasDerivAt (V j) (-(Complex.I * (y : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * V j t) t ∧
        HasDerivAt (W j) (-(Complex.I * (z : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * W j t +
          ((Pr * Ra : ℝ) : ℂ) * T j t) t ∧
        HasDerivAt (T j) (W j t - (q : ℂ) * T j t) t ∧
        (-(q : ℂ)) * P j t = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T j t := by
  sorry

end Coelestis.ContinuumMechanics
