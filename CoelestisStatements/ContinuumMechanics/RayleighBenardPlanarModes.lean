import CoelestisStatements.ContinuumMechanics.RayleighBenardInitialValue

/-!
# FL-20 · Plane-mode velocity and pressure reconstruction

For one horizontal wavenumber (k>0) and one vertical sine mode (n>0)
in a unit-height layer, arbitrary initial vertical-velocity and temperature
amplitudes generate a divergence-free time-dependent solution of the full
two-component linear Boussinesq equations. The horizontal velocity uses the
cosine vertical mode, and the pressure comes from the buoyancy contribution
to the pressure Poisson equation. The free-slip and fixed-temperature traces
follow from the sine factors at both plates.
-/

set_option autoImplicit false

open scoped NNReal

namespace Coelestis.ContinuumMechanics

/-- The planar Laplacian with horizontal coordinate `x` and vertical coordinate `z`. -/
noncomputable def rayleighPlanarLaplacian (f : ℝ → ℝ → ℝ) (x z : ℝ) : ℝ :=
  deriv (fun y => deriv (fun s => f s z) y) x +
    deriv (fun y => deriv (f x) y) z

/-- The time-dependent planar sine mode realizes its prescribed initial amplitudes,
solves the linear momentum, heat and incompressibility equations pointwise, and
satisfies the free isothermal plate conditions. -/
theorem rayleigh_benard_planar_mode_ivp (k Pr Ra W₀ T₀ : ℝ) (hk : 0 < k) (n : ℕ)
    (hn : 0 < n) :
    let a := (n : ℝ) * Real.pi
    let q := k ^ 2 + a ^ 2
    ∃ (W T : ℝ → ℝ), W 0 = W₀ ∧ T 0 = T₀ ∧
      let u := fun (t x z : ℝ) => -(a / k) * W t * Real.sin (k * x) * Real.cos (a * z)
      let w := fun (t x z : ℝ) => W t * Real.cos (k * x) * Real.sin (a * z)
      let θ := fun (t x z : ℝ) => T t * Real.cos (k * x) * Real.sin (a * z)
      let p := fun (t x z : ℝ) => -(a * Pr * Ra / q) * T t * Real.cos (k * x) * Real.cos (a * z)
      (∀ t x z,
        deriv (fun y => u t y z) x + deriv (w t x) z = 0 ∧
        deriv (fun s => u s x z) t =
          -deriv (fun y => p t y z) x + Pr * rayleighPlanarLaplacian (u t) x z ∧
        deriv (fun s => w s x z) t =
          -deriv (p t x) z + Pr * rayleighPlanarLaplacian (w t) x z + Pr * Ra * θ t x z ∧
        deriv (fun s => θ s x z) t = rayleighPlanarLaplacian (θ t) x z + w t x z) ∧
      ∀ t x, w t x 0 = 0 ∧ w t x 1 = 0 ∧ θ t x 0 = 0 ∧ θ t x 1 = 0 ∧
        deriv (u t x) 0 = 0 ∧ deriv (u t x) 1 = 0 := by
  sorry

/-- The physical kinetic weight of a nonzero horizontal Fourier mode accounts for the
longitudinal velocity determined by incompressibility. Its energy estimate is uniform in
the horizontal and vertical frequencies except for the explicit dissipative eigenvalue. -/
theorem rayleigh_benard_kinetic_mode_bound (k Pr Ra : ℝ) (hk : 0 < k)
    (n : ℕ) (W T : ℝ → ℝ) (hW : Continuous W) (hT : Continuous T)
    (hODE : ∀ t > 0,
      let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
      HasDerivAt W (-(Pr * q) * W t + (Pr * Ra * k ^ 2 / q) * T t) t ∧
      HasDerivAt T (W t - q * T t) t) :
    let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
    let mass := q / k ^ 2
    ∀ t ≥ 0, mass * W t ^ 2 + T t ^ 2 ≤
      (mass * W 0 ^ 2 + T 0 ^ 2) * Real.exp ((|Pr * Ra + 1| - 2 * min Pr 1 * q) * t) := by
  sorry

/-- The zero-horizontal thermal sector has a classical positive-time temperature and
hydrostatic pressure for every square-integrable temperature profile. Its real
interval (L²) trajectory attains the supplied initial data. -/
theorem rayleigh_benard_horizontal_mean_thermal_ivp (Pr Ra : ℝ) (θ₀ : ℝ → ℝ)
    (hInit : MeasureTheory.MemLp θ₀ 2
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    ∃ (θ p : ℝ → ℝ → ℝ) (U : ℝ≥0 → MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))),
      ContinuousOn (fun y : ℝ × ℝ => θ y.1 y.2) {y | 0 < y.1} ∧
      (∀ t > 0, ∀ z, DifferentiableAt ℝ (θ t) z ∧
        DifferentiableAt ℝ (deriv (θ t)) z ∧ DifferentiableAt ℝ (fun s => θ s z) t ∧
        HasDerivAt (p t) (Pr * Ra * θ t z) z) ∧
      (∀ t > 0, ∀ z, deriv (fun s => θ s z) t = deriv (deriv (θ t)) z) ∧
      (∀ t > 0, θ t 0 = 0 ∧ θ t 1 = 0) ∧
      Continuous U ∧
      (∀ t : ℝ≥0, 0 < (t : ℝ) →
        Filter.EventuallyEq (MeasureTheory.ae
          (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) (U t) (θ t)) ∧
      U 0 = hInit.toLp θ₀ := by
  sorry

end Coelestis.ContinuumMechanics
