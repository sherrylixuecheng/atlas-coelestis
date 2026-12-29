import CoelestisStatements.ContinuumMechanics.RayleighBenardSpatialMomentumAssembly


/-!
# FL-20 · Complete periodic Cartesian Fourier evolution

The Fourier decomposition separates the horizontal mean from the active
and transverse sectors. All sectors admit strongly continuous velocity,
temperature and pressure fields on the reflected layer. The actual
Cartesian Fourier modes attain the initial data and solve momentum, heat
and pressure at every index. The pressure gradient is fixed by Poisson,
which reduces uniqueness of velocity and temperature to a bounded
linear ODE at each frequency and injectivity of the Hilbert basis.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal lp

namespace Coelestis.ContinuumMechanics

local notation "SpatialLayer" => Lp ℂ 2
  (Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ))))

/-- Orthogonal restriction of a Fourier field to horizontal-mean and
nonzero-horizontal frequencies, recovering the original field by addition. -/
theorem rayleigh_benard_spatial_horizontal_split (f : SpatialLayer) :
    ∃ fActive fMean : SpatialLayer, fActive + fMean = f ∧
      ∀ j : Fin 3 → ℤ,
        (j 0 = 0 ∧ j 1 = 0 → mFourierBasis.repr fActive j = 0 ∧
          mFourierBasis.repr fMean j = mFourierBasis.repr f j) ∧
        (j 0 ≠ 0 ∨ j 1 ≠ 0 → mFourierBasis.repr fActive j = mFourierBasis.repr f j ∧
          mFourierBasis.repr fMean j = 0) := by
  sorry

/-- A scalar angular-frequency heat multiplier acts strongly continuously
on the full doubled product torus and recovers its initial field. Restricting
the datum to horizontal-mean modes yields the corresponding mean shear or
thermal solution, while preserving each coefficient that vanishes. -/
theorem rayleigh_benard_spatial_scalar_heat (step₁ step₂ D : ℝ) (hD : 0 ≤ D)
    (f : SpatialLayer) :
    ∃ F : ℝ≥0 → SpatialLayer, Continuous F ∧ F 0 = f ∧
      ∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let q := x ^ 2 + y ^ 2 + z ^ 2
        mFourierBasis.repr (F t) j =
          (Real.exp (-(D * q) * t) : ℂ) * mFourierBasis.repr f j := by
  sorry

/-- Mean-horizontal modes on the reflected torus give two independent
Neumann shear evolutions and the Dirichlet thermal evolution. The horizontal
mean vertical velocity is zero and pressure balances vertical buoyancy. -/
theorem rayleigh_benard_spatial_mean_modes (z Pr Ra : ℝ)
    (U₀ V₀ T₀ : ℂ) (hThermal : z = 0 → T₀ = 0) (t : ℝ) :
    let q := z ^ 2
    let U := fun s : ℝ => (Real.exp (-(Pr * q) * s) : ℂ) * U₀
    let V := fun s : ℝ => (Real.exp (-(Pr * q) * s) : ℂ) * V₀
    let T := fun s : ℝ => (Real.exp (-q * s) : ℂ) * T₀
    let P := (((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I) * T t
    HasDerivAt U (-((Pr * q : ℝ) : ℂ) * U t) t ∧
    HasDerivAt V (-((Pr * q : ℝ) : ℂ) * V t) t ∧
    HasDerivAt T (-(q : ℂ) * T t) t ∧
    -(Complex.I * (z : ℂ)) * P + ((Pr * Ra : ℝ) : ℂ) * T t = 0 ∧
    -(q : ℂ) * P = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T t := by
  sorry

/-- The three-dimensional horizontal-mean sector on the same reflected
torus accepts arbitrary mean tangential velocities and temperature with the
plate-compatible zero vertical temperature coefficient. Its pressure is the
periodic hydrostatic pressure in the fixed zero-mean gauge. -/
theorem rayleigh_benard_spatial_horizontal_mean_torus_ivp (step₁ step₂ Pr Ra : ℝ)
    (hPr : 0 < Pr) (u₀ v₀ θ₀ : SpatialLayer)
    (hSupport : ∀ j : Fin 3 → ℤ, (j 0 ≠ 0 ∨ j 1 ≠ 0) →
      mFourierBasis.repr u₀ j = 0 ∧ mFourierBasis.repr v₀ j = 0 ∧
      mFourierBasis.repr θ₀ j = 0)
    (hThermal : ∀ j : Fin 3 → ℤ, j 2 = 0 → mFourierBasis.repr θ₀ j = 0) :
    ∃ (u v θ p : ℝ≥0 → SpatialLayer) (U V T P : (Fin 3 → ℤ) → ℝ → ℂ),
      Continuous u ∧ Continuous v ∧ Continuous θ ∧ Continuous p ∧
      u 0 = u₀ ∧ v 0 = v₀ ∧ θ 0 = θ₀ ∧
      (∀ (t : ℝ≥0) (j : Fin 3 → ℤ), mFourierBasis.repr (u t) j = U j t ∧
        mFourierBasis.repr (v t) j = V j t ∧ mFourierBasis.repr (θ t) j = T j t ∧
        mFourierBasis.repr (p t) j = P j t) ∧
      (∀ j : Fin 3 → ℤ, (j 0 ≠ 0 ∨ j 1 ≠ 0) → ∀ t,
        U j t = 0 ∧ V j t = 0 ∧ T j t = 0 ∧ P j t = 0) ∧
      ∀ j : Fin 3 → ℤ, j 0 = 0 → j 1 = 0 → ∀ t,
        let z := Real.pi * (j 2 : ℝ)
        let q := z ^ 2
        HasDerivAt (U j) (-((Pr * q : ℝ) : ℂ) * U j t) t ∧
        HasDerivAt (V j) (-((Pr * q : ℝ) : ℂ) * V j t) t ∧
        HasDerivAt (T j) (-(q : ℂ) * T j t) t ∧
        -(Complex.I * (z : ℂ)) * P j t + ((Pr * Ra : ℝ) : ℂ) * T j t = 0 ∧
        -(q : ℂ) * P j t = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T j t := by
  sorry

/-- The momentum and thermal equations determine the four Cartesian
coefficients uniquely when pressure is in the fixed Fourier gauge. -/
theorem rayleigh_benard_spatial_momentum_unique_mode (x y z Pr Ra : ℝ)
    (U V W T U' V' W' T' : ℝ → ℂ)
    (hInit : U 0 = U' 0 ∧ V 0 = V' 0 ∧ W 0 = W' 0 ∧ T 0 = T' 0)
    (hE : ∀ t, let q := x ^ 2 + y ^ 2 + z ^ 2
      let P := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * T t
      HasDerivAt U (-(Complex.I * (x : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * U t) t ∧
      HasDerivAt V (-(Complex.I * (y : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * V t) t ∧
      HasDerivAt W (-(Complex.I * (z : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * W t +
        ((Pr * Ra : ℝ) : ℂ) * T t) t ∧
      HasDerivAt T (W t - (q : ℂ) * T t) t)
    (hE' : ∀ t, let q := x ^ 2 + y ^ 2 + z ^ 2
      let P := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * T' t
      HasDerivAt U' (-(Complex.I * (x : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * U' t) t ∧
      HasDerivAt V' (-(Complex.I * (y : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * V' t) t ∧
      HasDerivAt W' (-(Complex.I * (z : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * W' t +
        ((Pr * Ra : ℝ) : ℂ) * T' t) t ∧
      HasDerivAt T' (W' t - (q : ℂ) * T' t) t) :
    U = U' ∧ V = V' ∧ W = W' ∧ T = T' := by
  sorry

/-- Pressure Poisson determines the pressure gradient at every Fourier
frequency. The constant pressure coefficient has zero gradient, so the
zero-mean Fourier gauge gives the same state evolution. -/
theorem rayleigh_benard_spatial_pressure_gradient (x y z Pr Ra : ℝ) (T P : ℂ)
    (h : (-((x ^ 2 + y ^ 2 + z ^ 2 : ℝ) : ℂ)) * P = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T) :
    let q := x ^ 2 + y ^ 2 + z ^ 2
    let Q := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * T
    (x : ℂ) * P = (x : ℂ) * Q ∧
    (y : ℂ) * P = (y : ℂ) * Q ∧
    (z : ℂ) * P = (z : ℂ) * Q := by
  sorry

/-- The Cartesian Fourier formulation of the linear Boussinesq equations,
with signed vertical wavenumber on the reflected periodic layer. -/
def RayleighSpatialCartesianModes (step₁ step₂ Pr Ra : ℝ)
    (U V W T P : (Fin 3 → ℤ) → ℝ → ℂ) : Prop :=
  ∀ j : Fin 3 → ℤ, ∀ t,
    let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
    let q := x ^ 2 + y ^ 2 + z ^ 2
    HasDerivAt (U j) (-(Complex.I * (x : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * U j t) t ∧
    HasDerivAt (V j) (-(Complex.I * (y : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * V j t) t ∧
    HasDerivAt (W j) (-(Complex.I * (z : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * W j t +
      ((Pr * Ra : ℝ) : ℂ) * T j t) t ∧
    HasDerivAt (T j) (W j t - (q : ℂ) * T j t) t ∧
    (-(q : ℂ)) * P j t = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T j t

/-- Velocity and temperature coefficients are unique in the full
Cartesian Fourier evolution class. The pressure gauge does not enter
the four-component initial-value system. -/
theorem rayleigh_benard_spatial_cartesian_modes_unique (step₁ step₂ Pr Ra : ℝ)
    (U V W T P U' V' W' T' P' : (Fin 3 → ℤ) → ℝ → ℂ)
    (hInit : ∀ j, U j 0 = U' j 0 ∧ V j 0 = V' j 0 ∧ W j 0 = W' j 0 ∧ T j 0 = T' j 0)
    (h : RayleighSpatialCartesianModes step₁ step₂ Pr Ra U V W T P)
    (h' : RayleighSpatialCartesianModes step₁ step₂ Pr Ra U' V' W' T' P') :
    ∀ j, U j = U' j ∧ V j = V' j ∧ W j = W' j ∧ T j = T' j := by
  sorry

/-- If two strong L² fields have Cartesian Fourier trajectories with the
same initial velocity and temperature, their velocity and temperature
fields agree. -/
theorem rayleigh_benard_spatial_cartesian_fields_unique (step₁ step₂ Pr Ra : ℝ)
    (u v w θ u' v' w' θ' : ℝ≥0 → SpatialLayer)
    (U V W T P U' V' W' T' P' : (Fin 3 → ℤ) → ℝ → ℂ)
    (hInit : u 0 = u' 0 ∧ v 0 = v' 0 ∧ w 0 = w' 0 ∧ θ 0 = θ' 0)
    (hRepr : ∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
      mFourierBasis.repr (u t) j = U j t ∧ mFourierBasis.repr (v t) j = V j t ∧
      mFourierBasis.repr (w t) j = W j t ∧ mFourierBasis.repr (θ t) j = T j t)
    (hRepr' : ∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
      mFourierBasis.repr (u' t) j = U' j t ∧ mFourierBasis.repr (v' t) j = V' j t ∧
      mFourierBasis.repr (w' t) j = W' j t ∧ mFourierBasis.repr (θ' t) j = T' j t)
    (h : RayleighSpatialCartesianModes step₁ step₂ Pr Ra U V W T P)
    (h' : RayleighSpatialCartesianModes step₁ step₂ Pr Ra U' V' W' T' P') :
    u = u' ∧ v = v' ∧ w = w' ∧ θ = θ' := by
  sorry

/-- The complete three-dimensional Fourier initial-value solution on the
reflected periodic layer, combining horizontal-mean shear and temperature
with the nonzero-horizontal Cartesian solution. The hypotheses express
initial solenoidality and the vanishing vertical-zero coefficients of the
odd physical variables. -/
theorem rayleigh_benard_spatial_periodic_fourier_ivp (step₁ step₂ Pr Ra : ℝ)
    (hs₁ : 0 < step₁) (hs₂ : 0 < step₂) (hPr : 0 < Pr) (u₀ v₀ w₀ θ₀ : SpatialLayer)
    (hOdd : ∀ j : Fin 3 → ℤ, j 2 = 0 →
      mFourierBasis.repr w₀ j = 0 ∧ mFourierBasis.repr θ₀ j = 0)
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
      RayleighSpatialCartesianModes step₁ step₂ Pr Ra U V W T P := by
  sorry

/-- A continuous solution on nonnegative times is determined by a bounded
linear generator and its initial datum. The ODE is required only at strictly
positive time. Its right derivative at zero follows from continuity. -/
theorem rayleigh_linear_positive_time_unique {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] E) (f g : ℝ → E)
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf' : ∀ t > 0, HasDerivAt f (L (f t)) t)
    (hg' : ∀ t > 0, HasDerivAt g (L (g t)) t)
    (h₀ : f 0 = g 0) :
    Set.EqOn f g (Set.Ici 0) := by
  sorry


/-- At one Cartesian frequency, continuity and the pressure-eliminated
equations at positive times determine velocity and temperature. -/
theorem rayleigh_benard_spatial_momentum_unique_positive_time (x y z Pr Ra : ℝ)
    (U V W T U' V' W' T' : ℝ → ℂ)
    (hInit : U 0 = U' 0 ∧ V 0 = V' 0 ∧ W 0 = W' 0 ∧ T 0 = T' 0)
    (hCont : ContinuousOn U (Set.Ici 0) ∧ ContinuousOn V (Set.Ici 0) ∧
      ContinuousOn W (Set.Ici 0) ∧ ContinuousOn T (Set.Ici 0))
    (hCont' : ContinuousOn U' (Set.Ici 0) ∧ ContinuousOn V' (Set.Ici 0) ∧
      ContinuousOn W' (Set.Ici 0) ∧ ContinuousOn T' (Set.Ici 0))
    (hE : ∀ t > 0, let q := x ^ 2 + y ^ 2 + z ^ 2
      let P := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * T t
      HasDerivAt U (-(Complex.I * (x : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * U t) t ∧
      HasDerivAt V (-(Complex.I * (y : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * V t) t ∧
      HasDerivAt W (-(Complex.I * (z : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * W t +
        ((Pr * Ra : ℝ) : ℂ) * T t) t ∧
      HasDerivAt T (W t - (q : ℂ) * T t) t)
    (hE' : ∀ t > 0, let q := x ^ 2 + y ^ 2 + z ^ 2
      let P := ((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I * T' t
      HasDerivAt U' (-(Complex.I * (x : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * U' t) t ∧
      HasDerivAt V' (-(Complex.I * (y : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * V' t) t ∧
      HasDerivAt W' (-(Complex.I * (z : ℂ)) * P - ((Pr * q : ℝ) : ℂ) * W' t +
        ((Pr * Ra : ℝ) : ℂ) * T' t) t ∧
      HasDerivAt T' (W' t - (q : ℂ) * T' t) t) :
    Set.EqOn U U' (Set.Ici 0) ∧ Set.EqOn V V' (Set.Ici 0) ∧
      Set.EqOn W W' (Set.Ici 0) ∧ Set.EqOn T T' (Set.Ici 0) := by
  sorry


/-- The Cartesian Fourier equations imposed at strictly positive times. -/
def RayleighSpatialCartesianModesAfterZero (step₁ step₂ Pr Ra : ℝ)
    (U V W T P : (Fin 3 → ℤ) → ℝ → ℂ) : Prop :=
  ∀ j : Fin 3 → ℤ, ∀ t > 0,
    let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
    let q := x ^ 2 + y ^ 2 + z ^ 2
    HasDerivAt (U j) (-(Complex.I * (x : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * U j t) t ∧
    HasDerivAt (V j) (-(Complex.I * (y : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * V j t) t ∧
    HasDerivAt (W j) (-(Complex.I * (z : ℂ)) * P j t - ((Pr * q : ℝ) : ℂ) * W j t +
      ((Pr * Ra : ℝ) : ℂ) * T j t) t ∧
    HasDerivAt (T j) (W j t - (q : ℂ) * T j t) t ∧
    (-(q : ℂ)) * P j t = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T j t

set_option maxHeartbeats 1000000 in

/-- The Cartesian modes are unique on nonnegative time under the
positive-time equations and continuity at the initial date. -/
theorem rayleigh_benard_spatial_cartesian_modes_unique_after_zero (step₁ step₂ Pr Ra : ℝ)
    (U V W T P U' V' W' T' P' : (Fin 3 → ℤ) → ℝ → ℂ)
    (hInit : ∀ j, U j 0 = U' j 0 ∧ V j 0 = V' j 0 ∧ W j 0 = W' j 0 ∧ T j 0 = T' j 0)
    (hCont : ∀ j, ContinuousOn (U j) (Set.Ici 0) ∧ ContinuousOn (V j) (Set.Ici 0) ∧
      ContinuousOn (W j) (Set.Ici 0) ∧ ContinuousOn (T j) (Set.Ici 0))
    (hCont' : ∀ j, ContinuousOn (U' j) (Set.Ici 0) ∧ ContinuousOn (V' j) (Set.Ici 0) ∧
      ContinuousOn (W' j) (Set.Ici 0) ∧ ContinuousOn (T' j) (Set.Ici 0))
    (h : RayleighSpatialCartesianModesAfterZero step₁ step₂ Pr Ra U V W T P)
    (h' : RayleighSpatialCartesianModesAfterZero step₁ step₂ Pr Ra U' V' W' T' P') :
    ∀ j, Set.EqOn (U j) (U' j) (Set.Ici 0) ∧ Set.EqOn (V j) (V' j) (Set.Ici 0) ∧
      Set.EqOn (W j) (W' j) (Set.Ici 0) ∧ Set.EqOn (T j) (T' j) (Set.Ici 0) := by
  sorry


/-- Strongly continuous periodic velocity and temperature fields are
unique when their modal equations hold at strictly positive times. -/
theorem rayleigh_benard_spatial_cartesian_fields_unique_after_zero (step₁ step₂ Pr Ra : ℝ)
    (u v w θ u' v' w' θ' : ℝ≥0 → SpatialLayer)
    (U V W T P U' V' W' T' P' : (Fin 3 → ℤ) → ℝ → ℂ)
    (hCont : Continuous u ∧ Continuous v ∧ Continuous w ∧ Continuous θ)
    (hCont' : Continuous u' ∧ Continuous v' ∧ Continuous w' ∧ Continuous θ')
    (hInit : u 0 = u' 0 ∧ v 0 = v' 0 ∧ w 0 = w' 0 ∧ θ 0 = θ' 0)
    (hRepr : ∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
      mFourierBasis.repr (u t) j = U j t ∧ mFourierBasis.repr (v t) j = V j t ∧
      mFourierBasis.repr (w t) j = W j t ∧ mFourierBasis.repr (θ t) j = T j t)
    (hRepr' : ∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
      mFourierBasis.repr (u' t) j = U' j t ∧ mFourierBasis.repr (v' t) j = V' j t ∧
      mFourierBasis.repr (w' t) j = W' j t ∧ mFourierBasis.repr (θ' t) j = T' j t)
    (h : RayleighSpatialCartesianModesAfterZero step₁ step₂ Pr Ra U V W T P)
    (h' : RayleighSpatialCartesianModesAfterZero step₁ step₂ Pr Ra U' V' W' T' P') :
    u = u' ∧ v = v' ∧ w = w' ∧ θ = θ' := by
  sorry


end Coelestis.ContinuumMechanics
