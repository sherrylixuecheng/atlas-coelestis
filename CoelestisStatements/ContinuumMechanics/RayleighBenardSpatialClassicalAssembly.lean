import CoelestisStatements.ContinuumMechanics.RayleighBenardSpatialSmoothingAssembly
import CoelestisStatements.ContinuumMechanics.RayleighBenardSpatialPressureAssembly
import CoelestisStatements.ContinuumMechanics.RayleighBenardSpatialParityAssembly

/-!
# FL-20 · Pointwise periodic Rayleigh–Bénard evolution

The full three-dimensional periodic Cartesian evolution is synthesized as
a Fourier series for positive time. In the modal kinetic and thermal
energy, pressure work cancels by incompressibility. The diffusion estimate
bounds the actual Fourier coefficients uniformly on positive-time strips.
These bounds justify the derivatives of the series and give the pointwise
momentum, heat, divergence and pressure equations. Vertical parity gives
impermeability, free slip and fixed temperature on both physical plates.
-/

set_option autoImplicit false
open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate lp
namespace Coelestis.ContinuumMechanics

local notation "SpatialVolume" => Measure.pi
  (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ)))
local notation "SpatialLayer" => Lp ℂ 2 SpatialVolume

/-- Physical coordinate derivative on the reflected product torus. -/
noncomputable def rayleighSpatialDerivative (a b : ℝ) (f : UnitAddTorus (Fin 3) → ℂ)
    (x : UnitAddTorus (Fin 3)) (i : Fin 3) : ℂ :=
  deriv (fun r => f (rayleighSpatialShift a b x i r)) 0

/-- Physical Laplacian on the reflected product torus. -/
noncomputable def rayleighSpatialLaplacian (a b : ℝ) (f : UnitAddTorus (Fin 3) → ℂ)
    (x : UnitAddTorus (Fin 3)) : ℂ :=
  ∑ i : Fin 3, deriv (deriv fun r => f (rayleighSpatialShift a b x i r)) 0

/-- Pointwise linear momentum, heat, incompressibility, and pressure Poisson
on the doubled three-dimensional layer, in physical coordinate units. -/
def RayleighSpatialPointwiseEquations (a b Pr Ra : ℝ)
    (u v w θ p : ℝ → UnitAddTorus (Fin 3) → ℂ) : Prop :=
  ∀ t > 0, ∀ x : UnitAddTorus (Fin 3),
    let D := fun F i => rayleighSpatialDerivative a b (F t) x i
    let L := fun F => rayleighSpatialLaplacian a b (F t) x
    HasDerivAt (fun r => u r x) (-D p 0 + (Pr : ℂ) * L u) t ∧
    HasDerivAt (fun r => v r x) (-D p 1 + (Pr : ℂ) * L v) t ∧
    HasDerivAt (fun r => w r x) (-D p 2 + (Pr : ℂ) * L w + ((Pr * Ra : ℝ) : ℂ) * θ t x) t ∧
    HasDerivAt (fun r => θ r x) (w t x + L θ) t ∧
    D u 0 + D v 1 + D w 2 = 0 ∧ L p = ((Pr * Ra : ℝ) : ℂ) * D θ 2

/-- A real pointwise representative of the exact periodic L² field, with
two derivatives along each physical coordinate line. -/
def RayleighSpatialClassicalSlice (a b : ℝ) (f : SpatialLayer)
    (F : UnitAddTorus (Fin 3) → ℂ) : Prop :=
  (∃ g : C(UnitAddTorus (Fin 3), ℂ), (g : UnitAddTorus (Fin 3) → ℂ) = F ∧
    g.toLp 2 SpatialVolume ℂ = f) ∧
  (∀ x, (F x).im = 0) ∧
  ∀ (x : UnitAddTorus (Fin 3)) (i : Fin 3),
    DifferentiableAt ℝ (fun r => F (rayleighSpatialShift a b x i r)) 0 ∧
    DifferentiableAt ℝ (deriv fun r => F (rayleighSpatialShift a b x i r)) 0

/-- Stress-free velocity and fixed temperature on both physical plates. -/
def RayleighSpatialPointwisePlateTraces
    (u v w θ : UnitAddTorus (Fin 3) → ℂ) : Prop :=
  ∀ (x : UnitAddTorus (Fin 3)) (z : ℝ), z = 0 ∨ z = 1 →
    (w (rayleighTorusVerticalLine x z)).re = 0 ∧
    (θ (rayleighTorusVerticalLine x z)).re = 0 ∧
    deriv (fun r => (u (rayleighTorusVerticalLine x r)).re) z = 0 ∧
    deriv (fun r => (v (rayleighTorusVerticalLine x r)).re) z = 0

/-- Joint continuity in positive time and space of a field and its pure
first and second physical coordinate derivatives. -/
def RayleighSpatialJointRegularity (a b : ℝ) (F : ℝ → UnitAddTorus (Fin 3) → ℂ) : Prop :=
  ContinuousOn (fun p : ℝ × UnitAddTorus (Fin 3) => F p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
  ∀ i : Fin 3,
    ContinuousOn (fun p : ℝ × UnitAddTorus (Fin 3) => rayleighSpatialDerivative a b (F p.1) p.2 i)
      (Set.Ioi 0 ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × UnitAddTorus (Fin 3) =>
      deriv (deriv fun r => F p.1 (rayleighSpatialShift a b p.2 i r)) 0)
      (Set.Ioi 0 ×ˢ Set.univ)

/-- Time derivatives of the four evolving fields are jointly continuous
at strictly positive times. -/
def RayleighSpatialJointTimeRegularity
    (F G H S : ℝ → UnitAddTorus (Fin 3) → ℂ) : Prop :=
  let A := Set.Ioi (0:ℝ) ×ˢ (Set.univ : Set (UnitAddTorus (Fin 3)))
  let T := fun (u : ℝ → UnitAddTorus (Fin 3) → ℂ) (p : ℝ × UnitAddTorus (Fin 3)) =>
    deriv (fun t => u t p.2) p.1
  ContinuousOn (T F) A ∧ ContinuousOn (T G) A ∧ ContinuousOn (T H) A ∧ ContinuousOn (T S) A

/-- The positive-time periodic classical Boussinesq solution has jointly
continuous fields, their first and pure second physical coordinate
derivatives, and the time derivatives of velocity and temperature. -/
theorem rayleigh_benard_spatial_periodic_joint_classical_ivp (a b Pr Ra : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hPr : 0 < Pr) (u₀ v₀ w₀ θ₀ : SpatialLayer)
    (hParity : RayleighSpatialPlateParity u₀ 1 ∧ RayleighSpatialPlateParity v₀ 1 ∧
      RayleighSpatialPlateParity w₀ (-1) ∧ RayleighSpatialPlateParity θ₀ (-1))
    (hReal : (∀ᵐ x ∂SpatialVolume, (u₀ x).im = 0) ∧
      (∀ᵐ x ∂SpatialVolume, (v₀ x).im = 0) ∧ (∀ᵐ x ∂SpatialVolume, (w₀ x).im = 0) ∧
      (∀ᵐ x ∂SpatialVolume, (θ₀ x).im = 0))
    (hDiv : ∀ j : Fin 3 → ℤ,
      let (x, y, z) := rayleighSpatialWavenumbers a b j
      (x : ℂ) * mFourierBasis.repr u₀ j + (y : ℂ) * mFourierBasis.repr v₀ j +
        (z : ℂ) * mFourierBasis.repr w₀ j = 0) :
    ∃ (u v w θ p : ℝ≥0 → SpatialLayer) (F G H S R : ℝ → UnitAddTorus (Fin 3) → ℂ),
      Continuous u ∧ Continuous v ∧ Continuous w ∧ Continuous θ ∧ Continuous p ∧
      u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀ ∧ θ 0 = θ₀ ∧
      (∀ t, mFourierBasis.repr (p t) (0 : Fin 3 → ℤ) = 0) ∧
      RayleighSpatialPointwiseEquations a b Pr Ra F G H S R ∧
      RayleighSpatialJointRegularity a b F ∧ RayleighSpatialJointRegularity a b G ∧
      RayleighSpatialJointRegularity a b H ∧ RayleighSpatialJointRegularity a b S ∧
      RayleighSpatialJointRegularity a b R ∧ RayleighSpatialJointTimeRegularity F G H S ∧
      ∀ t : ℝ≥0, 0 < t →
        RayleighSpatialClassicalSlice a b (u t) (F t) ∧ RayleighSpatialClassicalSlice a b (v t) (G t) ∧
        RayleighSpatialClassicalSlice a b (w t) (H t) ∧ RayleighSpatialClassicalSlice a b (θ t) (S t) ∧
        RayleighSpatialClassicalSlice a b (p t) (R t) ∧ RayleighSpatialPointwisePlateTraces (F t) (G t) (H t) (S t) := by
  sorry

/-- The strong periodic Boussinesq evolution from arbitrary compatible L²
data has real positive-time representatives solving the pointwise linear
equations and the two free-slip isothermal plate conditions. -/
theorem rayleigh_benard_spatial_periodic_classical_ivp (a b Pr Ra : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hPr : 0 < Pr) (u₀ v₀ w₀ θ₀ : SpatialLayer)
    (hParity : RayleighSpatialPlateParity u₀ 1 ∧ RayleighSpatialPlateParity v₀ 1 ∧
      RayleighSpatialPlateParity w₀ (-1) ∧ RayleighSpatialPlateParity θ₀ (-1))
    (hReal : (∀ᵐ x ∂SpatialVolume, (u₀ x).im = 0) ∧
      (∀ᵐ x ∂SpatialVolume, (v₀ x).im = 0) ∧ (∀ᵐ x ∂SpatialVolume, (w₀ x).im = 0) ∧
      (∀ᵐ x ∂SpatialVolume, (θ₀ x).im = 0))
    (hDiv : ∀ j : Fin 3 → ℤ,
      let (x, y, z) := rayleighSpatialWavenumbers a b j
      (x : ℂ) * mFourierBasis.repr u₀ j + (y : ℂ) * mFourierBasis.repr v₀ j +
        (z : ℂ) * mFourierBasis.repr w₀ j = 0) :
    ∃ (u v w θ p : ℝ≥0 → SpatialLayer) (F G H S R : ℝ → UnitAddTorus (Fin 3) → ℂ),
      Continuous u ∧ Continuous v ∧ Continuous w ∧ Continuous θ ∧ Continuous p ∧
      u 0 = u₀ ∧ v 0 = v₀ ∧ w 0 = w₀ ∧ θ 0 = θ₀ ∧
      (∀ t, mFourierBasis.repr (p t) (0 : Fin 3 → ℤ) = 0) ∧
      RayleighSpatialPointwiseEquations a b Pr Ra F G H S R ∧
      ∀ t : ℝ≥0, 0 < t →
        RayleighSpatialClassicalSlice a b (u t) (F t) ∧ RayleighSpatialClassicalSlice a b (v t) (G t) ∧
        RayleighSpatialClassicalSlice a b (w t) (H t) ∧ RayleighSpatialClassicalSlice a b (θ t) (S t) ∧
        RayleighSpatialClassicalSlice a b (p t) (R t) ∧ RayleighSpatialPointwisePlateTraces (F t) (G t) (H t) (S t) := by
  sorry

end Coelestis.ContinuumMechanics
