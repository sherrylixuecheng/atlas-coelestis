import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# FL-20 · Linearization of Boussinesq convection about conduction

The nondimensional time scale is the thermal diffusion time. The free-slip,
isothermal plates are at heights zero and one, and the full temperature is
one at the lower plate and zero at the upper plate. The perturbation
pressure uses the same scale as the Cartesian momentum equations.

At a space-time point, time and spatial coordinate derivatives of the
fields determine a second-order jet. The exact nonlinear residual of the
amplitude-scaled disturbance separates into its first variation and the
quadratic advection remainder. The boundary residual is exactly linear in
amplitude. These local identities apply to smooth disturbances in any
horizontal geometry admitting the coordinate slices.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.ContinuumMechanics

/-- The component order is two horizontal velocities, vertical velocity,
temperature, pressure. Second spatial derivatives are unmixed. -/
structure RayleighBoussinesqJet where
  value : Fin 5 → ℝ
  time : Fin 5 → ℝ
  spatial : Fin 5 → Fin 3 → ℝ
  second : Fin 5 → Fin 3 → ℝ

/-- Cartesian coordinates before restricting to the physical layer. -/
abbrev RayleighBoussinesqPoint := Fin 3 → ℝ

/-- A concrete jet of a real field, with derivatives of the coordinate
slices and their first derivatives. -/
def RayleighBoussinesqJet.Realizes (J : RayleighBoussinesqJet)
    (U : ℝ → RayleighBoussinesqPoint → Fin 5 → ℝ) (t : ℝ) (x : RayleighBoussinesqPoint) : Prop :=
  (∀ i, J.value i = U t x i) ∧
  (∀ i, HasDerivAt (fun s => U s x i) (J.time i) t) ∧
  ∀ i d, ∃ g : ℝ → ℝ,
    (∀ s, HasDerivAt (fun y => U t (Function.update x d y) i) (g s) s) ∧
    g (x d) = J.spatial i d ∧ HasDerivAt g (J.second i d) (x d)

/-- The conductive temperature and its hydrostatic pressure, up to an
irrelevant constant pressure gauge. -/
noncomputable def rayleighConductiveField (Pr Ra : ℝ) (x : RayleighBoussinesqPoint) : Fin 5 → ℝ :=
  ![0, 0, 0, 1 - x 2, Pr * Ra * (x 2 - (x 2)^2 / 2)]

/-- The jet of the conductive state at height z. -/
noncomputable def rayleighConductiveJet (Pr Ra z : ℝ) : RayleighBoussinesqJet where
  value := ![0, 0, 0, 1 - z, Pr * Ra * (z - z^2 / 2)]
  time := fun _ => 0
  spatial := ![fun _ => 0, fun _ => 0, fun _ => 0,
    fun d => if d = 2 then -1 else 0,
    fun d => if d = 2 then Pr * Ra * (1 - z) else 0]
  second := ![fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    fun d => if d = 2 then -(Pr * Ra) else 0]

/-- Add amplitude-scaled perturbations to the conductive jet. -/
noncomputable def rayleighDisturbedJet (Pr Ra z ε : ℝ) (J : RayleighBoussinesqJet) : RayleighBoussinesqJet :=
  let B := rayleighConductiveJet Pr Ra z
  { value := fun i => B.value i + ε * J.value i
    time := fun i => B.time i + ε * J.time i
    spatial := fun i d => B.spatial i d + ε * J.spatial i d
    second := fun i d => B.second i d + ε * J.second i d }

/-- Embed the three velocity components into the five field components. -/
def rayleighVelocityIndex (i : Fin 3) : Fin 5 := Fin.castLE (by decide) i

/-- Convective derivative of a scalar or velocity component. -/
def rayleighBoussinesqAdvection (J : RayleighBoussinesqJet) (i : Fin 5) : ℝ :=
  ∑ d : Fin 3, J.value (rayleighVelocityIndex d) * J.spatial i d

/-- The componentwise Laplacian. -/
def rayleighBoussinesqLaplacian (J : RayleighBoussinesqJet) (i : Fin 5) : ℝ :=
  ∑ d : Fin 3, J.second i d

/-- Incompressibility residual. -/
def rayleighBoussinesqDivergence (J : RayleighBoussinesqJet) : ℝ :=
  ∑ d : Fin 3, J.spatial (rayleighVelocityIndex d) d

/-- Full momentum residual with advective inertia and buoyancy of the full
temperature field. The residual is the time derivative minus the right side. -/
def rayleighBoussinesqMomentum (Pr Ra : ℝ) (J : RayleighBoussinesqJet) (i : Fin 3) : ℝ :=
  let v := rayleighVelocityIndex i
  J.time v + rayleighBoussinesqAdvection J v + J.spatial 4 i -
    Pr * rayleighBoussinesqLaplacian J v - (if i = 2 then Pr * Ra * J.value 3 else 0)

/-- Full heat residual with convection of the full temperature field. -/
def rayleighBoussinesqHeat (J : RayleighBoussinesqJet) : ℝ :=
  J.time 3 + rayleighBoussinesqAdvection J 3 - rayleighBoussinesqLaplacian J 3

/-- The linear momentum residual in the Cartesian Fourier convention
before taking any Fourier transform. -/
def rayleighBoussinesqLinearMomentum (Pr Ra : ℝ) (J : RayleighBoussinesqJet) (i : Fin 3) : ℝ :=
  let v := rayleighVelocityIndex i
  J.time v + J.spatial 4 i - Pr * rayleighBoussinesqLaplacian J v -
    (if i = 2 then Pr * Ra * J.value 3 else 0)

/-- The linear heat residual. Upward velocity advects the negative
conductive temperature gradient. -/
def rayleighBoussinesqLinearHeat (J : RayleighBoussinesqJet) : ℝ :=
  J.time 3 - rayleighBoussinesqLaplacian J 3 - J.value 2

/-- Full free-slip and fixed-temperature plate residuals. On the two plates
the imposed temperature is the conductive value at that height. -/
def rayleighBoussinesqPlate (z : ℝ) (J : RayleighBoussinesqJet) : Fin 4 → ℝ :=
  ![J.value 2, J.spatial 0 2, J.spatial 1 2, J.value 3 - (1 - z)]

/-- Homogeneous free-slip and isothermal disturbance conditions. -/
def rayleighBoussinesqLinearPlate (J : RayleighBoussinesqJet) : Fin 4 → ℝ :=
  ![J.value 2, J.spatial 0 2, J.spatial 1 2, J.value 3]

/-- The displayed base jet comes from differentiating the conductive
temperature and hydrostatic pressure fields. -/
theorem rayleigh_boussinesq_conduction_realizes (Pr Ra t : ℝ) (x : RayleighBoussinesqPoint) :
    (rayleighConductiveJet Pr Ra (x 2)).Realizes (fun _ y => rayleighConductiveField Pr Ra y) t x := by
  sorry

/-- The substituted jet is the jet of the actual amplitude-scaled
perturbation of the conductive field. -/
theorem rayleigh_boussinesq_disturbance_realizes (Pr Ra ε t : ℝ) (x : RayleighBoussinesqPoint)
    (U : ℝ → RayleighBoussinesqPoint → Fin 5 → ℝ)
    (J : RayleighBoussinesqJet) (hU : J.Realizes U t x) :
    (rayleighDisturbedJet Pr Ra (x 2) ε J).Realizes
      (fun s y i => rayleighConductiveField Pr Ra y i + ε * U s y i) t x := by
  sorry

/-- Exact expansion of the actual nonlinear bulk residual. At zero
amplitude this verifies the conductive state is an equilibrium. -/
theorem rayleigh_boussinesq_residual_expansion (Pr Ra z ε : ℝ) (J : RayleighBoussinesqJet) :
    let D := rayleighDisturbedJet Pr Ra z ε J
    (∀ i, rayleighBoussinesqMomentum Pr Ra D i =
      ε * rayleighBoussinesqLinearMomentum Pr Ra J i +
        ε^2 * rayleighBoussinesqAdvection J (rayleighVelocityIndex i)) ∧
    rayleighBoussinesqHeat D =
      ε * rayleighBoussinesqLinearHeat J + ε^2 * rayleighBoussinesqAdvection J 3 ∧
    rayleighBoussinesqDivergence D = ε * rayleighBoussinesqDivergence J := by
  sorry

/-- The nonlinear free-slip and isothermal plate residuals are exactly
linear in the disturbance amplitude, at either plate. -/
theorem rayleigh_boussinesq_plate_expansion (Pr Ra z ε : ℝ) (J : RayleighBoussinesqJet)
    (i : Fin 4) :
    rayleighBoussinesqPlate z (rayleighDisturbedJet Pr Ra z ε J) i =
      ε * rayleighBoussinesqLinearPlate J i := by
  sorry

/-- The hydrostatic conductive state has zero bulk residual and obeys the
free-slip and fixed-temperature conditions at either plate. -/
theorem rayleigh_boussinesq_conduction_equilibrium (Pr Ra z : ℝ) :
    let B := rayleighConductiveJet Pr Ra z
    (∀ i, rayleighBoussinesqMomentum Pr Ra B i = 0) ∧
    rayleighBoussinesqHeat B = 0 ∧ rayleighBoussinesqDivergence B = 0 ∧
    ∀ i, rayleighBoussinesqPlate z B i = 0 := by
  sorry

/-- First variation along an amplitude-scaled disturbance of the conductive equilibrium.
The vanishing first variations are precisely the linear equations and the
homogeneous plate conditions. -/
theorem rayleigh_boussinesq_first_variation (Pr Ra z : ℝ) (J : RayleighBoussinesqJet) :
    (∀ i, HasDerivAt (fun ε => rayleighBoussinesqMomentum Pr Ra
      (rayleighDisturbedJet Pr Ra z ε J) i) (rayleighBoussinesqLinearMomentum Pr Ra J i) 0) ∧
    HasDerivAt (fun ε => rayleighBoussinesqHeat (rayleighDisturbedJet Pr Ra z ε J))
      (rayleighBoussinesqLinearHeat J) 0 ∧
    HasDerivAt (fun ε => rayleighBoussinesqDivergence (rayleighDisturbedJet Pr Ra z ε J))
      (rayleighBoussinesqDivergence J) 0 ∧
    ∀ i, HasDerivAt (fun ε => rayleighBoussinesqPlate z (rayleighDisturbedJet Pr Ra z ε J) i)
      (rayleighBoussinesqLinearPlate J i) 0 := by
  sorry

end Coelestis.ContinuumMechanics
