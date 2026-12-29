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
  refine ⟨fun _ => rfl, fun i => ?_, fun i d => ?_⟩
  · exact hasDerivAt_const t (rayleighConductiveField Pr Ra x i)
  · by_cases hd : d = 2
    · subst d
      refine ⟨fun s => (rayleighConductiveJet Pr Ra s).spatial i 2, ?_, rfl, ?_⟩
      · intro s
        fin_cases i
        · exact hasDerivAt_const s 0
        · exact hasDerivAt_const s 0
        · exact hasDerivAt_const s 0
        · change HasDerivAt (fun y => 1 - (Function.update x 2 y) 2) (-1) s
          simp only [Function.update_self]
          convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s) using 1
          simp
        · change HasDerivAt (fun y => Pr * Ra *
            ((Function.update x 2 y) 2 - ((Function.update x 2 y) 2)^2 / 2))
            (Pr * Ra * (1 - s)) s
          simp only [Function.update_self]
          have h := ((hasDerivAt_id' s).sub
            (((hasDerivAt_id' s).pow 2).div_const 2)).const_mul (Pr * Ra)
          convert h using 1
          norm_num
      · fin_cases i
        · exact hasDerivAt_const (x 2) 0
        · exact hasDerivAt_const (x 2) 0
        · exact hasDerivAt_const (x 2) 0
        · exact hasDerivAt_const (x 2) (-1 : ℝ)
        · change HasDerivAt (fun y => Pr * Ra * (1 - y)) (-(Pr * Ra)) (x 2)
          convert ((hasDerivAt_const (x 2) (1 : ℝ)).sub
            (hasDerivAt_id' (x 2))).const_mul (Pr * Ra) using 1
          simp
    · refine ⟨fun _ => 0, fun s => ?_, ?_, ?_⟩
      · have he : (fun y => rayleighConductiveField Pr Ra (Function.update x d y) i) =
            fun _ => rayleighConductiveField Pr Ra x i := by
          funext y
          simp only [rayleighConductiveField, Function.update_of_ne (Ne.symm hd)]
        rw [he]
        exact hasDerivAt_const s _
      · fin_cases i <;> simp [rayleighConductiveJet, hd]
      · fin_cases i <;> simp [rayleighConductiveJet, hd, hasDerivAt_const]

/-- The substituted jet is the jet of the actual amplitude-scaled
perturbation of the conductive field. -/
theorem rayleigh_boussinesq_disturbance_realizes (Pr Ra ε t : ℝ) (x : RayleighBoussinesqPoint)
    (U : ℝ → RayleighBoussinesqPoint → Fin 5 → ℝ)
    (J : RayleighBoussinesqJet) (hU : J.Realizes U t x) :
    (rayleighDisturbedJet Pr Ra (x 2) ε J).Realizes
      (fun s y i => rayleighConductiveField Pr Ra y i + ε * U s y i) t x := by
  obtain ⟨hb₀,hbt,hbx⟩ := rayleigh_boussinesq_conduction_realizes Pr Ra t x
  obtain ⟨hu₀,hut,hux⟩ := hU
  refine ⟨fun i => by simp only [rayleighDisturbedJet, hb₀ i, hu₀ i], fun i => ?_, fun i d => ?_⟩
  · exact (hbt i).add ((hut i).const_mul ε)
  · obtain ⟨gB,hB,hB₀,hB₂⟩ := hbx i d
    obtain ⟨gU,hg,hg₀,hg₂⟩ := hux i d
    refine ⟨fun s => gB s + ε * gU s, fun s => (hB s).add ((hg s).const_mul ε), ?_, ?_⟩
    · simp only [rayleighDisturbedJet, hB₀, hg₀]
    · exact hB₂.add (hg₂.const_mul ε)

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
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i <;>
      simp [rayleighBoussinesqMomentum, rayleighBoussinesqLinearMomentum,
        rayleighBoussinesqAdvection, rayleighBoussinesqLaplacian,
        rayleighDisturbedJet, rayleighConductiveJet, rayleighVelocityIndex, Fin.sum_univ_three] <;> ring
  · simp [rayleighBoussinesqHeat, rayleighBoussinesqLinearHeat,
      rayleighBoussinesqAdvection, rayleighBoussinesqLaplacian,
      rayleighDisturbedJet, rayleighConductiveJet, rayleighVelocityIndex, Fin.sum_univ_three]
    ring
  · simp [rayleighBoussinesqDivergence, rayleighDisturbedJet, rayleighConductiveJet,
      rayleighVelocityIndex, Fin.sum_univ_three]
    ring

/-- The nonlinear free-slip and isothermal plate residuals are exactly
linear in the disturbance amplitude, at either plate. -/
theorem rayleigh_boussinesq_plate_expansion (Pr Ra z ε : ℝ) (J : RayleighBoussinesqJet)
    (i : Fin 4) :
    rayleighBoussinesqPlate z (rayleighDisturbedJet Pr Ra z ε J) i =
      ε * rayleighBoussinesqLinearPlate J i := by
  fin_cases i <;>
    simp [rayleighBoussinesqPlate, rayleighBoussinesqLinearPlate, rayleighDisturbedJet,
      rayleighConductiveJet]

/-- The hydrostatic conductive state has zero bulk residual and obeys the
free-slip and fixed-temperature conditions at either plate. -/
theorem rayleigh_boussinesq_conduction_equilibrium (Pr Ra z : ℝ) :
    let B := rayleighConductiveJet Pr Ra z
    (∀ i, rayleighBoussinesqMomentum Pr Ra B i = 0) ∧
    rayleighBoussinesqHeat B = 0 ∧ rayleighBoussinesqDivergence B = 0 ∧
    ∀ i, rayleighBoussinesqPlate z B i = 0 := by
  let B := rayleighConductiveJet Pr Ra z
  have hJet : rayleighDisturbedJet Pr Ra z 0 B = B := by simp [rayleighDisturbedJet, B]
  have hBulk := rayleigh_boussinesq_residual_expansion Pr Ra z 0 B
  refine ⟨fun i => ?_, ?_, ?_, fun i => ?_⟩
  · simpa only [hJet, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] using hBulk.1 i
  · simpa only [hJet, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] using hBulk.2.1
  · simpa only [hJet, zero_mul] using hBulk.2.2
  · simpa only [hJet, zero_mul] using rayleigh_boussinesq_plate_expansion Pr Ra z 0 B i

private theorem rayleigh_residual_first_variation (L Q : ℝ) :
    HasDerivAt (fun ε : ℝ => ε * L + ε^2 * Q) L 0 := by
  convert ((hasDerivAt_id' (0 : ℝ)).mul_const L).add
    (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const Q) using 1
  norm_num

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
  refine ⟨fun i => ?_, ?_, ?_, fun i => ?_⟩
  · rw [show (fun ε => rayleighBoussinesqMomentum Pr Ra (rayleighDisturbedJet Pr Ra z ε J) i) =
      _ from funext (fun ε => (rayleigh_boussinesq_residual_expansion Pr Ra z ε J).1 i)]
    exact rayleigh_residual_first_variation _ _
  · rw [show (fun ε => rayleighBoussinesqHeat (rayleighDisturbedJet Pr Ra z ε J)) =
      _ from funext (fun ε => (rayleigh_boussinesq_residual_expansion Pr Ra z ε J).2.1)]
    exact rayleigh_residual_first_variation _ _
  · rw [show (fun ε => rayleighBoussinesqDivergence (rayleighDisturbedJet Pr Ra z ε J)) =
      _ from funext (fun ε => (rayleigh_boussinesq_residual_expansion Pr Ra z ε J).2.2)]
    simpa only [one_mul] using
      (hasDerivAt_id' (0 : ℝ)).mul_const (rayleighBoussinesqDivergence J)
  · rw [show (fun ε => rayleighBoussinesqPlate z (rayleighDisturbedJet Pr Ra z ε J) i) =
      _ from funext (fun ε => rayleigh_boussinesq_plate_expansion Pr Ra z ε J i)]
    simpa only [one_mul] using
      (hasDerivAt_id' (0 : ℝ)).mul_const (rayleighBoussinesqLinearPlate J i)

end Coelestis.ContinuumMechanics
