import CoelestisStatements.ContinuumMechanics.StokesCartesianMomentum

/-!
# FL-06 · Surface traction and drag of the Cartesian exterior solution

The explicit no-slip velocity and excess pressure determine the Newtonian
traction on the sphere with outward normal from the solid to the fluid.
The wall velocity gradient and the contraction of the symmetric stress
give a constant traction in the incident direction. Integrate it using the
spherical surface element. Exterior uniqueness is a separate question.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open scoped BigOperators Real Interval

/-- Newtonian stress applied to the radial unit normal, using excess pressure. -/
noncomputable def stokesSphereTraction (a μ U : ℝ) (e x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  let v := stokesCartesianVelocity (stokesSphereA a U) (stokesSphereB a U) e
  let p := stokesSpherePressure a μ U (stokesCartesianRadius x) * (∑ j, e j * x j);
  -p * (x i / a) + μ * (∑ j,
    (stokesPartial (fun y => v y i) j x + stokesPartial (fun y => v y j) i x) * (x j / a))

/-- The pointwise traction is constant on the sphere, with every Cartesian
component proportional to the corresponding component of the incident direction. -/
theorem stokes_sphere_cartesian_traction (a μ U : ℝ) (e x : Fin 3 → ℝ) (i : Fin 3)
    (ha : 0 < a) (hx : stokesCartesianRadius x = a) :
    stokesSphereTraction a μ U e x i = (3 * μ * U / (2 * a)) * e i := by
  sorry

/-- Spherical parametrization with polar axis along the third coordinate. -/
noncomputable def stokesSpherePoint (a θ φ : ℝ) : Fin 3 → ℝ :=
  ![a * Real.sin θ * Real.cos φ, a * Real.sin θ * Real.sin φ, a * Real.cos θ]

/-- Cartesian force obtained by integrating the wall traction against surface area. -/
noncomputable def stokesSphereForce (a μ U : ℝ) (e : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∫ θ in 0..π, ∫ φ in 0..(2 * π),
    stokesSphereTraction a μ U e (stokesSpherePoint a θ φ) i * a ^ 2 * Real.sin θ

theorem stokes_sphere_cartesian_drag (a μ U : ℝ) (e : Fin 3 → ℝ) (i : Fin 3)
    (ha : 0 < a) :
    stokesSphereForce a μ U e i = 6 * π * μ * a * U * e i := by
  sorry

/-- Direction-independent bounds for the velocity defect and pressure excess.
The reciprocal powers vanish as the Euclidean radius tends to infinity. -/
theorem stokes_sphere_cartesian_far_field_bound (a μ U : ℝ) (e x : Fin 3 → ℝ) (i : Fin 3)
    (hr : 0 < stokesCartesianRadius x) :
    let r := stokesCartesianRadius x
    let c := 3 * a * U / 4
    let d := a ^ 3 * U / 4
    let E := ∑ j, |e j|
    |stokesCartesianVelocity (stokesSphereA a U) (stokesSphereB a U) e x i - U * e i| ≤
      (|c| / r + |d| / r ^ 3) * |e i| + (|c| / r + |3 * d| / r ^ 3) * E ∧
    |stokesSpherePressure a μ U r * (∑ j, e j * x j)| ≤ |3 * μ * a * U / 2| * E / r ^ 2 := by
  sorry

/-- Exterior Stokes equation, no slip and total force for the same Cartesian field. -/
theorem stokes_sphere_cartesian_solution_drag (a μ U : ℝ) (e : Fin 3 → ℝ) (ha : 0 < a) :
    let u := stokesCartesianVelocity (stokesSphereA a U) (stokesSphereB a U) e
    let p := fun x => stokesSpherePressure a μ U (stokesCartesianRadius x) * (∑ j, e j * x j)
    (∀ x, a ≤ stokesCartesianRadius x →
      (∑ i, stokesPartial (fun y => u y i) i x) = 0 ∧
        ∀ i, μ * (∑ j, stokesPartial (stokesPartial (fun y => u y i) j) j x) =
          stokesPartial p i x) ∧
    (∀ x, stokesCartesianRadius x = a → ∀ i, u x i = 0) ∧
    (∀ i, stokesSphereForce a μ U e i = 6 * π * μ * a * U * e i) := by
  sorry

/-- Assembly of the explicit field equations, drag, and the radial far-field bounds. -/
theorem stokes_sphere_cartesian_solution_drag_with_far_field_bound
    (a μ U : ℝ) (e : Fin 3 → ℝ) (ha : 0 < a) :
    let u := stokesCartesianVelocity (stokesSphereA a U) (stokesSphereB a U) e
    let p := fun x => stokesSpherePressure a μ U (stokesCartesianRadius x) * (∑ j, e j * x j)
    ((∀ x, a ≤ stokesCartesianRadius x →
      (∑ i, stokesPartial (fun y => u y i) i x) = 0 ∧
        ∀ i, μ * (∑ j, stokesPartial (stokesPartial (fun y => u y i) j) j x) =
          stokesPartial p i x) ∧
      (∀ x, stokesCartesianRadius x = a → ∀ i, u x i = 0) ∧
      (∀ i, stokesSphereForce a μ U e i = 6 * π * μ * a * U * e i)) ∧
    (∀ x i, 0 < stokesCartesianRadius x →
      let r := stokesCartesianRadius x
      let c := 3 * a * U / 4
      let d := a ^ 3 * U / 4
      let E := ∑ j, |e j|
      |stokesCartesianVelocity (stokesSphereA a U) (stokesSphereB a U) e x i - U * e i| ≤
        (|c| / r + |d| / r ^ 3) * |e i| +
          (|c| / r + |3 * d| / r ^ 3) * E ∧
      |stokesSpherePressure a μ U r * (∑ j, e j * x j)| ≤
        |3 * μ * a * U / 2| * E / r ^ 2) := by
  sorry

end Coelestis.ContinuumMechanics
