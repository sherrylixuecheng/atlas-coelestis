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

set_option maxHeartbeats 500000 in
private theorem wall_radius_deriv (a : ℝ) (x : Fin 3 → ℝ) (j : Fin 3)
    (ha : 0 < a) (hx : stokesCartesianRadius x = a) :
    HasDerivAt (fun t => stokesCartesianRadius (Function.update x j t)) (x j / a) (x j) := by
  let Q := ∑ k ∈ Finset.univ.erase j, (x k) ^ 2
  have hsum (t : ℝ) : (∑ k, (Function.update x j t k) ^ 2) = Q + t ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl (fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  have heval : Real.sqrt (Q + (x j) ^ 2) = a := by
    rw [← hsum, Function.update_eq_self]
    exact hx
  have hn : Q + (x j) ^ 2 ≠ 0 := by
    intro h
    rw [h, Real.sqrt_zero] at heval
    exact ha.ne' heval.symm
  have hd : HasDerivAt (fun t : ℝ => Q + t ^ 2) (2 * x j) (x j) := by
    simpa using (hasDerivAt_pow 2 (x j)).const_add Q
  simp only [stokesCartesianRadius, hsum]
  have h := (Real.hasDerivAt_sqrt hn).comp (x j) hd
  exact h.congr_deriv (by rw [heval]; ring)

private theorem wall_profile_derivatives (a U : ℝ) (ha : 0 < a) :
    HasDerivAt (stokesSphereA a U) (3 * U / (2 * a)) a ∧
      HasDerivAt (stokesSphereB a U) (-(3 * U / (2 * a ^ 3))) a := by
  have hpow (n : ℤ) := hasDerivAt_zpow n a (Or.inl ha.ne')
  constructor
  · have h := ((hasDerivAt_const a U).sub ((hpow (-1)).const_mul (3 * a * U / 4))).sub
      ((hpow (-3)).const_mul (a ^ 3 * U / 4))
    apply h.congr_deriv
    norm_num [zpow_neg] <;> field_simp [ha.ne'] <;> ring
  · have h := ((hpow (-3)).const_mul (-(3 * a * U / 4))).add
      ((hpow (-5)).const_mul (3 * a ^ 3 * U / 4))
    apply h.congr_deriv
    norm_num [zpow_neg] <;> field_simp [ha.ne'] <;> ring

private theorem wall_velocity_gradient (a U : ℝ) (e x : Fin 3 → ℝ) (i j : Fin 3)
    (ha : 0 < a) (hx : stokesCartesianRadius x = a) :
    stokesPartial (fun y => stokesCartesianVelocity
      (stokesSphereA a U) (stokesSphereB a U) e y i) j x =
        (3 * U / (2 * a ^ 2)) * x j * e i -
          (3 * U / (2 * a ^ 4)) * x j * (∑ k, e k * x k) * x i := by
  let R := fun t => stokesCartesianRadius (Function.update x j t)
  let S := fun t => ∑ k, e k * Function.update x j t k
  let X := fun t => Function.update x j t i
  let δ : ℝ := if i = j then 1 else 0
  have hr : R (x j) = a := by simpa [R] using hx
  have hrad : HasDerivAt R (x j / a) (x j) := wall_radius_deriv a x j ha hx
  have hs : HasDerivAt S (e j) (x j) := by
    let C := ∑ k ∈ Finset.univ.erase j, e k * x k
    have heq (t : ℝ) : S t = C + e j * t := by
      dsimp [S]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl (fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
    rw [show S = (fun t => C + e j * t) from funext heq]
    simpa using ((hasDerivAt_id' (x j)).const_mul (e j)).const_add C
  have hX : HasDerivAt X δ (x j) := by
    by_cases hij : i = j
    · subst i
      simpa only [X, δ, Function.update_self, if_pos rfl] using hasDerivAt_id' (x j)
    · simpa only [X, δ, Function.update_of_ne hij, if_neg hij] using hasDerivAt_const (x j) (x i)
  have hA : HasDerivAt (stokesSphereA a U) (3 * U / (2 * a)) (R (x j)) := by
    rw [hr]
    exact (wall_profile_derivatives a U ha).1
  have hB : HasDerivAt (stokesSphereB a U) (-(3 * U / (2 * a ^ 3))) (R (x j)) := by
    rw [hr]
    exact (wall_profile_derivatives a U ha).2
  have h := (((hA.comp (x j) hrad).mul_const (e i)).add
    ((((hB.comp (x j) hrad).mul hs)).mul hX)).deriv
  unfold stokesPartial
  refine h.trans ?_
  simp only [Function.comp_apply, Pi.mul_apply, hr, (stokes_sphere_wall_momentum a 1 U ha).2.1,
    zero_mul, zero_add, add_zero, S, X, Function.update_eq_self]
  field_simp [ha.ne'] <;> ring

/-- The pointwise traction is constant on the sphere, with every Cartesian
component proportional to the corresponding component of the incident direction. -/
theorem stokes_sphere_cartesian_traction (a μ U : ℝ) (e x : Fin 3 → ℝ) (i : Fin 3)
    (ha : 0 < a) (hx : stokesCartesianRadius x = a) :
    stokesSphereTraction a μ U e x i = (3 * μ * U / (2 * a)) * e i := by
  let s := ∑ k, e k * x k
  let q := ∑ j, (x j) ^ 2
  have hq : q = a ^ 2 := by
    rw [← hx]
    exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  have hp : stokesSpherePressure a μ U a = -(3 * μ * U / (2 * a ^ 2)) := by
    apply (mul_right_cancel₀ ha.ne')
    rw [(stokes_sphere_wall_momentum a μ U ha).2.2]
    field_simp [ha.ne'] <;> ring
  unfold stokesSphereTraction
  dsimp only
  simp_rw [wall_velocity_gradient _ _ _ _ _ _ ha hx, hx, hp]
  change -(-(3 * μ * U / (2 * a ^ 2)) * s) * (x i / a) + μ * _ = _
  have hsum :
      (∑ j : Fin 3,
        ((3 * U / (2 * a ^ 2)) * x j * e i -
          (3 * U / (2 * a ^ 4)) * x j * s * x i +
          ((3 * U / (2 * a ^ 2)) * x i * e j -
          (3 * U / (2 * a ^ 4)) * x i * s * x j)) * (x j / a)) =
        (3 * U / (2 * a ^ 3)) * (q * e i + x i * s) -
          (3 * U / a ^ 5) * q * s * x i := by
    simp only [Fin.sum_univ_three, q, s]
    field_simp [ha.ne'] <;> ring
  rw [hsum, hq]
  field_simp [ha.ne'] <;> ring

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
  have hrad (θ φ : ℝ) : stokesCartesianRadius (stokesSpherePoint a θ φ) = a := by
    unfold stokesCartesianRadius
    rw [show (∑ j, (stokesSpherePoint a θ φ j) ^ 2) = a ^ 2 by
      simp [Fin.sum_univ_three, stokesSpherePoint]
      calc
        _ = a ^ 2 * (Real.sin θ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + Real.cos θ ^ 2) := by ring
        _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one, Real.sin_sq_add_cos_sq, mul_one] ]
    exact Real.sqrt_sq ha.le
  unfold stokesSphereForce
  have ht (θ φ : ℝ) :
      stokesSphereTraction a μ U e (stokesSpherePoint a θ φ) i = (3 * μ * U / (2 * a)) * e i :=
    stokes_sphere_cartesian_traction a μ U e _ i ha (hrad θ φ)
  simp_rw [ht]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have heq (θ : ℝ) :
      (2 * π) * (3 * μ * U / (2 * a) * e i * a ^ 2 * Real.sin θ) =
        (2 * π * (3 * μ * U / (2 * a) * e i * a ^ 2)) * Real.sin θ := by ring
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
  field_simp [ha.ne'] <;> ring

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
  let r := stokesCartesianRadius x
  let c := 3 * a * U / 4
  let d := a ^ 3 * U / 4
  let E := ∑ j, |e j|
  let s := ∑ j, e j * x j
  let p := 3 * μ * a * U / 2
  have hr0 : 0 < r := hr
  have hrq : r ^ 2 = ∑ j, (x j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hx (j : Fin 3) : |x j| ≤ r := by
    apply abs_le_of_sq_le_sq _ hr0.le
    rw [hrq]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ j)
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs : |s| ≤ E * r := by
    dsimp [s, E]
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
  have hratio : |s * x i / r ^ 2| ≤ E := by
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hr0 2)]
    apply (div_le_iff₀ (pow_pos hr0 2)).mpr
    calc
      _ ≤ (E * r) * r := mul_le_mul hs (hx i) (abs_nonneg _) (mul_nonneg hE hr0.le)
      _ = _ := by ring
  have hu : stokesCartesianVelocity (stokesSphereA a U) (stokesSphereB a U) e x i -
      U * e i = (-c / r - d / r ^ 3) * e i +
        (-c / r + 3 * d / r ^ 3) * (s * x i / r ^ 2) := by
    simp only [stokesCartesianVelocity, stokesSphereA, stokesSphereB, r, c, d, s]
    norm_num [zpow_neg]
    field_simp [hr.ne'] <;> ring
  have h₁ : |-c / r - d / r ^ 3| ≤ |c| / r + |d| / r ^ 3 := by
    have h := abs_sub (-c / r) (d / r ^ 3)
    rw [abs_div (-c) r, abs_neg c, abs_of_pos hr0, abs_div d (r ^ 3),
      abs_of_pos (pow_pos hr0 3)] at h
    exact h
  have h₂ : |-c / r + 3 * d / r ^ 3| ≤ |c| / r + |3 * d| / r ^ 3 := by
    have h := abs_add_le (-c / r) (3 * d / r ^ 3)
    rw [abs_div (-c) r, abs_neg c, abs_of_pos hr0, abs_div (3 * d) (r ^ 3),
      abs_of_pos (pow_pos hr0 3)] at h
    exact h
  change |stokesCartesianVelocity (stokesSphereA a U) (stokesSphereB a U) e x i - U * e i| ≤
      (|c| / r + |d| / r ^ 3) * |e i| + (|c| / r + |3 * d| / r ^ 3) * E ∧
    |stokesSpherePressure a μ U r * s| ≤ |p| * E / r ^ 2
  constructor
  · rw [hu]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
      (mul_le_mul h₂ hratio (abs_nonneg _) ((abs_nonneg _).trans h₂))
  · have hp : stokesSpherePressure a μ U r = -p / r ^ 3 := by
      simp only [stokesSpherePressure, p]
      norm_num [zpow_neg, div_eq_mul_inv] <;> ring
    rw [hp, abs_mul, abs_div, abs_neg, abs_of_pos (pow_pos hr0 3)]
    calc
      _ ≤ |p| / r ^ 3 * (E * r) :=
        mul_le_mul_of_nonneg_left hs (div_nonneg (abs_nonneg _) (pow_pos hr0 3).le)
      _ = _ := by field_simp [hr.ne'] <;> ring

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
  dsimp only
  refine ⟨?_, ?_, fun i => stokes_sphere_cartesian_drag a μ U e i ha⟩
  · intro x hx
    exact ⟨stokes_sphere_cartesian_incompressibility a U e x (ha.trans_le hx),
      fun i => stokes_sphere_cartesian_momentum a μ U e x i ha hx⟩
  · intro x hx i
    obtain ⟨hA, hB, _⟩ := stokes_sphere_wall_momentum a μ U ha
    simp [stokesCartesianVelocity, hx, hA, hB]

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
  dsimp only
  refine ⟨stokes_sphere_cartesian_solution_drag a μ U e ha, ?_⟩
  intro x i hr
  exact stokes_sphere_cartesian_far_field_bound a μ U e x i hr

end Coelestis.ContinuumMechanics
