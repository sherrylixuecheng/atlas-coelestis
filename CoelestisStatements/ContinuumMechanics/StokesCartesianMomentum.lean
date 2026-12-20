import CoelestisStatements.ContinuumMechanics.StokesCartesianDivergence

/-!
# FL-06 · Cartesian momentum of the exterior Stokes sphere solution

The Cartesian pressure gradient and velocity Laplacian are obtained by
differentiating in each coordinate. Away from the origin these reduce to
the two radial momentum coefficients already verified for the sphere
profiles. Together with the Cartesian divergence result, this verifies
the stationary Stokes equations. Exterior-domain uniqueness is separate.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Filter
open scoped Topology BigOperators

/-- Coordinate derivative along the line obtained by varying one coordinate. -/
noncomputable def stokesPartial (f : (Fin 3 → ℝ) → ℝ) (j : Fin 3)
    (x : Fin 3 → ℝ) : ℝ := deriv (fun t => f (Function.update x j t)) (x j)

set_option maxHeartbeats 1000000 in
private theorem stokes_radius_coordinate (x : Fin 3 → ℝ) (j : Fin 3) (t : ℝ)
    (hr : 0 < stokesCartesianRadius (Function.update x j t)) :
    HasDerivAt (fun y => stokesCartesianRadius (Function.update x j y))
      (t / stokesCartesianRadius (Function.update x j t)) t := by
  let q := ∑ k ∈ Finset.univ.erase j, (x k) ^ 2
  have hs (y : ℝ) : (∑ k, (Function.update x j y k) ^ 2) = q + y ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl (fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  have hq : q + t ^ 2 ≠ 0 := by
    intro hn
    simp [stokesCartesianRadius, hs, hn] at hr
  simp only [stokesCartesianRadius, hs]
  have hdq : HasDerivAt (fun y : ℝ => q + y ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add q
  have hd := (Real.hasDerivAt_sqrt hq).comp t hdq
  exact hd.congr_deriv (by ring)

private theorem stokes_axis_coordinate (e x : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun y => ∑ k, e k * Function.update x j y k) (e j) t := by
  let q := ∑ k ∈ Finset.univ.erase j, e k * x k
  have hs (y : ℝ) : (∑ k, e k * Function.update x j y k) = q + e j * y := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl (fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  simp_rw [hs]
  simpa using ((hasDerivAt_id t).const_mul (e j)).const_add q

private theorem stokes_position_coordinate (x : Fin 3 → ℝ) (j i : Fin 3) (t : ℝ) :
    HasDerivAt (fun y => Function.update x j y i) (if i = j then 1 else 0) t := by
  by_cases hij : i = j
  · subst i
    rw [ite_eq_left rfl]
    have hUpdate : (fun y : ℝ => Function.update x j y j) = (fun y => y) :=
      funext (fun y => Function.update_self j y x)
    rw [hUpdate]
    exact hasDerivAt_id' t
  · simpa only [Function.update_of_ne hij, if_neg hij] using hasDerivAt_const t (x i)

/-- Exact Cartesian pressure gradient for a radial pressure coefficient. -/
theorem stokes_cartesian_pressure_gradient (p : ℝ → ℝ) (e x : Fin 3 → ℝ) (i : Fin 3)
    (hr : 0 < stokesCartesianRadius x) (hp : DifferentiableAt ℝ p (stokesCartesianRadius x)) :
    stokesPartial (fun y => p (stokesCartesianRadius y) * (∑ j, e j * y j)) i x =
      p (stokesCartesianRadius x) * e i +
        deriv p (stokesCartesianRadius x) / stokesCartesianRadius x *
          (∑ j, e j * x j) * x i := by
  have hr' := stokes_radius_coordinate x i (x i) (by simpa using hr)
  have hp' : HasDerivAt p (deriv p (stokesCartesianRadius x))
      (stokesCartesianRadius (Function.update x i (x i))) := by simpa using hp.hasDerivAt
  have h := ((hp'.comp (x i) hr').mul (stokes_axis_coordinate e x i (x i))).deriv
  unfold stokesPartial
  refine h.trans ?_
  simp only [Function.comp_apply, Function.update_eq_self]
  ring

/-- The Cartesian Laplacian reduces to the two standard radial coefficients. -/
theorem stokes_cartesian_velocity_laplacian (A B : ℝ → ℝ) (e x : Fin 3 → ℝ) (i : Fin 3)
    (hr : 0 < stokesCartesianRadius x)
    (hA : ∀ r, 0 < r → ContDiffAt ℝ 2 A r) (hB : ∀ r, 0 < r → ContDiffAt ℝ 2 B r) :
    (∑ j, stokesPartial (stokesPartial (fun y => stokesCartesianVelocity A B e y i) j) j x) =
      (deriv (deriv A) (stokesCartesianRadius x) +
        2 * deriv A (stokesCartesianRadius x) / stokesCartesianRadius x +
        2 * B (stokesCartesianRadius x)) * e i +
      (deriv (deriv B) (stokesCartesianRadius x) +
        6 * deriv B (stokesCartesianRadius x) / stokesCartesianRadius x) *
        (∑ j, e j * x j) * x i := by
  let r := stokesCartesianRadius x
  let s := ∑ k, e k * x k
  have hrne : r ≠ 0 := hr.ne'
  have hrs : r ^ 2 = ∑ k, (x k) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsecond (j : Fin 3) :
      stokesPartial (stokesPartial (fun y => stokesCartesianVelocity A B e y i) j) j x =
        (deriv (deriv A) r * (x j / r) ^ 2 +
          deriv A r * (1 / r - (x j) ^ 2 / r ^ 3)) * e i +
        (deriv (deriv B) r * (x j / r) ^ 2 +
          deriv B r * (1 / r - (x j) ^ 2 / r ^ 3)) * s * x i +
        2 * deriv B r * (x j / r) * (e j * x i + s * (if i = j then 1 else 0)) +
        2 * B r * e j * (if i = j then 1 else 0) := by
    let R := fun y => stokesCartesianRadius (Function.update x j y)
    let S := fun y => ∑ k, e k * Function.update x j y k
    let Y := fun y => Function.update x j y i
    let δ : ℝ := if i = j then 1 else 0
    have hR0 : R (x j) = r := by simp [R, r]
    have hS0 : S (x j) = s := by simp [S, s]
    have hY0 : Y (x j) = x i := by simp [Y]
    have hRp : 0 < R (x j) := hR0.symm ▸ hr
    have hR : HasDerivAt R (x j / R (x j)) (x j) :=
      stokes_radius_coordinate x j (x j) hRp
    have hRa : HasDerivAt R (x j / r) (x j) := by simpa only [hR0] using hR
    have hRat := (hasDerivAt_id (x j)).div hRa hRp.ne'
    have hRa2 : HasDerivAt (fun t => t / R t) (1 / r - (x j) ^ 2 / r ^ 3) (x j) := by
      apply hRat.congr_deriv
      simp only [hR0, id_eq]
      field_simp [hrne] <;> ring
    have hS := stokes_axis_coordinate e x j (x j)
    have hY := stokes_position_coordinate x j i (x j)
    change HasDerivAt S (e j) (x j) at hS
    change HasDerivAt Y δ (x j) at hY
    let H := fun t => deriv A (R t) * (t / R t) * e i +
      deriv B (R t) * (t / R t) * S t * Y t +
      B (R t) * e j * Y t + B (R t) * S t * δ
    have hEq : (fun t => stokesPartial (fun y => stokesCartesianVelocity A B e y i) j
        (Function.update x j t)) =ᶠ[𝓝 (x j)] H := by
      filter_upwards [hRa.continuousAt.eventually (eventually_gt_nhds hRp)] with t ht
      have ha := ((hA (R t) ht).differentiableAt (by norm_num)).hasDerivAt.comp t
        (stokes_radius_coordinate x j t ht)
      have hb := ((hB (R t) ht).differentiableAt (by norm_num)).hasDerivAt.comp t
        (stokes_radius_coordinate x j t ht)
      have h := ((ha.mul_const (e i)).add
        ((hb.mul (stokes_axis_coordinate e x j t)).mul (stokes_position_coordinate x j i t))).deriv
      simp only [stokesPartial, Function.update_self, Function.update_idem]
      change deriv (fun y => stokesCartesianVelocity A B e (Function.update x j y) i) t = H t
      refine h.trans ?_
      simp only [Function.comp_apply, Pi.mul_apply]
      dsimp [H, R, S, Y, δ]
      ring
    have ha₁ := (((hA (R (x j)) hRp).derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt.comp (x j) hRa
    have hb₁ := (((hB (R (x j)) hRp).derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt.comp (x j) hRa
    have hb := ((hB (R (x j)) hRp).differentiableAt (by norm_num)).hasDerivAt.comp (x j) hRa
    have hh := ((((ha₁.mul hRa2).mul_const (e i)).add (((hb₁.mul hRa2).mul hS).mul hY)).add
      ((hb.mul_const (e j)).mul hY)).add ((hb.mul hS).mul_const δ)
    change deriv (fun t => stokesPartial (fun y => stokesCartesianVelocity A B e y i) j
      (Function.update x j t)) (x j) = _
    rw [hEq.deriv_eq]
    exact hh.deriv.trans (by simp only [Pi.mul_apply, Function.comp_apply, hR0, hS0, hY0, δ]; ring)
  simp_rw [hsecond]
  change _ = (deriv (deriv A) r + 2 * deriv A r / r + 2 * B r) * e i +
      (deriv (deriv B) r + 6 * deriv B r / r) * s * x i
  let Q := ∑ j, (x j) ^ 2
  have hcalc :
      (∑ j, ((deriv (deriv A) r * (x j / r) ^ 2 +
          deriv A r * (1 / r - (x j) ^ 2 / r ^ 3)) * e i +
        (deriv (deriv B) r * (x j / r) ^ 2 +
          deriv B r * (1 / r - (x j) ^ 2 / r ^ 3)) * s * x i +
        2 * deriv B r * (x j / r) * (e j * x i + s * (if i = j then 1 else 0)) +
        2 * B r * e j * (if i = j then 1 else 0))) =
      (deriv (deriv A) r * (Q / r ^ 2) + deriv A r * (3 / r - Q / r ^ 3) +
        2 * B r) * e i +
      (deriv (deriv B) r * (Q / r ^ 2) + deriv B r * (3 / r - Q / r ^ 3) +
        4 * deriv B r / r) * s * x i := by
    fin_cases i <;> simp [Fin.sum_univ_three, Q, s] <;> field_simp [hrne] <;> ring
  rw [hcalc, show Q = r ^ 2 from hrs.symm]
  field_simp [hrne] <;> ring

/-- The classical exterior profiles solve the Cartesian stationary momentum
equation componentwise at every point of the exterior domain. -/
theorem stokes_sphere_cartesian_momentum (a μ U : ℝ) (e x : Fin 3 → ℝ)
    (i : Fin 3) (ha : 0 < a) (hx : a ≤ stokesCartesianRadius x) :
    μ * (∑ j, stokesPartial (stokesPartial (fun y =>
      stokesCartesianVelocity (stokesSphereA a U) (stokesSphereB a U) e y i) j) j x) =
      stokesPartial (fun y => stokesSpherePressure a μ U (stokesCartesianRadius y) *
        (∑ j, e j * y j)) i x := by
  let r := stokesCartesianRadius x
  have hr : 0 < r := ha.trans_le hx
  have hz (n : ℕ) (p : ℝ) (hp : p ≠ 0) :
      ContDiffAt ℝ 2 (fun y : ℝ => y ^ (-(n : ℤ))) p := by
    have hInv : ContDiffAt ℝ 2 (fun y : ℝ => y⁻¹) p := contDiffAt_inv ℝ hp
    simpa only [zpow_neg, zpow_natCast, inv_pow] using hInv.pow n
  have hA (p : ℝ) (hp : 0 < p) : ContDiffAt ℝ 2 (stokesSphereA a U) p := by
    exact (contDiffAt_const.sub (contDiffAt_const.mul (hz 1 p hp.ne'))).sub (contDiffAt_const.mul (hz 3 p hp.ne'))
  have hB (p : ℝ) (hp : 0 < p) : ContDiffAt ℝ 2 (stokesSphereB a U) p := by
    exact (contDiffAt_const.mul (hz 3 p hp.ne')).add (contDiffAt_const.mul (hz 5 p hp.ne'))
  have hP : DifferentiableAt ℝ (stokesSpherePressure a μ U) r :=
    (contDiffAt_const.mul (hz 3 r hr.ne')).differentiableAt (by norm_num)
  rw [stokes_cartesian_velocity_laplacian _ _ e x i hr hA hB,
    stokes_cartesian_pressure_gradient _ e x i hr hP]
  obtain ⟨_, hA', hB'⟩ := stokes_sphere_radial_momentum a μ U r hr
  change μ * ((deriv (deriv (stokesSphereA a U)) r + 2 * deriv (stokesSphereA a U) r / r +
    2 * stokesSphereB a U r) * e i +
    (deriv (deriv (stokesSphereB a U)) r + 6 * deriv (stokesSphereB a U) r / r) *
      (∑ j, e j * x j) * x i) = _
  calc
    _ = (μ * (deriv (deriv (stokesSphereA a U)) r +
        2 * deriv (stokesSphereA a U) r / r + 2 * stokesSphereB a U r)) * e i +
      (μ * (deriv (deriv (stokesSphereB a U)) r +
        6 * deriv (stokesSphereB a U) r / r)) * (∑ j, e j * x j) * x i := by ring
    _ = _ := by rw [hA', hB']

end Coelestis.ContinuumMechanics
