import CoelestisStatements.ContinuumMechanics.StokesSphereMomentum
import Mathlib

/-!
# FL-06 · Cartesian incompressibility of the Stokes sphere field

The Cartesian ansatz is uᵢ = A(r)eᵢ + B(r)(e⋅x)xᵢ. Differentiate
each component in its coordinate direction using the Euclidean radius
and sum. This gives the radial divergence expression and, with the
existing sphere profiles, zero divergence away from the origin.
Cartesian momentum and exterior-domain uniqueness are separate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.ContinuumMechanics

noncomputable def stokesCartesianRadius (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ j, (x j) ^ 2)

noncomputable def stokesCartesianVelocity (A B : ℝ → ℝ) (e x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  A (stokesCartesianRadius x) * e i +
    B (stokesCartesianRadius x) * (∑ j, e j * x j) * x i

set_option maxHeartbeats 1000000 in
theorem stokes_cartesian_divergence_formula (A B : ℝ → ℝ) (e x : Fin 3 → ℝ)
    (a' b' : ℝ) (hr : 0 < stokesCartesianRadius x)
    (hA : HasDerivAt A a' (stokesCartesianRadius x))
    (hB : HasDerivAt B b' (stokesCartesianRadius x)) :
    (∑ i : Fin 3, deriv (fun t : ℝ => stokesCartesianVelocity A B e (Function.update x i t) i)
      (x i)) =
      (a' / stokesCartesianRadius x + stokesCartesianRadius x * b' +
        4 * B (stokesCartesianRadius x)) * (∑ j, e j * x j) := by
  let r := stokesCartesianRadius x
  let b := B r
  let s := ∑ j, e j * x j
  have hsum : 0 ≤ ∑ j, (x j) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs : r ^ 2 = ∑ j, (x j) ^ 2 := Real.sq_sqrt hsum
  have hspos : 0 < ∑ j, (x j) ^ 2 := by rw [← hs]; exact sq_pos_of_pos hr
  have hpart (i : Fin 3) :
      HasDerivAt (fun t : ℝ => stokesCartesianVelocity A B e (Function.update x i t) i)
        (a' * (x i / r) * e i + b' * (x i / r) * s * x i + b * e i * x i + b * s) (x i) := by
    let q := ∑ j ∈ Finset.univ.erase i, (x j) ^ 2
    let p := ∑ j ∈ Finset.univ.erase i, e j * x j
    have hq (t : ℝ) : (∑ j, (Function.update x i t j) ^ 2) = q + t ^ 2 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    have hp (t : ℝ) : (∑ j, e j * Function.update x i t j) = p + e i * t := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    have hqu : q + (x i) ^ 2 = ∑ j, (x j) ^ 2 := by
      simpa using (hq (x i)).symm
    have hpu : p + e i * x i = s := by simpa [s] using (hp (x i)).symm
    have hdq : HasDerivAt (fun t : ℝ => q + t ^ 2) (2 * x i) (x i) := by
      simpa using (hasDerivAt_pow 2 (x i)).const_add q
    have hrad : HasDerivAt (fun t : ℝ => stokesCartesianRadius (Function.update x i t)) (x i / r) (x i) := by
      simp only [stokesCartesianRadius, hq]
      have hne : q + (x i) ^ 2 ≠ 0 := by rw [hqu]; exact hspos.ne'
      have hvalue : 1 / (2 * Real.sqrt (q + (x i) ^ 2)) * (2 * x i) = x i / r := by
        rw [hqu]
        change 1 / (2 * r) * (2 * x i) = x i / r
        ring
      have h := ((Real.hasDerivAt_sqrt hne).comp (x i) hdq).congr_deriv hvalue
      simpa only [Function.comp_def] using h
    have hproj : HasDerivAt (fun t : ℝ => ∑ j, e j * Function.update x i t j) (e i) (x i) := by
      simp only [hp]
      simpa using ((hasDerivAt_id (x i)).const_mul (e i)).const_add p
    have ha' : HasDerivAt A a' (stokesCartesianRadius (Function.update x i (x i))) := by
      simpa only [Function.update_eq_self] using hA
    have hb' : HasDerivAt B b' (stokesCartesianRadius (Function.update x i (x i))) := by
      simpa only [Function.update_eq_self] using hB
    have ha := ha'.comp (x i) hrad
    have hb := hb'.comp (x i) hrad
    unfold stokesCartesianVelocity
    simp only [Function.update_self]
    apply ((ha.mul_const (e i)).add ((hb.mul hproj).mul (hasDerivAt_id (x i)))).congr_deriv
    simp only [Pi.mul_apply, Function.comp_apply, Function.update_eq_self, id_eq, b, s, r]
    ring
  simp_rw [(hpart _).deriv]
  change (∑ i : Fin 3, (a' * (x i / r) * e i + b' * (x i / r) * s * x i +
    b * e i * x i + b * s)) = (a' / r + r * b' + 4 * b) * s
  calc
    _ = a' / r * s + b' / r * s * (∑ i, (x i) ^ 2) + 4 * b * s := by
      simp only [Fin.sum_univ_three, s]
      ring
    _ = _ := by
      rw [← hs]
      have hr' : r ≠ 0 := hr.ne'
      field_simp [hr'] <;> ring

theorem stokes_sphere_cartesian_incompressibility (a U : ℝ) (e x : Fin 3 → ℝ)
    (hr : 0 < stokesCartesianRadius x) :
    (∑ i : Fin 3, deriv (fun t : ℝ =>
      stokesCartesianVelocity (stokesSphereA a U) (stokesSphereB a U) e
        (Function.update x i t) i) (x i)) = 0 := by
  let r := stokesCartesianRadius x
  have hpow (n : ℤ) : DifferentiableAt ℝ (fun y : ℝ => y ^ n) r :=
    (hasDerivAt_zpow n r (Or.inl hr.ne')).differentiableAt
  have hA : DifferentiableAt ℝ (stokesSphereA a U) r :=
    ((differentiableAt_const U).sub ((hpow (-1)).const_mul _)).sub ((hpow (-3)).const_mul _)
  have hB : DifferentiableAt ℝ (stokesSphereB a U) r :=
    ((hpow (-3)).const_mul _).add ((hpow (-5)).const_mul _)
  rw [stokes_cartesian_divergence_formula _ _ _ _ _ _ hr hA.hasDerivAt hB.hasDerivAt]
  rw [(stokes_sphere_radial_momentum a 1 U r hr).1, zero_mul]

end Coelestis.ContinuumMechanics
