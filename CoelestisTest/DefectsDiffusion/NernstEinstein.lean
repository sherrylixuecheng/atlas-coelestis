import Coelestis.DefectsDiffusion.NernstEinstein

/-!
# Tests for DD-01 · Nernst–Einstein relation

1. **The hypotheses can hold together**: `n₀ = q = k = T = E = 1`, `B = 2`, `D = 2` satisfy
   `k, T, n₀ > 0`, `q, E ≠ 0` and `D = B k T`, so the Boltzmann profile carries zero flux at
   every point, and the chained theorem applies.
2. **The Einstein relation is not automatic**: with the same data but `D = 3 ≠ B k T = 2` the flux
   is not identically zero.
3. **Known answer**: `n = 3`, `q = 2`, `D = 4`, `kT = 1 · 2` give `σ = 3 · 4 · 4 / 2 = 24`, and a
   carrier with `B = D/(kT) = 2` drifting in `E = 5` carries `j = 2 · 3 · (2 · 2 · 5) = 120 = 24 · 5`.
4. **Known answer, inverse**: `σ = n q² B = 3 · 4 · 2 = 24` gives back `D = 24 · 1 · 2 / 12 = 4`.
5. **General potential (DD-01.7)**: in the non-uniform potential `φ(x) = x²` with `q = 3`,
   `k = T = n₀ = 1`, `B = 2`, the Boltzmann profile carries zero flux for `D = 2 = B k T` and a
   non-zero flux for `D = 3`.
6. **Stokes–Einstein (DD-01.8)**: `k = T = n₀ = η = a = F = 1`, `V(x) = x` and the Stokes mobility
   `B = 1/(6π)` satisfy the force balance and the zero-flux condition together, and the theorem
   returns the known answer `D = 1/(6π)`.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion

/-- Test 1: zero flux everywhere for compatible data. -/
private theorem zeroFlux_example :
    ∀ x, particleFlux 2 2 1 (boltzmannProfile 1 1 1 1 (uniformFieldPotential 1))
      (uniformFieldPotential 1) x = 0 :=
  (zeroFlux_iff_einstein one_pos one_pos one_pos one_ne_zero one_ne_zero).mpr (by norm_num)

/-- Test 1 (continued): the chained Nernst–Einstein theorem applies to these hypotheses. -/
example (E : ℝ) : driftCurrent 3 1 2 E = nernstEinsteinConductivity 3 1 2 1 1 * E :=
  driftCurrent_eq_nernstEinstein_of_zeroFlux one_pos one_pos one_pos one_ne_zero one_ne_zero
    zeroFlux_example E

/-- Test 2: when `D ≠ B k T` the Boltzmann profile carries a non-zero flux somewhere. -/
example : ¬ ∀ x, particleFlux 3 2 1 (boltzmannProfile 1 1 1 1 (uniformFieldPotential 1))
      (uniformFieldPotential 1) x = 0 := by
  rw [zeroFlux_iff_einstein one_pos one_pos one_pos one_ne_zero one_ne_zero]
  norm_num

/-- Test 3: `σ = 24` for `n = 3`, `q = 2`, `D = 4`, `k = 1`, `T = 2`. -/
example : nernstEinsteinConductivity 3 2 4 1 2 = 24 := by
  norm_num [nernstEinsteinConductivity]

/-- Test 3 (continued): direct drift current `120 = 24 · 5`, consistent with the theorem. -/
example : driftCurrent 3 2 2 5 = 120 ∧
    driftCurrent 3 2 2 5 = nernstEinsteinConductivity 3 2 4 1 2 * 5 :=
  ⟨by norm_num [driftCurrent],
    driftCurrent_eq_nernstEinstein one_pos two_pos (by norm_num)⟩

/-- Test 4: the inverse formula recovers `D = 4` from `σ = 24`. -/
example : (4 : ℝ) = 24 * 1 * 2 / (3 * 2 ^ 2) :=
  diffusivity_of_conductivity (n := 3) (q := 2) (B := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem differentiable_sq : Differentiable ℝ (fun x : ℝ => x ^ 2) := by fun_prop

private theorem field_sq : ∃ x, deriv (fun x : ℝ => x ^ 2) x ≠ 0 :=
  ⟨1, by rw [(hasDerivAt_pow 2 (1 : ℝ)).deriv]; norm_num⟩

/-- Test 5: zero flux in the non-uniform potential `x²` when `D = B k T`. -/
example : ∀ x, particleFlux 2 2 3 (boltzmannProfile 1 3 1 1 (fun x => x ^ 2))
    (fun x => x ^ 2) x = 0 :=
  (zeroFlux_iff_einstein_of_potential one_pos one_pos one_pos (by norm_num) differentiable_sq
    field_sq).mpr (by norm_num)

/-- Test 5 (continued): a non-zero flux somewhere when `D = 3 ≠ B k T`. -/
example : ¬ ∀ x, particleFlux 3 2 3 (boltzmannProfile 1 3 1 1 (fun x => x ^ 2))
    (fun x => x ^ 2) x = 0 := by
  rw [zeroFlux_iff_einstein_of_potential one_pos one_pos one_pos (by norm_num)
    differentiable_sq field_sq]
  norm_num

/-- Test 6: the unit sphere pulled by a unit force with mobility `1/(6π)` is in force balance. -/
private theorem balance_unit :
    (1 : ℝ) + ContinuumMechanics.stokesSphereForce 1 1 (-(1 / (6 * Real.pi) * 1))
      ![1, 0, 0] 0 = 0 := by
  rw [ContinuumMechanics.stokes_sphere_cartesian_drag 1 1 _ _ 0 one_pos]
  have he : (![1, 0, 0] : Fin 3 → ℝ) 0 = 1 := rfl
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [he]
  field_simp
  ring

private theorem zeroFlux_unit :
    ∀ x, particleFlux (1 / (6 * Real.pi)) (1 / (6 * Real.pi)) 1
      (boltzmannProfile 1 1 1 1 (fun x => x)) (fun x => x) x = 0 :=
  (zeroFlux_iff_einstein_of_potential one_pos one_pos one_pos one_ne_zero differentiable_id
    ⟨0, by simp⟩).mpr (by ring)

/-- Test 6 (continued): known answer `D = k T / (6 π η a) = 1/(6π)`. -/
example : (1 / (6 * Real.pi) : ℝ) = 1 * 1 / (6 * Real.pi * 1 * 1) :=
  stokesEinstein_of_zeroFlux one_pos one_pos one_pos one_pos one_pos one_ne_zero balance_unit
    differentiable_id ⟨0, by simp⟩ zeroFlux_unit

end Coelestis.DefectsDiffusion.Test
