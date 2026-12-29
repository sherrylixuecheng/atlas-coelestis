import Coelestis.ParticlePhysics.SU2PfaffianPathParity
import Coelestis.ParticlePhysics.SU2FourModePfaffian

/-! PP-14 checks for one and two actual crossings in coupled four-mode paths. -/

set_option autoImplicit false
open Set

namespace Coelestis.ParticlePhysics

/-- Keep the two skew pairs coupled while varying their signed Schur coefficient. -/
private noncomputable def coupledPfaffian (s : ℝ) : ℝ :=
  su2PfaffianFour (su2FourModeMatrix 1 1 0 0 1 s)

private theorem coupledPfaffian_eq (s : ℝ) : coupledPfaffian s = s - 1 := by
  norm_num [coupledPfaffian, su2PfaffianFour, su2FourModeMatrix]

example : 0 < (-1 : ℝ) * coupledPfaffian ((-1 : ℝ) + 1) * coupledPfaffian (1 + 1) := by
  let p (x : ℝ) := coupledPfaffian (x + 1)
  have hEq : p = id := by funext x; simp [p, coupledPfaffian_eq]
  have h := su2_pfaffian_path_simple_zero_parity (-1) 1 (by norm_num) {0} p
    (by rw [hEq]; exact continuous_id.continuousOn)
    (by intro x hx; have := Finset.mem_singleton.mp hx; subst x; norm_num)
    (by intro x _; simp [hEq])
    (by intro x _; simp [hEq])
  simpa [p] using h

example : 0 < coupledPfaffian ((-2 : ℝ) ^ 2) * coupledPfaffian ((2 : ℝ) ^ 2) := by
  let p (x : ℝ) := coupledPfaffian (x ^ 2)
  have hEq : p = fun x : ℝ => x ^ 2 - 1 := by funext x; simp [p, coupledPfaffian_eq]
  have hInterior (x : ℝ) (hx : x ∈ ({-1, 1} : Finset ℝ)) : x ∈ Ioo (-2 : ℝ) 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num
  have hZeros (x : ℝ) (_ : x ∈ Icc (-2 : ℝ) 2) : p x = 0 ↔ x ∈ ({-1, 1} : Finset ℝ) := by
    rw [hEq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [show x ^ 2 - 1 = (x - 1) * (x - -1) by ring, mul_eq_zero, sub_eq_zero, sub_eq_zero, or_comm]
  have hSimple (x : ℝ) (hx : x ∈ ({-1, 1} : Finset ℝ)) :
      DifferentiableAt ℝ p x ∧ deriv p x ≠ 0 := by
    have hD : HasDerivAt p (2 * x) x := by
      rw [hEq]
      simpa using ((hasDerivAt_id' x).pow 2).sub_const 1
    refine ⟨hD.differentiableAt, ?_⟩
    rw [hD.deriv]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num
  have h := su2_pfaffian_path_simple_zero_parity (-2) 2 (by norm_num) {-1, 1} p
    (by rw [hEq]; fun_prop) hInterior hZeros hSimple
  norm_num [p] at h ⊢
  exact h

end Coelestis.ParticlePhysics
