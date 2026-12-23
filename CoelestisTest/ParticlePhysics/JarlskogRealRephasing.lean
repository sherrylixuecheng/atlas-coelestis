import Coelestis.ParticlePhysics.JarlskogRealRephasing

/-!
# Tests for the PP-06 supplement · Jarlskog invariant of a matrix real up to rephasing

1. **The hypotheses can hold together**: the identity CKM matrix has real entries and is
   equivalent to itself, so `jarlskogℂCKM_im_eq_zero_of_equiv` applies; it is also of the form
   `rephase 0 0 O` with `O = 1`.
2. **Known answers**: a rephased real matrix with nonzero phases keeps the quartet value of `O`
   (`O` with `O_us = 2`, `O_cb = 3`, `O_ub = 5`, `O_cs = 7` gives `210`); the matrix with
   `V_us = V_cb = V_cs = 1`, `V_ub = i` has quartet `−i`, so its imaginary part `−1` is nonzero and
   the vanishing theorem is not trivially true.
-/

namespace Coelestis.ParticlePhysics.JarlskogTest

open Coelestis.ParticlePhysics Complex ComplexConjugate CKMMatrix

/-- The identity CKM matrix (no mixing). -/
private noncomputable def V₁ : CKMMatrix := (1 : Matrix.unitaryGroup (Fin 3) ℂ)

/-- Non-vacuity (equivalence-class form): the identity CKM matrix. -/
example : (Invariant.jarlskogℂCKM V₁).im = 0 :=
  jarlskogℂCKM_im_eq_zero_of_equiv V₁ V₁ (Setoid.refl _) (fun i j => by
    change ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j).im = 0
    by_cases h : i = j <;> simp [Matrix.one_apply, h])

/-- Non-vacuity (entrywise form): the identity CKM matrix is `rephase 0 0 1`. -/
example : (Invariant.jarlskogℂCKM V₁).im = 0 :=
  jarlskogℂCKM_im_eq_zero_of_eq V₁ 0 0 1 (by
    ext i j
    simp only [rephase, Matrix.of_apply, Pi.zero_apply, sub_zero, ofReal_zero, mul_zero,
      exp_zero, one_mul, Matrix.map_apply]
    change (1 : Matrix (Fin 3) (Fin 3) ℂ) i j = _
    by_cases h : i = j <;> simp [Matrix.one_apply, h])

/-- A real matrix with `O_us = 2`, `O_cb = 3`, `O_ub = 5`, `O_cs = 7`. -/
private def O : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, 5; 1, 7, 3; 1, 1, 1]

/-- Known answer: after rephasing with arbitrary phases the quartet is still `2·3·5·7 = 210`. -/
example : jarlskogQuartet (rephase ![1, 2, 3] ![4, 5, 6] (O.map ((↑) : ℝ → ℂ))) = 210 := by
  rw [jarlskogQuartet_rephase]
  simp [jarlskogQuartet, O, map_ofNat]
  norm_num

/-- A matrix with a genuine phase: `V_ub = i`. -/
private def Vcp : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, I; 0, 1, 1; 0, 0, 1]

/-- Known answer: its quartet is `−i`, with imaginary part `−1 ≠ 0`. -/
example : jarlskogQuartet Vcp = -I ∧ (jarlskogQuartet Vcp).im ≠ 0 := by
  have h : jarlskogQuartet Vcp = -I := by simp [jarlskogQuartet, Vcp]
  exact ⟨h, by rw [h]; simp⟩

end Coelestis.ParticlePhysics.JarlskogTest
