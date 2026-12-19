import Mathlib

/-!
# Curl of classical Euler and vorticity stretching (FL-07)

At a point in three dimensions, take a classical velocity gradient and
symmetric mixed spatial derivatives of velocity and pressure. Differentiating
the Euler momentum equation gives the supplied gradient equation. Its
antisymmetric part yields the material vorticity stretching equation
Dω/Dt = (∇u)ω for incompressible flow. The theorem works at the level
of differentiable jets. Global existence and vortex-line topology are separate.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Matrix
open scoped BigOperators Matrix

/-- Curl of a vector field from its Cartesian gradient (rows are components). -/
noncomputable def cartesianCurl (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1]

/-- The material curl derivative of an incompressible Euler jet is vorticity stretching. -/
theorem euler_material_curl_stretching
    (u : Fin 3 → ℝ) (A At P : Matrix (Fin 3) (Fin 3) ℝ)
    (H : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hH : ∀ i j k, H i j k = H i k j) (hP : ∀ i j, P i j = P j i)
    (hEuler : ∀ i j, At i j + ∑ k, (A k j * A i k + u k * H i k j) = -(P i j))
    (hDiv : A.trace = 0) :
    cartesianCurl (At + Matrix.of (fun i j => ∑ k, u k * H i j k)) =
      A.mulVec (cartesianCurl A) := by
  have hGradient : At + Matrix.of (fun i j => ∑ k, u k * H i j k) = -(A * A) - P := by
    ext i j
    have he := hEuler i j
    rw [Finset.sum_add_distrib] at he
    have hConvection : (∑ k, u k * H i k j) = ∑ k, u k * H i j k :=
      Finset.sum_congr rfl (fun k _ => by rw [hH i k j])
    have hProduct : (∑ k, A k j * A i k) = (A * A) i j := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    simp only [hConvection, hProduct] at he
    change At i j + (∑ k, u k * H i j k) = -((A * A) i j) - P i j
    linarith
  have hCurl : cartesianCurl (-(A * A) - P) =
      A.mulVec (cartesianCurl A) - A.trace • cartesianCurl A := by
    have hp01 := hP 0 1
    have hp02 := hP 0 2
    have hp12 := hP 1 2
    have hIndices : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    funext i
    rcases hIndices i with rfl | rfl | rfl <;>
      simp only [cartesianCurl, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.trace,
        Matrix.diag_apply, Fin.sum_univ_three, Matrix.sub_apply, Matrix.neg_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · linear_combination hp12
    · linear_combination -hp02
    · linear_combination hp01
  rw [hGradient, hCurl, hDiv, zero_smul, sub_zero]

end Coelestis.ContinuumMechanics
