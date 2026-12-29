import Coelestis.NuclearPhysics.ElasticMassiveSpinor

/-!
# NP-21 · Positive-energy massive spinors

A unit-mass target can be at rest with energy 1 or at nonzero momentum
`(0, 0, 3/4)` with energy `5/4`. Its two spin columns in the latter frame
have squared norm `5/2` and are mutually orthogonal.
-/

set_option autoImplicit false

open Matrix Coelestis.NuclearPhysics
open scoped Matrix Lorentz.Vector

example : ElasticMassiveSpinPair 1 (labTargetMomentum 1)
    (elasticMassiveSpinors 1 (labTargetMomentum 1)) :=
  elastic_massive_spinors_complete 1 (labTargetMomentum 1) (by norm_num)
    (show (0 : ℝ) < 1 by norm_num)
    (by simp only [labTargetMomentum, lab_four_vector_minkowski]; norm_num)

example :
    let p := labFourVector (5 / 4) 0 0 (3 / 4)
    let U := elasticMassiveSpinors 1 p
    Uᴴ * U = ((5 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro p U
  have h := elastic_massive_spinors_complete 1 p (by norm_num)
    (show (0 : ℝ) < 5 / 4 by norm_num)
    (by change ⟪labFourVector (5 / 4) 0 0 (3 / 4), labFourVector (5 / 4) 0 0 (3 / 4)⟫ₘ =
          (1 : ℝ) ^ 2
        rw [lab_four_vector_minkowski]
        norm_num)
  have hNorm : Uᴴ * U = (2 * (5 / 4 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := h.2.1
  convert hNorm using 1 <;> norm_num
