import Coelestis.ContinuumMechanics.CauchyTetrahedronIntegralBalance

/-!
# FL-04 · Integral balance and a reflected inclined face

The unloaded body satisfies both integral hypotheses and has a unique symmetric
stress. The inclined face chart at the two non-origin parameter vertices reaches
the second and third physical intercepts, including in a reflected tetrahedron.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Coelestis.ContinuumMechanics

example : ∃! σ : Matrix (Fin 3) (Fin 3) ℝ,
    σ.transpose = σ ∧ ∀ n : Fin 3 → ℝ, (∑ i, n i ^ 2) = 1 → σ.mulVec n = 0 := by
  exact cauchy_stress_of_tetrahedron_integrals 0 (fun _ _ => 0)
    (fun _ => continuous_const) continuousOn_const (fun _ => 0) 0
    (fun _ _ _ => Eventually.of_forall fun _ =>
      ⟨integrable_zero _ _ _, fun _ _ => by simp⟩)
    (fun _ _ _ => Eventually.of_forall fun _ => by simp [cauchyTetraSurfaceForce])
    (Measure.dirac ()) (fun i _ => cauchyAxis i) (fun i _ => -cauchyAxis i)
    (fun _ => continuous_const) (fun _ => continuous_const)
    (fun _ => by simp) (fun _ => by simp) (fun _ => 0) 0
    (Eventually.of_forall fun _ => by simp)
    (Eventually.of_forall fun _ => by simp [cross_apply])

example :
    cauchyTetraFaceChart ![-2 / 3, 2 / 3, 1 / 3] none ![1, 0] =
      cauchyTetraIntercept ![-2 / 3, 2 / 3, 1 / 3] 1 1 ∧
    cauchyTetraFaceChart ![-2 / 3, 2 / 3, 1 / 3] none ![0, 1] =
      cauchyTetraIntercept ![-2 / 3, 2 / 3, 1 / 3] 1 2 := by
  simp [cauchyTetraFaceChart]

end Coelestis.ContinuumMechanics
