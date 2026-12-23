import Coelestis.ParticlePhysics.PP24SpinHalfScaling

set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction Lorentz.Vector minkowskiMatrix
namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics
open Coelestis.QuantumFieldTheory

private def beam (t z : ℝ) : Fin 1 ⊕ Fin 3 → ℝ := Sum.elim (fun _ => t) ![0, 0, z]

/-- The registered child has a simultaneous trace and shell-convolution witness.
The zero density keeps the matching premise exact while the null beams witness all
kinematic inequalities and the shell condition. -/
example :
    Matrix.trace (partonSlash (0 : Lorentz.Vector) * partonSlash 0 *
      partonSlash 0 * partonSlash 0) = 0 ∧
    (∃ (g : ℝ →ᵇ ℝ),
      Tendsto (fun ε : ℝ => ∫ ξ,
        scalarPropagatorJump ((2 * disDot (beam 1 1) (beam 0 (-1))) *
          (ξ - (1 / 2))) ε * (g ξ : ℂ))
        (𝓝[>] 0) (𝓝 (0 : ℂ))) ∧ ((1 / 2 : ℝ) * 0 = 2 * (1 / 2 : ℝ) * (0 / 2)) := by
  have h := pp24_spin_half_trace_convolution_scaling
    (0 : Lorentz.Vector) 0 0 0 (beam 1 1) (beam 0 (-1)) (1 / 2)
    (fun _ => 0) (Sum.inl 0 : Fin 1 ⊕ Fin 3) (Sum.inl 0 : Fin 1 ⊕ Fin 3)
    (BoundedContinuousFunction.const ℝ (0 : ℝ))
    (by norm_num [disDot, beam, minkowskiMatrix.as_diagonal, Fintype.sum_sum_type,
      Fin.sum_univ_succ, Matrix.diagonal_apply])
    (by norm_num [disDot, beam, minkowskiMatrix.as_diagonal, Fintype.sum_sum_type,
      Fin.sum_univ_succ, Matrix.diagonal_apply])
    (by norm_num [disDot, beam, minkowskiMatrix.as_diagonal, Fintype.sum_sum_type,
      Fin.sum_univ_succ, Matrix.diagonal_apply])
    (by norm_num [disDot, beam, minkowskiMatrix.as_diagonal, Fintype.sum_sum_type,
      Fin.sum_univ_succ, Matrix.diagonal_apply])
    (by norm_num [spinHalfPartonNumerator])
  refine ⟨?_, ⟨⟨BoundedContinuousFunction.const ℝ (0 : ℝ), ?_⟩, ?_⟩⟩
  · simpa using h.1
  · simpa using h.2.1
  · simpa using h.2.2

end CoelestisTest.ParticlePhysics
