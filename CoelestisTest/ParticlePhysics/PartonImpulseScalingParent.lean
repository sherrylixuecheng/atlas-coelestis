import Coelestis.ParticlePhysics.PartonImpulseScalingParent

/-! PP-22 · The two exclusive channels count the squared charges of the struck constituents. -/

set_option autoImplicit false
open Filter
open scoped BigOperators Topology

namespace Coelestis.ParticlePhysics

example :
    (∑ i : Bool, (1 : ℝ) * ((∑ s : Fin 2, ∑ t : Fin 2,
      star (partonImpulseTaggedCurrent (fun j : Bool => if j then 2 else 3)
        (fun x => if x = s then 1 else 0) i t) *
      partonImpulseTaggedCurrent (fun j : Bool => if j then 2 else 3)
        (fun x => if x = s then 1 else 0) i t) / 2).re) = 13 := by
  rw [parton_impulse_tagged_spin_response]
  norm_num [partonImpulseSpinResponse, Fin.sum_univ_two, Fintype.sum_bool]


private def momentum (t z : ℝ) : Fin 1 ⊕ Fin 3 → ℝ := Sum.elim (fun _ => t) ![0, 0, z]

private noncomputable def flux (ξ : ℝ) : ℝ := max 0 (1 / 16 - (ξ - 1 / 2) ^ 2)

private noncomputable def vertex (_ : ℝ) (s t : Fin 2) : ℂ := if s = t then 1 else 0

private theorem flux_support (ξ : ℝ) (hξ : ξ ∉ Set.Icc (1 / 4 : ℝ) (3 / 4)) : flux ξ = 0 := by
  unfold flux
  apply max_eq_left
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hξ
  rcases hξ with h | h <;> nlinarith

example :
    Tendsto (partonImpulseHadronicResponse (fun _ : Unit => 1) (fun _ => flux)
      vertex vertex (momentum 1 1) (momentum 0 (-1))) (𝓝[>] 0)
      (𝓝 ((1 / 64 : ℝ) : ℂ)) := by
  have hDot (t z t' z' : ℝ) : disDot (momentum t z) (momentum t' z') = t * t' - z * z' := by
    norm_num [disDot, momentum, minkowskiMatrix.as_diagonal, Fintype.sum_sum_type,
      Fin.sum_univ_succ, Matrix.diagonal_apply] <;> ring
  have hCont (s t : Fin 2) : Continuous (fun ξ => vertex ξ s t) := continuous_const
  have hSpin :
      let x := -disDot (momentum 0 (-1)) (momentum 0 (-1)) /
        (2 * disDot (momentum 1 1) (momentum 0 (-1)))
      partonImpulseSpinResponse (vertex x) (vertex x) =
        2 * spinHalfPartonNumerator (fun k => x * momentum 1 1 k)
          (fun k => x * momentum 1 1 k + momentum 0 (-1) k) (.inr 0) (.inr 0) := by
    dsimp only
    simp only [hDot]
    norm_num [partonImpulseSpinResponse, vertex, spinHalfPartonNumerator, disDot, momentum,
      minkowskiMatrix.as_diagonal, Fintype.sum_sum_type, Fin.sum_univ_succ,
      Fin.sum_univ_two, Matrix.diagonal_apply]
  have h := (parton_impulse_hadronic_scaling (fun _ : Unit => 1) (fun _ => flux)
    vertex vertex (1 / 4) (3 / 4) (fun _ => by unfold flux; fun_prop)
    (fun _ => flux_support) hCont hCont (momentum 1 1) (momentum 0 (-1))
    (by rw [hDot]; norm_num) (by rw [hDot]; norm_num) (by rw [hDot]; norm_num)
    (.inr 0) (.inr 0) hSpin).1
  convert h using 3
  simp only [hDot]
  norm_num [transverseDISTensor, hDot, momentum, flux, minkowskiMatrix.as_diagonal,
    Matrix.diagonal_apply]

end Coelestis.ParticlePhysics
