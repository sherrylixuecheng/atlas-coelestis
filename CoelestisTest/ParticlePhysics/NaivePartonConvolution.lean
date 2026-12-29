import Coelestis.ParticlePhysics.NaivePartonConvolution
import Mathlib.Tactic.NormNum

/-! PP-22 · A single-flavour bump density at Bjorken x = 1/2: the hypotheses hold together and
the transverse `(1,1)` component of the limiting hadronic tensor is `F₁ = ρ(1/2)/2 = 1/32`. -/

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics
open Filter
open scoped Topology

private def momentum (t z : ℝ) : Fin 1 ⊕ Fin 3 → ℝ := Sum.elim (fun _ => t) ![0, 0, z]

/-- A continuous density supported in `[1/4, 3/4]` with value `1/16` at `1/2`. -/
private noncomputable def bump (ξ : ℝ) : ℝ := max 0 (1 / 16 - (ξ - 1 / 2) ^ 2)

private theorem bump_support (ξ : ℝ) (hξ : ξ ∉ Set.Icc (1 / 4 : ℝ) (3 / 4)) : bump ξ = 0 := by
  unfold bump
  apply max_eq_left
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hξ
  rcases hξ with h | h <;> nlinarith

example :
    Tendsto (fun ε : ℝ => naivePartonTensor (Finset.univ : Finset Unit) (fun _ => 1)
        (fun _ => bump) (momentum 1 1) (momentum 0 (-1)) ε (.inr 0) (.inr 0))
      (𝓝[>] 0) (𝓝 ((1 / 32 : ℝ) : ℂ)) := by
  have hdot : ∀ t z t' z' : ℝ, disDot (momentum t z) (momentum t' z') = t * t' - z * z' := by
    intro t z t' z'
    norm_num [disDot, momentum, minkowskiMatrix.as_diagonal, Fintype.sum_sum_type,
      Fin.sum_univ_succ, Matrix.diagonal_apply]
    ring
  have h := (naive_parton_hadronic_tensor (Finset.univ : Finset Unit) (fun _ => 1)
    (fun _ => bump) (1 / 4) (3 / 4) (by norm_num)
    (fun _ => by unfold bump; fun_prop) (fun _ => bump_support)
    (momentum 1 1) (momentum 0 (-1)) (by rw [hdot]; norm_num) (by rw [hdot]; norm_num)
    (by rw [hdot]; norm_num) (.inr 0) (.inr 0)).1
  convert h using 3
  simp only [hdot]
  norm_num [transverseDISTensor, hdot, momentum, bump, minkowskiMatrix.as_diagonal,
    Matrix.diagonal_apply]

end CoelestisTest.ParticlePhysics
