import Coelestis.MaterialsResponse.BlochWallSecondVariation

/-!
# MR-22 · Nonzero Dirichlet perturbation of the unit wall

The perturbation x(1−x) vanishes at 0 and 1 and is nonzero at one half.
The theorem yields vanishing first derivative and positive second
derivative of its actual energy. The translation velocity is one at
the center of the unit wall.
-/

set_option autoImplicit false
open Set

namespace Coelestis.MaterialsResponse

private noncomputable def unitWall (x : ℝ) : ℝ := 2 * Real.arctan (Real.exp x)

private def samplePerturb (x : ℝ) : ℝ := x * (1 - x)

private lemma samplePerturb_deriv (x : ℝ) :
    HasDerivAt samplePerturb (1 - 2 * x) x := by
  change HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * x) x
  exact ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub
    (hasDerivAt_id x))).congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)

example :
    let E := fun t : ℝ => ∫ x in (0 : ℝ)..1,
      (deriv unitWall x + t * (1 - 2 * x)) ^ 2 + Real.sin (unitWall x + t * samplePerturb x) ^ 2
    HasDerivAt E 0 0 ∧ 0 < deriv (deriv E) 0 := by
  have hmatch : unitWall = fun x => 2 * Real.arctan (Real.exp ((1 : ℝ) / 1 * (x - 0))) := by
    funext x
    simp [unitWall]
  have hw : Continuous (fun x : ℝ => 1 - 2 * x) := by fun_prop
  have h := blochWall_dirichlet_second_variation unitWall samplePerturb
    (fun x => 1 - 2 * x) 1 1 0 0 1 one_pos one_pos zero_lt_one
    hmatch samplePerturb_deriv hw (by norm_num [samplePerturb]) (by norm_num [samplePerturb])
  have hp : ∃ x ∈ Icc (0 : ℝ) 1, samplePerturb x ≠ 0 := by
    refine ⟨1 / 2, ?_, ?_⟩
    · constructor <;> norm_num
    · norm_num [samplePerturb]
  have hf := h.1
  have hs := h.2.1.deriv
  have hpos := h.2.2 hp
  dsimp only at hf hs hpos ⊢
  simp only [one_pow, one_mul] at hf hs hpos
  exact ⟨hf, hs.symm ▸ hpos⟩

example : deriv unitWall 0 = 1 := by
  have h := (blochWall_minimizer 1 1 one_pos one_pos).2.2.1 0
  change deriv (fun x : ℝ => 2 * Real.arctan (Real.exp x)) 0 = 1
  have hd := h.deriv
  simp only [div_self one_ne_zero, one_mul, Real.exp_zero, Real.arctan_one] at hd
  rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two] at hd
  exact hd

end Coelestis.MaterialsResponse
