import Coelestis.SoftMatter.ReptationExitTime

set_option autoImplicit false

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter MeasureTheory
open scoped RealInnerProductSpace

private noncomputable def u (i : ℕ) : ℝ := (1 / 2) * (i : ℝ) * (2 - i)

private theorem testExit : IsTubeExitMean 2 (1 ^ 2 * 1 * (1 : ℝ) / (2 * 1)) u := by
  apply (tubeExitMean_iff 2 (by omega) _ _).mpr
  intro i _
  norm_num [u]

example : u 1 = 1 / 2 := by
  norm_num [u]

example : (∫ ω : Unit, ‖∑ _i : Fin 1, (1 : ℝ)‖ ^ 2 ∂(Measure.dirac ())) /
    (6 * u 1) = 1 / 3 := by
  have h := reptation_exit_diffusivity (μ := Measure.dirac ()) (N := 1)
    (by omega) 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) u testExit
    (fun (_ : Fin 1) (_ : Unit) => (1 : ℝ))
    (by intro i j; simp)
    (by
      intro i j
      have hij : i = j := Subsingleton.elim i j
      simp [hij, real_inner_self_eq_norm_sq])
  norm_num at h ⊢
  exact h.2

end CoelestisTest.SoftMatter
