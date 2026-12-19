import Coelestis.Plasma.WoltjerSpectral

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.Plasma

private def inverseCurl (i : Fin 2) : ℝ := if i = 0 then 2 else -1
private def modeAmplitude (i : Fin 2) : ℝ := if i = 0 then 2 else 0

example : ∃ x : Fin 2 → ℝ,
    (∑ i, inverseCurl i * x i ^ 2) = 8 ∧ (∑ i, x i ^ 2) = 8 / 2 := by
  exact woltjer_finite_attains inverseCurl 2 8 (by norm_num) (by norm_num) 0 rfl

example : (∑ i, inverseCurl i * modeAmplitude i ^ 2) = 8 := by
  norm_num [Fin.sum_univ_two, inverseCurl, modeAmplitude]

end Coelestis.Plasma
