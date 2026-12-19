import Coelestis.Elasticity.KelvinSphericalResultant

set_option autoImplicit false

namespace Coelestis.Elasticity

open Matrix

private noncomputable def directionalAverage : ((Fin 3 → ℝ) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (f ![1, 0, 0] + f ![0, 1, 0] + f ![0, 0, 1]) / 3
  map_add' f g := by simp only [Pi.add_apply]; ring
  map_smul' c f := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

example :
    let F : Fin 3 → ℝ := ![1, 0, 0]
    let den := 16 * Real.pi
    let normalGrad (n : Fin 3 → ℝ) (i : Fin 3) :=
      (-(3 * F i) - (n ⬝ᵥ F) * n i) / den
    let transposeGrad (n : Fin 3 → ℝ) (i : Fin 3) :=
      (F i - 5 * (n ⬝ᵥ F) * n i) / den
    ∀ i, 4 * Real.pi * directionalAverage (fun n => normalGrad n i + transposeGrad n i) =
      -F i := by
  dsimp only
  have h := kelvin_spherical_resultant (mu := 1) (lam := 0) (nu := 0) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ![1, 0, 0] directionalAverage
    (by norm_num [directionalAverage])
    (by
      intro i
      fin_cases i <;> norm_num [directionalAverage, dotProduct, Fin.sum_univ_succ])
    (fun n i => (-(3 * (![1, 0, 0] : Fin 3 → ℝ) i) - (n ⬝ᵥ ![1, 0, 0]) * n i) /
      (16 * Real.pi))
    (fun n i => ((![1, 0, 0] : Fin 3 → ℝ) i - 5 * (n ⬝ᵥ ![1, 0, 0]) * n i) /
      (16 * Real.pi))
    (fun n => (-2 * (n ⬝ᵥ ![1, 0, 0])) / (16 * Real.pi))
    (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
  simpa using h

end Coelestis.Elasticity
