import Coelestis.CondensedMatter.StonerInstability

/-! # Stoner criterion tests (CD-25)

A quadratic band energy gives a constant unit DOS. With exchange I = 2,
the curvature equals −1/2 and the unpolarized energy is stationary.
-/

namespace Coelestis.CondensedMatter

example :
    deriv (stonerEnergy (fun n => n ^ 2 / 2) 1 2) 0 = 0 ∧
      deriv (deriv (stonerEnergy (fun n => n ^ 2 / 2) 1 2)) 0 = -(1 / 2) := by
  have hband (n : ℝ) : HasDerivAt (fun x => x ^ 2 / 2) n n := by
    have h := ((hasDerivAt_id n).pow 2).div_const 2
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  have hμ : HasDerivAt id (1 / (1 : ℝ)) 1 := by simpa using hasDerivAt_id (1 : ℝ)
  obtain ⟨hstationary, hcurvature, _⟩ := stoner_curvature (I := 2) (g := 1)
    (by norm_num) hband hμ
  exact ⟨hstationary, by rw [hcurvature]; norm_num⟩

end Coelestis.CondensedMatter
