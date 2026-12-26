import Coelestis.AMOPhysics.OrbitalDipoleRealization

/-! AM-05 draft tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
open MvPolynomial PhyslibAlpha.Hydrogen
namespace Coelestis.AMOPhysics.Test

private theorem coordinate_harmonic (i : Fin 3) :
    (X i : MvPolynomial (Fin 3) ℝ) ∈ harmonicSubmodule 3 1 := by
  refine Submodule.mem_inf.mpr ⟨(mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X ℝ i),
    LinearMap.mem_ker.mpr ?_⟩
  rw [polyLaplacian_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hki : i = k
  · subst hki
    rw [pderiv_X_self, pderiv_one]
  · rw [pderiv_X_of_ne hki, map_zero]

-- Known answer: x² − r²/3 is harmonic of degree two (a = 1/3 at l = 1, d = 3).
example : (X 0 * X 0 - C (1 / 3) * (rSq 3 * pderiv 0 (X 0)) : MvPolynomial (Fin 3) ℝ) ∈
    harmonicSubmodule 3 2 :=
  dipole_raising_mem_harmonicSubmodule 0 (coordinate_harmonic 0) (1 / 3) (by norm_num)

-- Known answer: x y is already harmonic, so its lower component vanishes.
example : pderiv (0 : Fin 3) (X 1 : MvPolynomial (Fin 3) ℝ) = 0 :=
  pderiv_X_of_ne (by decide)

end Coelestis.AMOPhysics.Test
