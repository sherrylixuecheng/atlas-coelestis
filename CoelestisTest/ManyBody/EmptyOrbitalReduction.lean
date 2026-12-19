import Coelestis.ManyBody.EmptyOrbitalReduction

/-! # A particle in the first mode is unchanged when the empty last mode is removed. -/
namespace CoelestisTest.ManyBody

open Coelestis.ManyBody QM.ManyBody Matrix Finset

private def Ψ : Fock 2 := PiLp.single 2 ({0} : Finset (Fin 2)) (1 : ℂ)

private theorem Ψ_sector : IsNState 1 Ψ := by
  refine ⟨by simp [Ψ, PiLp.norm_single], ?_⟩
  ext s
  simp only [numTotOp, ofLp_toEuclideanCLM, numTot_mulVec, PiLp.smul_apply, smul_eq_mul, Ψ,
    PiLp.single_apply, Nat.cast_one, one_mul]
  by_cases h : s = ({0} : Finset (Fin 2))
  · simp [h]
  · simp [h]

private theorem last_empty : (rdm1 Ψ (Fin.last 1) (Fin.last 1)).re = 0 := by
  rw [rdm1_diag_re]
  apply Finset.sum_eq_zero
  intro s hs
  by_cases h : s = ({0} : Finset (Fin 2))
  · subst s
    simp [Fin.last]
  · simp [Ψ, h]

example : IsNState 1 (omitEmptyLast Ψ) :=
  (empty_last_reduction Ψ_sector last_empty).1

example : omitEmptyLast Ψ ({0} : Finset (Fin 1)) = 1 := by
  change Ψ (({0} : Finset (Fin 1)).map Fin.castSuccEmb) = 1
  simp [Ψ, PiLp.single_apply]

end CoelestisTest.ManyBody
