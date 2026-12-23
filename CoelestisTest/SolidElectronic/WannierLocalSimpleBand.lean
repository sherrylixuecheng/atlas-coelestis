import Coelestis.SolidElectronic.WannierLocalSimpleBand

/-!
# Tests for the BS-10 local analytic eigenvalue branch
-/

set_option autoImplicit false

open Filter Matrix
open scoped Topology ContDiff Matrix

namespace Coelestis.SolidElectronic

private def oneOrbital (z : ℂ) : Matrix (Fin 1) (Fin 1) ℂ :=
  diagonal (fun _ => z)

example : ∃ e : ℂ → ℂ, e 0 = 0 ∧ ContDiffAt ℂ ω e 0 ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), (oneOrbital z - e z • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det = 0) := by
  apply wannier_local_simple_band oneOrbital 0 (fun _ => 0) 0 1 1
  · simp
  · simp
  · simp [oneOrbital]
  · intro j hj
    exact (hj (Subsingleton.elim j 0)).elim
  · intro i j
    rw [Subsingleton.elim j i]
    simp only [oneOrbital, diagonal_apply_eq]
    exact contDiffAt_id

example : (oneOrbital 2).det = (2 : ℂ) := by
  simp [oneOrbital]

/-- A momentum-dependent two-orbital family `H(z) = [[1, z], [z, −1]]`, diagonal with simple
levels `1, −1` at `z₀ = 0`: the local simple-band theorem gives an analytic band through `1`. -/
example : ∃ e : ℂ → ℂ, e 0 = 1 ∧ ContDiffAt ℂ ω e 0 ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), (!![1, z; z, -1] - e z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0) := by
  have h := wannier_local_simple_band (fun z : ℂ => !![1, z; z, -1]) 0 ![1, -1] 0 1 1
    (by simp) (by simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · norm_num)
    (fun i j => by
      fin_cases i <;> fin_cases j <;> simp
      all_goals first | exact contDiffAt_const | exact contDiffAt_id)
  simpa using h

end Coelestis.SolidElectronic
