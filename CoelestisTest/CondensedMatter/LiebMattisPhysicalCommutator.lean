import Coelestis.CondensedMatter.LiebMattisPhysicalCommutator

set_option autoImplicit false
open QM.ManyBody Matrix

namespace Coelestis.CondensedMatter

private def oneDown : SpinSector (Fin 1) 1 := ⟨{0}, by simp⟩
private def noneDown : SpinSector (Fin 1) 0 := ⟨∅, by simp⟩

example : (liebMattisRaise 0) noneDown oneDown = 1 := by
  simp [liebMattisRaise, noneDown]

example :
    (liebMattisRaise (V := Fin 1) 1 * (liebMattisRaise 1)ᵀ -
      (liebMattisRaise 0)ᵀ * liebMattisRaise 0 :
        Matrix (SpinSector (Fin 1) 1) (SpinSector (Fin 1) 1) ℝ) oneDown oneDown = -1 := by
  rw [lieb_mattis_physical_ladder_commutator 0]
  norm_num [Matrix.smul_apply]

private def threeSiteDown : SpinSector (Fin 3) 1 := ⟨{0}, by simp⟩

example :
    (liebMattisRaise (V := Fin 3) 1)ᵀ *ᵥ (fun _ : SpinSector (Fin 3) 1 => 1) ≠ 0 := by
  apply (lieb_mattis_physical_descent (⊥ : SimpleGraph (Fin 3)) ∅ (fun _ _ => 0)
    0 (fun _ => 1) 0 ?_ (by decide) ?_).1
  · intro hz
    have h : (1 : ℝ) = 0 := congrFun hz threeSiteDown
    norm_num at h
  · ext i
    simp [heisenberg, Matrix.mulVec, dotProduct]

end Coelestis.CondensedMatter
