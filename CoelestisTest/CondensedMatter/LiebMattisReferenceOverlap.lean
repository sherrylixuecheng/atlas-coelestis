import Coelestis.CondensedMatter.LiebMattisReferenceOverlap

set_option autoImplicit false
namespace Coelestis.CondensedMatter

open Matrix
open scoped Matrix

example : (1 : Matrix Unit Unit ℝ) *ᵥ (fun _ => 1) = (1 : ℝ) • (fun _ => 1) := by
  apply lieb_mattis_reference_spin (0 : Matrix Unit Unit ℝ) 1 (fun _ => 1)
    (fun _ => 1) (fun _ => 1) 0 1
  · simp
  · simp
  · simp
  · intro u _
    exact ⟨u (), by funext i; cases i; simp⟩
  · simp
  · simp
  · simp
  · simp
  · exact ⟨(), by norm_num⟩

end Coelestis.CondensedMatter

open Coelestis.CondensedMatter Matrix
open scoped Matrix

-- Reference overlap: antiferromagnetic dimer H = σˣ, Marshall signs (1, -1),
-- ground state v = (1, -1) at E = -1; Q = [[1,-1],[-1,1]] with reference w = (3, -3), λ = 2.
example : !![(1 : ℝ), -1; -1, 1] *ᵥ ![1, -1] = (2 : ℝ) • ![1, -1] := by
  apply lieb_mattis_reference_spin !![(0 : ℝ), 1; 1, 0] !![(1 : ℝ), -1; -1, 1]
    ![1, -1] ![1, -1] ![3, -3] (-1) 2
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · show _ * _ = _ * _
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro u hu
    refine ⟨u 0, ?_⟩
    have h0 := congrFun hu 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    ext i; fin_cases i <;> simp <;> linarith
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · exact ⟨0, by norm_num⟩
