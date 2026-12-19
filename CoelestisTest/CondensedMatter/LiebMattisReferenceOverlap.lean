import Coelestis.CondensedMatter.LiebMattisReferenceOverlap

set_option autoImplicit false
namespace Coelestis.CondensedMatter

open Matrix
open scoped Matrix

example : (1 : Matrix Unit Unit ℝ) *ᵥ (fun _ => 1) = (1 : ℝ) • (fun _ => 1) := by simp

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
