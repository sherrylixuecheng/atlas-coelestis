import Coelestis.CriticalPhenomena.LeeYangTree

/-! Witnesses and known answers. -/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example : LeeYangTree.vertex.partition (-1) = 0 := by
  simp [LeeYangTree.partition, LeeYangTree.ends]

example (z : ℂ) :
    (LeeYangTree.join ⟨0, by simp⟩ .vertex .vertex).partition z = 1 + z^2 := by
  simp [LeeYangTree.partition, LeeYangTree.ends, pow_two]

end Coelestis.CriticalPhenomena

namespace LYTest
open Coelestis.CriticalPhenomena

-- ω = -1/2 + (√3/2) i is a root of 1 + z + z².
private noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private theorem ω_root : (1 : ℂ) + ω + ω ^ 2 = 0 := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  apply Complex.ext <;> simp [ω, pow_two] <;> nlinarith

-- Two-leaf tree with bond 1/2: same partition function, root ω, |ω| = 1.
example : (LeeYangTree.join ⟨1 / 2, by norm_num⟩ .vertex .vertex).partition ω = 0 ∧ ‖ω‖ = 1 := by
  have hZero : (LeeYangTree.join ⟨1 / 2, by norm_num⟩ .vertex .vertex).partition ω = 0 := by
    simp only [LeeYangTree.partition, LeeYangTree.ends]
    rw [← ω_root]; push_cast; ring
  exact ⟨hZero, LeeYangTree.circle _ hZero⟩

end LYTest
