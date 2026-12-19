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
