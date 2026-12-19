import Coelestis.SoftMatter.PhantomNetworkModes

/-! Two junctions joined by two parallel strands have one cycle mode. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

private def testTail : Fin 2 → Fin 2 := fun _ => 0
private def testHead : Fin 2 → Fin 2 := fun _ => 1

private theorem testConnected (j : Fin 2) :
    Relation.EqvGen (TubeStrandAdjacent testTail testHead) 0 j := by
  fin_cases j
  · exact .refl _
  · exact .rel _ _ ⟨0, rfl, rfl⟩

example : Module.finrank ℝ ((Fin 2 → ℝ) ⧸
    (phantomJunctionDifference testTail testHead).range) = 1 := by
  have h := phantomCycleModeCount testTail testHead 0 testConnected
  norm_num at h
  omega

end Coelestis.SoftMatter
