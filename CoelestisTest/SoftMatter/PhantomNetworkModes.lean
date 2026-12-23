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

/-- The complete graph `K₄`: four junctions joined by six strands. -/
private def k4Tail : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
private def k4Head : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

private theorem k4Connected (j : Fin 4) :
    Relation.EqvGen (TubeStrandAdjacent k4Tail k4Head) 0 j := by
  fin_cases j
  · exact .refl _
  · exact .rel _ _ ⟨0, rfl, rfl⟩
  · exact .rel _ _ ⟨1, rfl, rfl⟩
  · exact .rel _ _ ⟨2, rfl, rfl⟩

/-- Known answer: `K₄` has `6 + 1 - 4 = 3` independent cycle modes. -/
example : Module.finrank ℝ ((Fin 6 → ℝ) ⧸
    (phantomJunctionDifference k4Tail k4Head).range) = 3 := by
  have h := phantomCycleModeCount k4Tail k4Head 0 k4Connected
  simp only [Fintype.card_fin] at h
  omega

end Coelestis.SoftMatter
