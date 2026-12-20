import Coelestis.QuantumInformation.StabilizerPivotColumnElimination

/-!
# QI-125 · Finite pivot-column loop

This is the finite loop used by symplectic Gaussian elimination.  A fixed
source row is added to every target whose pivot-column bit agrees with the
source bit.  The loop records the cleared coordinate and leaves the source
row unchanged at every step.
Human route: Gottesman (1998), https://arxiv.org/abs/quant-ph/9807006.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

/-- A finite list of target rows after clearing one pivot coordinate. -/
def clearPivotColumn {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (T : BinarySymplecticTableau Unit V) (source : V) (coord : V → ZMod 2)
    (hcoord : ∀ a b, coord (a + b) = coord a + coord b)
    (targets : List V) (sourceBit : ZMod 2) : List V :=
  targets.map (fun target =>
    if coord target = sourceBit then T.rowAdd source target else target)

/-- Every row returned by the pivot loop has zero target coordinate when the
source coordinate is one. -/
theorem clearPivotColumn_coord_zero {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V]
    (T : BinarySymplecticTableau Unit V) (source : V) (coord : V → ZMod 2)
    (hcoord : ∀ a b, coord (a + b) = coord a + coord b)
    (hsource : coord source = 1) (targets : List V) :
    ∀ target ∈ clearPivotColumn T source coord hcoord targets 1,
      coord target = 0 := by
  intro target htarget
  simp only [clearPivotColumn, List.mem_map] at htarget
  obtain ⟨u, hu, rfl⟩ := htarget
  by_cases heq : coord u = 1
  · simp [heq]
    apply binary_rowAdd_clears_coordinate T source u coord hcoord
    rw [hsource, heq]
  · simp [heq]
    have hu0 : coord u = 0 := by
      generalize hq : coord u = b
      fin_cases b
      · rfl
      · exact False.elim (heq hq)
    exact hu0


end Coelestis.QuantumInformation
