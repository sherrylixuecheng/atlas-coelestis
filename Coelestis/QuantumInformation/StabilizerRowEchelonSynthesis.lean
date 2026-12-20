import Coelestis.QuantumInformation.StabilizerDisjointSupportSynthesis

/-!
# QI-125 · Row-echelon support scheduling

A parent-level synthesis theorem for a tableau whose pivot rows have pairwise
separated active supports.  The support separation is stated at the row level,
while each row circuit is required only to stay inside its own active support.
This derives the gate-wise preservation condition used by the finite multi-pivot
assembly.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

/-- Row-echelon support scheduling discharges preservation from pairwise
separation of active row supports. -/
theorem gk_multi_pauli_pivot_exists_of_row_echelon_support
    {m n : ℕ}
    (gens : Fin m → ZMod 4 × (Fin n → Fin 4))
    (pivots : Fin m → Fin n)
    (circuits : Fin m → List (GkGate n))
    (active : Fin m → Finset (Fin n))
    (hnonzero : ∀ i, ∃ j, (gens i).2 j ≠ 0)
    (hpiv : ∀ i, pivots i ∈ active i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (active i) (active j))
    (hstep : ∀ i,
      gkCircuitUpdate (circuits i) (gens i) =
        ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3))
    (hraw : ∀ i j, i ≠ j → gkCircuitUpdate (circuits j) (gens i) = gens i)
    (hsupport : ∀ i g, g ∈ circuits i → gkGateQubits g ⊆ active i)
    (hcost : ∀ i, (circuits i).length ≤ 5 * n) :
    ∃ G : List (GkGate n), G.length ≤ m * (5 * n) ∧
      ∀ i, gkCircuitUpdate G (gens i) =
        ((gens i).1, Function.update (fun _ => (0 : Fin 4)) (pivots i) 3) := by
  apply gk_multi_pauli_pivot_exists_of_disjoint_support gens pivots circuits hnonzero hstep hraw
  · intro i j g hij hg
    have hsub : gkGateQubits g ⊆ active j := hsupport j g hg
    have hnot : pivots i ∉ active j := by
      exact Finset.disjoint_left.mp (hdisj i j hij) (hpiv i)
    exact fun hpg => hnot (hsub hpg)
  · exact hcost

end Coelestis.QuantumInformation
