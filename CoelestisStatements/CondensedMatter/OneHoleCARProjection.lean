import CoelestisStatements.CondensedMatter.OneHoleFockSign
import QM.ManyBody.Wavefunction.SlaterCondon

/-!
# CD-78 · Compression of a single CAR hopping term to one-hole states (part of CD-11)

Use the finite CAR matrices of lean_dft. A map from ordered spin orbitals
to sites has all orbitals of an earlier site before those of a later site.
The one-hole projection keeps the occupation sets with exactly one electron
at each site other than the hole. An off-site term vanishes under projection
unless it removes an occupied orbital and inserts into the hole. In that
case its image is another one-hole configuration and the alternating hole
gauge gives coefficient -1. The theorem treats individual off-site terms.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open QM.ManyBody

variable {sites modes : ℕ}

/-- No double occupancy, with exactly one empty site. -/
def OneHoleCAROccupation (site : Fin modes → Fin sites) (hole : Fin sites)
    (s : Finset (Fin modes)) : Prop :=
  Set.InjOn site (s : Set (Fin modes)) ∧ s.image site = Finset.univ.erase hole

/-- Orthogonal occupation-basis projection to the no-double-occupancy
sector with one hole. -/
noncomputable def oneHoleCARProjector (site : Fin modes → Fin sites) : FockOp modes := by
  classical
  exact Matrix.diagonal (fun s => if ∃ hole, OneHoleCAROccupation site hole s then 1 else 0)

/-- Removing an occupied electron and creating one at the hole exchanges
the occupied site and the hole, without creating double occupancy. -/
theorem oneHoleCAR_move_occupation (site : Fin modes → Fin sites) (hole : Fin sites)
    (s : Finset (Fin modes)) (p q : Fin modes) (hs : OneHoleCAROccupation site hole s)
    (hq : q ∈ s) (hp : site p = hole) :
    OneHoleCAROccupation site (site q) (insert p (s.erase q)) := by
  sorry

/-- The exact projected off-site CAR hopping entry in the alternating hole
gauge. In the surviving case the target has hole at the source site, so
the two phase factors are those of the target and source basis states. -/
theorem oneHoleCAR_projected_hop_entry (site : Fin modes → Fin sites)
    (horder : ∀ a b, site a < site b → a < b) (hole : Fin sites)
    (s t : Finset (Fin modes)) (p q : Fin modes) (hs : OneHoleCAROccupation site hole s)
    (hoff : site p ≠ site q) :
    ((-1 : ℂ) ^ (site q).val * (-1 : ℂ) ^ hole.val) *
      (oneHoleCARProjector site * (cre p * ann q) * oneHoleCARProjector site) t s =
        if q ∈ s ∧ site p = hole ∧ t = insert p (s.erase q) then -1 else 0 := by
  sorry

end Coelestis.CondensedMatter
