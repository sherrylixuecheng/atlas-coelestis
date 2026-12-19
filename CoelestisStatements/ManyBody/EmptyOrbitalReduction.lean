import QM.ManyBody.RDM
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.NormNum

/-!
# MB-28 · Removing an empty natural orbital

A zero diagonal 1-RDM entry at the last mode implies that all
occupation configurations containing the mode have zero amplitude.
Discarding that mode preserves the norm, particle-number sector and
the full 1-RDM block on the retained orbitals. Consequently a
pure-state representable occupation vector on the rank-deficient
boundary reduces to one fewer mode without changing any nonzero
occupations. This does not classify the interior constraints.
-/
namespace Coelestis.ManyBody

open Matrix QM.ManyBody Finset

/-- Restriction to configurations that omit the last mode. -/
def omitEmptyLast {d : ℕ} (Ψ : Fock (d + 1)) : Fock d :=
  WithLp.toLp 2 (fun s : Finset (Fin d) ↦ Ψ (s.map Fin.castSuccEmb))

/-- Zero occupation removes every configuration containing that orbital. -/
theorem empty_last_amplitude {d : ℕ} {Ψ : Fock (d + 1)}
    (h : (rdm1 Ψ (Fin.last d) (Fin.last d)).re = 0)
    {s : Finset (Fin (d + 1))} (hs : Fin.last d ∈ s) : Ψ s = 0 := by
  sorry

/-- The last zero-occupation mode can be discarded preserving the remaining
one-body density and the particle-number sector. -/
theorem empty_last_reduction {d N : ℕ} {Ψ : Fock (d + 1)}
    (hN : IsNState N Ψ) (h : (rdm1 Ψ (Fin.last d) (Fin.last d)).re = 0) :
    IsNState N (omitEmptyLast Ψ) ∧
      rdm1 (omitEmptyLast Ψ) = (rdm1 Ψ).submatrix Fin.castSucc Fin.castSucc := by
  sorry

end Coelestis.ManyBody
