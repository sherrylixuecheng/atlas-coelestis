import QM.ManyBody.Response.RingRiccati
import Mathlib.Tactic.Ring

/-!
# ES-13 · Negative-frequency partners in the real Casida block model

The real RPA block matrix anticommutes with exchange of excitation and
de-excitation amplitudes. The exchange is an involution and maps every
positive-frequency eigenvector to a nonzero negative-frequency partner.
No additional positivity or diagonalizability assumption is needed
for this symmetry alone.
-/
namespace Coelestis.ExcitedStates

open Matrix QM.ManyBody

/-- Exchange the forward and backward blocks of a response vector. -/
def casidaExchange {m : Type*} (v : m ⊕ m → ℝ) : m ⊕ m → ℝ :=
  fun i ↦ v i.swap

/-- Block exchange pairs frequencies of opposite sign. -/
theorem casida_negative_partner {m : Type*} [Fintype m] (A B : Matrix m m ℝ)
    {v : m ⊕ m → ℝ} {ω : ℝ} (hv : v ≠ 0) (hMode : rpaMatrix A B *ᵥ v = ω • v) :
    casidaExchange v ≠ 0 ∧ rpaMatrix A B *ᵥ casidaExchange v = (-ω) • casidaExchange v ∧
      casidaExchange (casidaExchange v) = v := by
  have hInvol : casidaExchange (casidaExchange v) = v := by
    funext i
    cases i <;> rfl
  refine ⟨?_, ?_, hInvol⟩
  · intro hz
    exact hv (by rw [← hInvol, hz]; rfl)
  have hSwap : rpaMatrix A B *ᵥ casidaExchange v = -casidaExchange (rpaMatrix A B *ᵥ v) := by
    funext i
    cases i <;>
      simp [rpaMatrix, casidaExchange, mulVec, dotProduct, Fintype.sum_sum_type,
        Finset.sum_neg_distrib, neg_mul]
  rw [hSwap, hMode]
  funext i
  simp [casidaExchange, neg_mul]

end Coelestis.ExcitedStates
