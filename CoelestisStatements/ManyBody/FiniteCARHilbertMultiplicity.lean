import CoelestisStatements.ManyBody.FiniteCARMajoranaUniversal
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# MB-02 · Multiplicity decomposition for finite-mode CAR on Hilbert space

For any complex Hilbert space carrying a finite family of Majorana generators,
assume the generators are bounded and self-adjoint, square to the identity,
and anticommute at distinct labels. There is a closed multiplicity space and
a unitary to the finite Hilbert sum of its copies indexed by occupation bits.
The generators act by the canonical Jordan–Wigner matrices on these indices.

The representation of the full matrix algebra sends the diagonal matrix
units to orthogonal projections summing to the identity. Off-diagonal matrix
units identify their ranges isometrically with a single projection range.

Catalogue id MB-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ManyBody

open Fermionic

/-- A finite-mode CAR family acts by Jordan–Wigner matrices with Hilbert multiplicity. -/
theorem finite_car_hilbert_multiplicity {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : MajoranaIndex n → (H →L[ℂ] H)) (hStar : ∀ a, star (c a) = c a)
    (hSquare : ∀ a, c a * c a = 1)
    (hAnti : ∀ a b, a ≠ b → c a * c b = -(c b * c a)) :
    ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧
      ∃ U : H ≃ₗᵢ[ℂ] PiLp 2 (fun _ : FockIndex n => K),
        ∀ a x i, U (c a x) i = ∑ j, majorana a i j • U x j := by
  sorry

end Coelestis.ManyBody
