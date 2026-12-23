import Mathlib

/-!
# CD-22 · Extracting ground spin from a Marshall-signed reference state

In a simple ground sector a commuting total-spin-square operator leaves
the ground ray invariant. A reference eigenstate of spin-square with
the Marshall signs has strictly positive overlap with the sector
ground state, so both have the same spin-square eigenvalue. This step
uses the fixed-sector ground-state simplicity proved by the imported
Marshall theorem. Construction of the full bipartite reference
multiplet and the comparison of sector energies remain to be supplied.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators

namespace Coelestis.CondensedMatter

theorem lieb_mattis_reference_spin {ι : Type*} [Fintype ι]
    (H Q : Matrix ι ι ℝ) (ε v w : ι → ℝ) (E «λ» : ℝ)
    (hQ : Qᵀ = Q) (hcomm : Commute H Q)
    (hground : H *ᵥ v = E • v)
    (hsimple : ∀ u : ι → ℝ, H *ᵥ u = E • u → ∃ k : ℝ, u = k • v)
    (hRef : Q *ᵥ w = «λ» • w) (hε : ∀ i, ε i ^ 2 = 1)
    (hv : ∀ i, 0 < ε i * v i) (hw : ∀ i, 0 ≤ ε i * w i)
    (hnz : ∃ i, 0 < ε i * w i) :
    Q *ᵥ v = «λ» • v := by
  sorry

end Coelestis.CondensedMatter
