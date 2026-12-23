import CoelestisStatements.CondensedMatter.LiebMattisReferenceOverlap
import QM.ManyBody.Lattice.Marshall

/-!
# CD-22 · Transfer of a Marshall reference spin to the Heisenberg ground state

For the imported finite connected bipartite spin-half Hamiltonian with
positive edge exchange, the Marshall theorem gives positivity and complex
simplicity of the sector ground state. Passing simplicity to the real
sector makes the reference-overlap argument apply directly to this
Hamiltonian. The input is a Marshall-nonnegative highest-weight
reference with a given Casimir factorization. Identifying this
factorization and the paired reference in the physical sector basis,
and the full energy ordering across spin sectors, remain separate.
-/

set_option autoImplicit false
open Matrix QM.ManyBody QM.ManyBody.Marshall QM.Finite

namespace Coelestis.CondensedMatter

theorem lieb_mattis_marshall_ground_spin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y)
    (r : ℕ) (hr : r ≤ Fintype.card V)
    (Q : Matrix (SpinSector V r) (SpinSector V r) ℝ)
    (w : SpinSector V r → ℝ) (S : ℝ)
    (hQ : Qᵀ = Q) (hcomm : Commute (heisenberg G A J r) Q)
    (F : (SpinSector V r → ℝ) →ₗ[ℝ] (SpinSector V r → ℝ))
    (R : (SpinSector V r → ℝ) →ₗ[ℝ] (SpinSector V r → ℝ))
    (hFactor : ∀ f, Q *ᵥ f = F (R f) + (S * (S + 1)) • f)
    (hRaised : R w = 0)
    (hw : ∀ j, 0 ≤ marshallSign A j * w j)
    (hwpos : ∃ j, 0 < marshallSign A j * w j) :
    let H := heisenberg G A J r
    let E := groundEnergy (complexMatrix H)
    ∃ v : SpinSector V r → ℝ, v ⬝ᵥ v = 1 ∧ H *ᵥ v = E • v ∧
      (∀ j, 0 < marshallSign A j * v j) ∧ Q *ᵥ v = (S * (S + 1)) • v := by
  sorry

end Coelestis.CondensedMatter
