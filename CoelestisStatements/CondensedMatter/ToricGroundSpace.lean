import QEC.Stabilizer.Codes.Toric.StabilizerCode
import QEC.Stabilizer.Framework.Core.Stabilizer.CodespaceDimension

/-!
# Square-torus stabilizer ground space (CD-25)

Reuse QECLean’s edge-indexed toric code at lattice side L ≥ 2. The positive
quadratic penalty is a sum of squared Pauli-check residuals over all vertices
and faces. Its zero modes are exactly the common +1 eigenspace. QECLean's
two-logical-qubit theorem then gives the four-dimensional zero-energy space.
A change in the normalization of each positive penalty leaves this space intact.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Quantum Quantum.StabilizerGroup Quantum.StabilizerGroup.ToricCodeN
open scoped BigOperators Matrix

/-- Squared Euclidean residual of a Pauli check. -/
noncomputable def toricCheckPenalty {n : ℕ} (g : NQubitPauliGroupElement n)
    (v : NQubitVec n) : ℝ :=
  ∑ b, ‖(g.toMatrix *ᵥ v - v) b‖ ^ 2

/-- Sum of squared check residuals for the positive stabilizer Hamiltonian. -/
noncomputable def toricCheckEnergy (L : ℕ) [Fact (2 ≤ L)] (v : NQubitVec (numQubits L)) : ℝ :=
  ∑ p : Fin L × Fin L,
    (toricCheckPenalty (vertexStab L p.1 p.2) v + toricCheckPenalty (faceStab L p.1 p.2) v)

/-- The toric Pauli matrices associated to all vertices and faces commute. -/
theorem toric_checks_matrix_commute (L : ℕ) [Fact (2 ≤ L)]
    {g h : NQubitPauliGroupElement (numQubits L)} (hg : g ∈ generators L)
    (hh : h ∈ generators L) : Commute g.toMatrix h.toMatrix := by
  sorry

/-- The positive toric check energy is zero exactly on the common +1
codespace, which has complex dimension four. -/
theorem toric_zero_energy_codespace (L : ℕ) [Fact (2 ≤ L)] :
    (∀ v : NQubitVec (numQubits L), 0 ≤ toricCheckEnergy L v ∧
      (toricCheckEnergy L v = 0 ↔ v ∈ codespaceSubmodule (ToricCodeN.stabilizerGroup L))) ∧
    Module.finrank ℂ (codespaceSubmodule (ToricCodeN.stabilizerGroup L)) = 4 := by
  sorry

end Coelestis.CondensedMatter
