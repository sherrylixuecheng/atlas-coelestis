import Coelestis.CondensedMatter.ToricGroundSpace

/-! # Small torus ground-space tests (CD-26) -/

open Quantum Quantum.StabilizerGroup Quantum.StabilizerGroup.ToricCodeN

namespace Coelestis.CondensedMatter

local instance : Fact (2 ≤ (2 : ℕ)) := ⟨le_rfl⟩

example : Module.finrank ℂ (codespaceSubmodule (ToricCodeN.stabilizerGroup 2)) = 4 :=
  (toric_zero_energy_codespace 2).2

example : toricCheckEnergy 2 0 = 0 := by
  simp [toricCheckEnergy, toricCheckPenalty]

end Coelestis.CondensedMatter
