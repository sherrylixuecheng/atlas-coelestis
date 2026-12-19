import Coelestis.QuantumFieldTheory.ScalarFieldFiniteModes
import Mathlib.Tactic.NormNum

/-! One occupied mode label gives a nonzero phase-space pairing. -/

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory
open BosonicLean.Fock

example :
    ⁅scalarFieldModes ({()} : Finset Unit) (fun _ => 1),
      scalarFieldModes ({()} : Finset Unit) (fun _ => Complex.I)⁆ =
      (-2 * Complex.I) • (1 : Module.End ℂ (FormalFock Unit ℂ)) := by
  rw [scalarFieldModes_commutator]
  simp
  rw [← neg_smul]
  congr 1
  ring

end CoelestisTest.QuantumFieldTheory
