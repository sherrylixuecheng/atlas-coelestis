import Coelestis.QuantumInformation.SchumacherIntegerRegister

/-! # QI-29 · Unused register states and unsupported source states -/

open Matrix
open scoped Matrix
namespace Coelestis.QuantumInformation

private noncomputable def singletonCode : SchumacherCode Unit Unit Unit Unit :=
  ⟨fun _ => 1, fun _ => 1, by simp, by simp⟩

example : ∃ D : SchumacherCode Unit (Fin 1 → Bool) Unit ((Unit ⊕ Fin 1) × Unit),
    ∀ ρ, D.fidelity ρ = singletonCode.fidelity ρ := by
  exact schumacher_embed_qubits singletonCode () 1 (by simp)

example : ∃ D : SchumacherCode (Unit ⊕ Unit) Unit ((Unit ⊕ Unit) × Unit) Unit,
    ∀ ρ, D.fidelity (schumacherZeroExtend ρ) = singletonCode.fidelity ρ :=
  schumacher_extend_zero_source singletonCode ()

example (i : (PMF.pure (0 : Fin 2)).support) :
    0 < (schumacherSupportPMF (PMF.pure (0 : Fin 2)) i).toReal :=
  schumacher_support_strictly_positive _ _

end Coelestis.QuantumInformation
