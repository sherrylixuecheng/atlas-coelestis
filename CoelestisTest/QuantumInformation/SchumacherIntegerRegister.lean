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

/-- The identity code on a qubit. -/
private noncomputable def qubitCode : SchumacherCode (Fin 2) (Fin 2) Unit Unit :=
  ⟨fun _ => 1, fun _ => 1, by simp, by simp⟩

/-- Known answer: the identity qubit code has fidelity `|tr ρ|² = 1` on `diag(1/3, 2/3)`. -/
example : qubitCode.fidelity (Matrix.diagonal ![(1 / 3 : ℂ), 2 / 3]) = 1 := by
  simp [qubitCode, SchumacherCode.fidelity, Matrix.trace_diagonal, Fin.sum_univ_two]
  norm_num

/-- A two-dimensional register embeds into three qubits (`2 ≤ 2³`) without changing fidelity. -/
example : ∃ D : SchumacherCode (Fin 2) (Fin 3 → Bool) Unit
      ((Unit ⊕ Fin (2 ^ 3 - Fintype.card (Fin 2))) × Unit),
    ∀ ρ, D.fidelity ρ = qubitCode.fidelity ρ :=
  schumacher_embed_qubits qubitCode 0 3 (by simp)

/-- A qubit source padded by three unsupported states keeps the same fidelity. -/
example : ∃ D : SchumacherCode (Fin 2 ⊕ Fin 3) (Fin 2) ((Unit ⊕ Fin 3) × Unit) Unit,
    ∀ ρ, D.fidelity (schumacherZeroExtend ρ) = qubitCode.fidelity ρ :=
  schumacher_extend_zero_source qubitCode 1

end Coelestis.QuantumInformation
