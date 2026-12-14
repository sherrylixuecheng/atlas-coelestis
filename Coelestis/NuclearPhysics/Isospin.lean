import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases

/-!
# NP-03 · Isospin SU(2) of the nucleon doublet (proof)

Proofs of the statements in `CoelestisStatements/NuclearPhysics/Isospin.lean`, under the same
names. Catalogue id NP-03.

**Proof sketch.** Every identity about the generators is an identity between explicit `2 × 2`
complex matrices: split the indices with `fin_cases`, expand the sum over `k` into three terms and
compare entries using `I² = -1`. The eigenvector and charge statements are explicit
matrix-vector products. For the conjugated generators `U Tᵢ U†`, unitarity `U† U = 1` gives
`(U Tᵢ U†)(U Tⱼ U†) = U Tᵢ Tⱼ U†`, so the commutator of the conjugates is the conjugate of the
commutator, and conjugation is linear.
-/

namespace Coelestis.NuclearPhysics

open Matrix Complex

/-- The Pauli matrices `σ₁, σ₂, σ₃`, indexed by `0, 1, 2`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -I; I, 0]
  | 2 => !![1, 0; 0, -1]

/-- The isospin generators `Tᵢ = σᵢ / 2` on the nucleon doublet `ℂ²`. -/
noncomputable def isospinOp (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • pauli i

/-- The Levi-Civita symbol `εᵢⱼₖ` on `Fin 3`, as `(j - i)(k - i)(k - j) / 2`: `ε₀₁₂ = 1`,
antisymmetric in every pair of indices, zero when two indices agree. -/
def isospinEpsilon (i j k : Fin 3) : ℂ :=
  (((j : ℤ) - i) * ((k : ℤ) - i) * ((k : ℤ) - j) / 2 : ℤ)

/-- The proton, the first basis vector `(1, 0)` of the doublet. -/
def protonState : Fin 2 → ℂ := ![1, 0]

/-- The neutron, the second basis vector `(0, 1)` of the doublet. -/
def neutronState : Fin 2 → ℂ := ![0, 1]

/-- The charge operator `Q = T₃ + B/2` of the doublet with baryon number `B`, in units of the
elementary charge. -/
noncomputable def nucleonCharge (B : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := isospinOp 2 + (B / 2) • 1

/-- **Isospin algebra.** `[Tᵢ, Tⱼ] = i Σₖ εᵢⱼₖ Tₖ`. -/
theorem isospin_commutator (i j : Fin 3) :
    isospinOp i * isospinOp j - isospinOp j * isospinOp i =
      I • ∑ k, isospinEpsilon i j k • isospinOp k := by
  fin_cases i <;> fin_cases j <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [isospinOp, pauli, isospinEpsilon, Fin.sum_univ_three] <;> ring_nf <;> simp [I_sq] <;>
    ring_nf

/-- **Isospin Casimir.** `T² = T₁² + T₂² + T₃² = ¾ · 1` on the doublet. -/
theorem isospin_casimir :
    ∑ i, isospinOp i * isospinOp i = (3 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [isospinOp, pauli, Fin.sum_univ_three] <;> norm_num

/-- **Proton.** `(1, 0)` is the `T₃ = +½` state. -/
theorem isospinOp_two_proton : isospinOp 2 *ᵥ protonState = (1 / 2 : ℂ) • protonState := by
  ext a; fin_cases a <;> simp [isospinOp, pauli, protonState, Matrix.mulVec, dotProduct]

/-- **Neutron.** `(0, 1)` is the `T₃ = -½` state. -/
theorem isospinOp_two_neutron : isospinOp 2 *ᵥ neutronState = (-1 / 2 : ℂ) • neutronState := by
  ext a; fin_cases a <;> simp [isospinOp, pauli, neutronState, Matrix.mulVec, dotProduct]
  ring

/-- **Nucleon charges.** With baryon number `B = 1`, `Q = T₃ + B/2` gives the proton charge `1`
and the neutron charge `0`. -/
theorem nucleonCharge_proton_neutron (B : ℂ) (hB : B = 1) :
    nucleonCharge B *ᵥ protonState = (1 : ℂ) • protonState ∧
      nucleonCharge B *ᵥ neutronState = (0 : ℂ) • neutronState := by
  subst hB
  constructor <;> ext a <;> fin_cases a <;>
    simp [nucleonCharge, isospinOp, pauli, protonState, neutronState, Matrix.mulVec, dotProduct,
      Matrix.add_apply, Matrix.one_apply]
  norm_num

/-- **SU(2) covariance.** For `U ∈ SU(2)` the conjugated generators `U Tᵢ U†` satisfy the same
commutation relations. -/
theorem isospin_commutator_conj (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (i j : Fin 3) :
    (U * isospinOp i * star U) * (U * isospinOp j * star U) -
        (U * isospinOp j * star U) * (U * isospinOp i * star U) =
      I • ∑ k, isospinEpsilon i j k • (U * isospinOp k * star U) := by
  have hUU : star U * U = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (Matrix.mem_specialUnitaryGroup_iff.mp hU).1
  have hconj : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      (U * A * star U) * (U * B * star U) = U * (A * B) * star U := by
    intro A B
    calc (U * A * star U) * (U * B * star U) = U * A * (star U * U) * B * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (A * B) * star U := by rw [hUU, Matrix.mul_one, Matrix.mul_assoc U A B]
  rw [hconj, hconj, ← Matrix.sub_mul, ← Matrix.mul_sub, isospin_commutator]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]

end Coelestis.NuclearPhysics
