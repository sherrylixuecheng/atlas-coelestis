import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases

/-!
# NP-03 · Isospin SU(2) of the nucleon doublet (statement)

**Theory.** Heisenberg's isospin treats the proton and the neutron as the two states of one
nucleon doublet. The isospin generators `Tᵢ = σᵢ / 2` (`σᵢ` the Pauli matrices) close under the
`su(2)` commutation relations `[Tᵢ, Tⱼ] = i Σₖ εᵢⱼₖ Tₖ`, and the Casimir `T² = Σᵢ Tᵢ²` equals
`t(t + 1) = 3/4` times the identity, so the doublet is the isospin-½ representation. The proton
`(1, 0)` and the neutron `(0, 1)` are eigenstates of `T₃` with eigenvalues `+½` and `-½`. The
nucleon form of the Gell-Mann–Nishijima relation `Q = T₃ + B/2` with baryon number `B = 1` gives
proton charge `1` and neutron charge `0`. Conjugating the generators by any `U ∈ SU(2)` gives
generators with the same commutation relations: the algebra is covariant under isospin rotations.

**Setting.** The doublet is `ℂ²` (`Fin 2 → ℂ`), operators are `2 × 2` complex matrices, and the
three generators are indexed by `Fin 3`, so `isospinOp 2` is `T₃`. The Pauli matrices and the
Levi-Civita symbol are written out explicitly. `SU(2)` is Mathlib's
`Matrix.specialUnitaryGroup (Fin 2) ℂ`. The baryon number `B = 1` of a nucleon is an explicit
hypothesis of the charge theorem; charges are in units of the elementary charge.

**Not covered here.** Isospin invariance of the nuclear force or of any Hamiltonian, isospin
breaking by electromagnetism and the quark masses, multi-nucleon isospin coupling (two-nucleon
channels are in `NuclearPhysics.TwoNucleonExchange`), higher isospin representations, and the
quark-level Gell-Mann–Nishijima relation with strangeness (PP-02,
`ParticlePhysics.GellMannNishijima`).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/NuclearPhysics/Isospin.lean` under the same names.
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
  sorry

/-- **Isospin Casimir.** `T² = T₁² + T₂² + T₃² = ¾ · 1` on the doublet. -/
theorem isospin_casimir :
    ∑ i, isospinOp i * isospinOp i = (3 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  sorry

/-- **Proton.** `(1, 0)` is the `T₃ = +½` state. -/
theorem isospinOp_two_proton : isospinOp 2 *ᵥ protonState = (1 / 2 : ℂ) • protonState := by
  sorry

/-- **Neutron.** `(0, 1)` is the `T₃ = -½` state. -/
theorem isospinOp_two_neutron : isospinOp 2 *ᵥ neutronState = (-1 / 2 : ℂ) • neutronState := by
  sorry

/-- **Nucleon charges.** With baryon number `B = 1`, `Q = T₃ + B/2` gives the proton charge `1`
and the neutron charge `0`. -/
theorem nucleonCharge_proton_neutron (B : ℂ) (hB : B = 1) :
    nucleonCharge B *ᵥ protonState = (1 : ℂ) • protonState ∧
      nucleonCharge B *ᵥ neutronState = (0 : ℂ) • neutronState := by
  sorry

/-- **SU(2) covariance.** For `U ∈ SU(2)` the conjugated generators `U Tᵢ U†` satisfy the same
commutation relations. -/
theorem isospin_commutator_conj (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (i j : Fin 3) :
    (U * isospinOp i * star U) * (U * isospinOp j * star U) -
        (U * isospinOp j * star U) * (U * isospinOp i * star U) =
      I • ∑ k, isospinEpsilon i j k • (U * isospinOp k * star U) := by
  sorry

end Coelestis.NuclearPhysics
