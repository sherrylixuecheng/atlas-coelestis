import CoelestisStatements.ExcitedStates.ConfigurationInteractionSingles

/-!
# ES-10 · Finite TDHF Tamm–Dancoff approximation

Use a finite orthonormal determinant basis and the occupied-to-virtual excitation operators of
one reference determinant. The resonant TDHF block is evaluated in the double-commutator form.
The phase of each excitation is chosen to produce the corresponding determinant in the CIS
basis. Dropping the coupling block and setting the backward amplitudes to zero gives the
forward eigenproblem. The resonant matrix is the CIS matrix shifted by the reference energy.
The physical interpretation uses orthonormal orbitals and a stationary Hartree–Fock reference,
but the algebraic Lean identity below assumes neither a unitary orbital matrix nor stationarity.
The block equations are inputs to this formulation, with no derivation of the time-dependent
Hartree–Fock linearization or bound for replacing its coupling block by zero.
-/

set_option autoImplicit false

namespace Coelestis.ExcitedStates

open Matrix QM.ManyBody

/-- Phase of the orbital substitution `i → a` on the reference determinant. -/
noncomputable def tdaPhase {K : ℕ} (R : Finset (Fin K)) (i a : Fin K) : ℂ :=
  jwSign a (R.erase i) * jwSign i (R.erase i)

/-- A phase-fixed particle–hole excitation on the reference's particle-number sector. -/
noncomputable def tdaExcitation {K : ℕ} {R : Finset (Fin K)} (S : SingleConfiguration R) :
    Matrix (Conf K R.card) (Conf K R.card) ℂ :=
  let i := S.2.choose
  let a := S.2.choose_spec.2.choose
  tdaPhase R i a • (cre a * ann i).submatrix Subtype.val Subtype.val

/-- Resonant double-commutator matrix in the singles basis. Its `S,T` entry is the
reference expectation of `[E_S†, [H, E_T]]`. -/
noncomputable def tdhfResonantBlock {K : ℕ} (R : Finset (Fin K))
    (u : Matrix (Fin K) (Fin K) ℂ) (H : FockOp K) :
    Matrix (SingleConfiguration R) (SingleConfiguration R) ℂ :=
  let r : Conf K R.card := ⟨R, rfl⟩
  let M := Correlation.fciMatrix R.card u H
  Matrix.of fun S T =>
    let E := tdaExcitation T
    let D := (tdaExcitation S)ᴴ
    (D * (M * E - E * M) - (M * E - E * M) * D) r r

/-- The excitation-energy form of CIS, with the reference determinant energy subtracted. -/
noncomputable def cisExcitationMatrix {K : ℕ} (R : Finset (Fin K))
    (u : Matrix (Fin K) (Fin K) ℂ) (H : FockOp K) :
    Matrix (SingleConfiguration R) (SingleConfiguration R) ℂ :=
  cisMatrix R u H - referenceEnergy R u H • 1

/-- **ES-10.1.** In the zero-coupling RPA matrix, forward vectors `(X,0)` solve the
full block equation exactly when they solve the resonant equation. -/
theorem tammDancoff_forward_iff {m : Type*} [Fintype m] (A : Matrix m m ℂ)
    (X : m → ℂ) (ω : ℂ) :
    fromBlocks A 0 0 (-(A.map star)) *ᵥ Sum.elim X (0 : m → ℂ) =
        ω • Sum.elim X (0 : m → ℂ) ↔ A *ᵥ X = ω • X := by
  sorry

/-- **ES-10.2.** The resonant TDHF matrix is the CIS Hamiltonian shifted by the
reference energy. This algebraic identity has the physical TDHF interpretation for a stationary
Hartree–Fock reference; stationarity is not a premise of this theorem. -/
theorem tdhfResonantBlock_eq_cisExcitationMatrix {K : ℕ} (R : Finset (Fin K))
    (u : Matrix (Fin K) (Fin K) ℂ) (H : FockOp K) :
    tdhfResonantBlock R u H = cisExcitationMatrix R u H := by
  sorry

/-- **ES-10.3.** A Hermitian Hamiltonian gives a Hermitian resonant problem. -/
theorem tdhfResonantBlock_isHermitian {K : ℕ} (R : Finset (Fin K))
    (u : Matrix (Fin K) (Fin K) ℂ) {H : FockOp K} (hH : H.IsHermitian) :
    (tdhfResonantBlock R u H).IsHermitian := by
  sorry

end Coelestis.ExcitedStates
