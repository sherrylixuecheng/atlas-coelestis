import ChemPaperLib.QuantumChemistry.DeterminantExpansion
import Mathlib.LinearAlgebra.StdBasis
import QM.Spin.ClebschGordan

/-!
# Two-electron open-shell configuration state functions (CR-12)

Fix two distinct, singly occupied basis orbitals in a finite orthonormal spatial-orbital
basis. First-quantized states have real amplitudes indexed by the two spatial and two spin
labels. Use units with ℏ = 1. Antisymmetrizing a two-spin amplitude puts its coefficients
in the fixed-occupation Slater-determinant space. The resulting singlet and triplet
CSFs furnish a simultaneous eigenbasis for total spin squared and spin projection.

This construction gives unnormalized CSFs for one two-electron open-shell occupation.
Closed shells, arbitrary electron counts, complex coefficients and spatial symmetry
adaptation are outside its scope. See Helgaker, Jørgensen and Olsen, §2.5.
-/

namespace Coelestis.Correlation

open QM.Spin
open ChemPaperLib.QuantumChemistry.DeterminantExpansion

/-- Two-electron amplitudes in a finite spatial-orbital basis, with spin labels in the fiber. -/
abbrev TwoElectronAmplitudes (m : ℕ) := (Fin 2 → Fin m) → SpinC 1 → ℝ

variable {m : ℕ}

/-- Antisymmetrize the product of the ordered spatial occupation `(p, q)` and a spin amplitude. -/
noncomputable def openShellAmplitude (p q : Fin m) :
    (SpinC 1 → ℝ) →ₗ[ℝ] TwoElectronAmplitudes m where
  toFun f x s :=
    (if x 0 = p ∧ x 1 = q then f s else 0) -
      (if x 0 = q ∧ x 1 = p then f (s ∘ Equiv.swap 0 1) else 0)
  map_add' f g := by
    funext x s
    dsimp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    funext x s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The unnormalized Slater determinant with columns `pσ₀`, `qσ₁`, in that order. -/
def openShellDeterminant (p q : Fin m) (σ : SpinC 1) : TwoElectronAmplitudes m :=
  fun x s => slaterDeterminant fun i j =>
    if x i = (![p, q] : Fin 2 → Fin m) j ∧ s i = σ j then 1 else 0

/-- Antisymmetrizing a spin product gives its corresponding Slater determinant. -/
theorem openShellAmplitude_single (p q : Fin m) (σ : SpinC 1) :
    openShellAmplitude p q (Pi.single σ 1) = openShellDeterminant p q σ := by
  sorry

/-- The unnormalized singlet and three triplet CSFs are a simultaneous `S², S_z` eigenbasis
of the fixed open-shell determinant span. The triplet has `(S²,S_z)` equal to `(2,1)`,
`(2,0)`, `(2,-1)`; the singlet has `(0,0)`. -/
theorem openShell_csf_basis (p q : Fin m) (hpq : p ≠ q) :
    LinearIndependent ℝ (openShellAmplitude p q ∘ twoSpin) ∧
      Submodule.span ℝ (Set.range (openShellAmplitude p q ∘ twoSpin)) =
        Submodule.span ℝ (Set.range (openShellDeterminant p q)) ∧
      ∀ (k : Fin 4) (x : Fin 2 → Fin m),
        S2 (openShellAmplitude p q (twoSpin k) x) =
          twoSpinS2 k • openShellAmplitude p q (twoSpin k) x ∧
        Sz (openShellAmplitude p q (twoSpin k) x) =
          twoSpinSz k • openShellAmplitude p q (twoSpin k) x := by
  sorry

end Coelestis.Correlation
