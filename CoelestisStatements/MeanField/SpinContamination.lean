import QM.ManyBody.QuasiFree
import QM.ManyBody.RDM2

/-!
# Spin expectation of an unrestricted Slater determinant (MF-14)

Use a common finite orthonormal spatial basis for both spin sectors and units with ℏ = 1.
The unrestricted determinant has separate occupied alpha and beta orbitals. Its one-body
blocks are given explicitly as occupied-orbital sums and its mixed-spin block vanishes.
In the fixed spin-projection sector, the ladder expression for the expectation of S² is
`m (m + 1) + ‖S₊ Ψ‖²` with `m = (Nα - Nβ)/2`.
Wick's formula and the canonical anticommutator express the ladder norm in terms of
the two occupied blocks, and expanding their product gives squared orbital overlaps.

Setting hypotheses (added 2026-12-22 at the owner's direction). The alpha modes `a` and
beta modes `b` are each injective and their ranges are disjoint, so they label distinct
spin-orbitals over the same spatial index; `hCover` says that together they exhaust the
modes, so every mode of the Fock space is an alpha or beta spin-orbital. Every occupied alpha row of `A` and beta row of
`B` is normalized, so `p = Nα` and `q = Nβ` count occupied orbitals and the ladder
parameter `m = (p - q)/2` is the spin projection rather than an artefact of zero padding
rows. The algebraic identity itself uses only `ha`, the block hypotheses and `hNormB`;
`hInjB`, `hDisj`, `hCover` and `hNormA` are kept because they define the physical setting in which
the left side is ⟨S²⟩.
-/

namespace Coelestis.MeanField

open QM.ManyBody
open scoped BigOperators ComplexConjugate

/-- Spin raising takes a beta electron to the corresponding alpha spatial mode. -/
noncomputable def uhfSpinRaise {d M : ℕ} (a b : Fin d → Fin M) (ψ : Fock M) : Fock M :=
  ∑ i, creOp (a i) (annOp (b i) ψ)

/-- Expectation of the spin Casimir in the sector of spin projection `m`, in ladder form. -/
noncomputable def uhfSpinSquaredExpectation {d M : ℕ} (a b : Fin d → Fin M)
    (m : ℝ) (ψ : Fock M) : ℝ :=
  m * (m + 1) + ‖uhfSpinRaise a b ψ‖ ^ 2
/-- **MF-14.1.** The spin Casimir expectation is the fixed-sector term plus `Nβ` minus
the sum of the squared overlaps of occupied alpha and beta orbitals. -/
theorem uhf_spin_squared {d M p q : ℕ} (a b : Fin d → Fin M)
    (ha : Function.Injective a) (hInjB : Function.Injective b)
    (hDisj : Disjoint (Set.range a) (Set.range b))
    (hCover : ∀ k, k ∈ Set.range a ∪ Set.range b) {U : Matrix (Fin M) (Fin M) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin M) ℂ) (s : Finset (Fin M))
    (A : Fin p → Fin d → ℂ) (B : Fin q → Fin d → ℂ)
    (hA : ∀ i j, rdm1 (slaterState U s) (a i) (a j) = ∑ x, conj (A x i) * A x j)
    (hB : ∀ i j, rdm1 (slaterState U s) (b i) (b j) = ∑ y, conj (B y i) * B y j)
    (hAB : ∀ i j, rdm1 (slaterState U s) (b i) (a j) = 0)
    (hBA : ∀ i j, rdm1 (slaterState U s) (a i) (b j) = 0)
    (hNormA : ∀ x, ∑ i, conj (A x i) * A x i = 1)
    (hNormB : ∀ y, ∑ i, conj (B y i) * B y i = 1) :
    uhfSpinSquaredExpectation a b (((p : ℝ) - q) / 2) (slaterState U s) =
      (((p : ℝ) - q) / 2) * (((p : ℝ) - q) / 2 + 1) + q -
        ∑ x, ∑ y, Complex.normSq (∑ i, conj (A x i) * B y i) := by
  sorry

end Coelestis.MeanField
