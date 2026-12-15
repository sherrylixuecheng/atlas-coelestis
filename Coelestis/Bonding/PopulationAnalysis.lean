import Mathlib.Analysis.Matrix.Order

/-!
# CB-12 · Mulliken and Löwdin population analysis

A molecular electronic state is described in a finite, generally non-orthogonal basis of atomic
orbitals (AOs) indexed by a finite type `ι`, with real or complex coefficients (`𝕜 = ℝ` or `ℂ`).
Each AO is centred on one atom, recorded by a map `atom : ι → A`. The overlap matrix
`S μν = ⟨χ_μ | χ_ν⟩` is positive definite (the AOs are linearly independent) and the one-electron
density matrix `P` is expressed in the same AO basis, normalized so that `tr(P S) = N`, the
number of electrons.

* **Mulliken (1955).** The orbital population of `χ_μ` is `(P S)_μμ = Σ_ν P_μν S_νμ`; the gross
  population of atom `a` sums it over the AOs on `a`.
* **Löwdin (1950).** In the symmetrically orthogonalized basis the density matrix becomes
  `S^{1/2} P S^{1/2}`; the orbital population is its diagonal entry `(S^{1/2} P S^{1/2})_μμ`, and
  the gross population of atom `a` again sums over the AOs on `a`. `S^{1/2}` is Mathlib's
  continuous-functional-calculus square root `CFC.sqrt S` of the positive semidefinite matrix `S`
  (the unique positive semidefinite square root).

Results:
1. Mulliken gross populations sum over all atoms to `tr(P S)` (CB-12.1).
2. For positive-definite `S`, Löwdin gross populations sum over all atoms to `tr(P S)`, by
   cyclicity of the trace and `S^{1/2} S^{1/2} = S` (CB-12.2).
3. Under the normalization `tr(P S) = N` both partitions sum to `N` (CB-12.3).
4. For a positive-definite overlap matrix `S` and positive-semidefinite density matrix `P`, every
   Löwdin orbital population and every Löwdin gross atomic population is nonnegative, because
   `S^{1/2} P S^{1/2}` is positive semidefinite (CB-12.4). Mulliken orbital populations can be
   negative; the test file gives a two-orbital example.
5. In an orthonormal basis (`S = 1`) the Mulliken and Löwdin populations coincide, both equal to
   the diagonal of `P` (CB-12.5).

Assumptions and scope. The sum rules are algebraic identities: they hold for any square matrix
`P`, and Hermiticity of `P` is not needed for them. Positive definiteness of `S` is needed for the
Löwdin square-root identity and is assumed for CB-12.4; CB-12.4 also assumes positive
semidefiniteness of `P`. In the complex case, individual Mulliken values `(P S)_μμ` need not be
real even when `P` and `S` are Hermitian, while their sum `tr(P S)` is real. This formalization
retains the `𝕜`-valued diagonal entries and does not choose a real-valued convention for complex
inputs. Nonnegativity in CB-12.4 is in `𝕜`'s order (real and `≥ 0`).
Not covered: net and overlap populations, the equal split of overlap populations as a derivation
from a wavefunction, spin populations, basis-set dependence, charges `Z_a - q_a`, and other
partitions (Hirshfeld, natural population analysis, QTAIM, CB-10).

Proof sketch: (1) the atom-wise sums regroup the diagonal sum (`Finset.sum_fiberwise`); (2) by
trace cyclicity `tr(S^{1/2} P S^{1/2}) = tr(P S^{1/2} S^{1/2}) = tr(P S)`; (4) `S^{1/2}` is
Hermitian, so `S^{1/2} P S^{1/2} = (S^{1/2})ᴴ P S^{1/2}` is positive semidefinite and has
nonnegative diagonal; (5) `CFC.sqrt 1 = 1`.

Catalogue id: CB-12.
-/

open scoped MatrixOrder ComplexOrder
open Matrix

namespace Coelestis.Bonding

variable {𝕜 ι A : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]

/-- Mulliken orbital population `(P S)_μμ` of the atomic orbital `μ`. -/
def mullikenOrbital (P S : Matrix ι ι 𝕜) (μ : ι) : 𝕜 := (P * S) μ μ

/-- Mulliken gross population of atom `a`: the sum of `(P S)_μμ` over the AOs `μ` on `a`. -/
def mullikenGross (atom : ι → A) (P S : Matrix ι ι 𝕜) (a : A) : 𝕜 :=
  ∑ μ with atom μ = a, mullikenOrbital P S μ

/-- Löwdin orbital population `(S^{1/2} P S^{1/2})_μμ` of the atomic orbital `μ`. -/
noncomputable def loewdinOrbital (P S : Matrix ι ι 𝕜) (μ : ι) : 𝕜 :=
  (CFC.sqrt S * P * CFC.sqrt S) μ μ

/-- Löwdin gross population of atom `a`: the sum of `(S^{1/2} P S^{1/2})_μμ` over the AOs on `a`. -/
noncomputable def loewdinGross (atom : ι → A) (P S : Matrix ι ι 𝕜) (a : A) : 𝕜 :=
  ∑ μ with atom μ = a, loewdinOrbital P S μ

omit [DecidableEq ι] in
/-- **(CB-12.1)** Mulliken gross atomic populations sum over all atoms to `tr(P S)`. -/
theorem mullikenGross_sum (atom : ι → A) (P S : Matrix ι ι 𝕜) :
    ∑ a, mullikenGross atom P S a = (P * S).trace := by
  simp only [mullikenGross, mullikenOrbital]
  rw [Finset.sum_fiberwise]
  rfl

/-- **(CB-12.2)** Löwdin gross atomic populations sum over all atoms to `tr(P S)`. -/
theorem loewdinGross_sum (atom : ι → A) (P S : Matrix ι ι 𝕜) (hS : S.PosDef) :
    ∑ a, loewdinGross atom P S a = (P * S).trace := by
  simp only [loewdinGross, loewdinOrbital]
  rw [Finset.sum_fiberwise]
  change (CFC.sqrt S * P * CFC.sqrt S).trace = _
  rw [trace_mul_comm, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg,
    trace_mul_comm]

/-- **(CB-12.3)** With the normalization `tr(P S) = N`, both the Mulliken and the Löwdin gross
atomic populations sum to the electron number `N`. -/
theorem populations_sum_eq_electronNumber (atom : ι → A) (P S : Matrix ι ι 𝕜) (N : ℕ)
    (hS : S.PosDef) (hN : (P * S).trace = N) :
    ∑ a, mullikenGross atom P S a = N ∧ ∑ a, loewdinGross atom P S a = N :=
  ⟨(mullikenGross_sum atom P S).trans hN, (loewdinGross_sum atom P S hS).trans hN⟩

omit [Fintype A] in
/-- **(CB-12.4)** For a positive-definite overlap matrix `S` and positive-semidefinite density matrix
`P`, every Löwdin orbital population and every Löwdin gross atomic population is nonnegative. -/
theorem loewdin_nonneg (atom : ι → A) (P S : Matrix ι ι 𝕜)
    (_hS : S.PosDef) (hP : P.PosSemidef) :
    (∀ μ, 0 ≤ loewdinOrbital P S μ) ∧ ∀ a, 0 ≤ loewdinGross atom P S a := by
  have hsqrt : (CFC.sqrt S).IsHermitian := (CFC.sqrt_nonneg S).posSemidef.isHermitian
  have hT : (CFC.sqrt S * P * CFC.sqrt S).PosSemidef := by
    have := hP.conjTranspose_mul_mul_same (CFC.sqrt S)
    rwa [hsqrt.eq] at this
  have horb : ∀ μ, 0 ≤ loewdinOrbital P S μ := fun μ => hT.diag_nonneg
  exact ⟨horb, fun a => Finset.sum_nonneg fun μ _ => horb μ⟩

omit [Fintype A] in
/-- **(CB-12.5)** In an orthonormal basis (`S = 1`) the Mulliken and Löwdin orbital and gross
atomic populations coincide. -/
theorem mulliken_eq_loewdin_of_orthonormal (atom : ι → A) (P : Matrix ι ι 𝕜) :
    mullikenOrbital P 1 = loewdinOrbital P 1 ∧ mullikenGross atom P 1 = loewdinGross atom P 1 := by
  have horb : mullikenOrbital P (1 : Matrix ι ι 𝕜) = loewdinOrbital P 1 := by
    funext μ
    simp [mullikenOrbital, loewdinOrbital]
  refine ⟨horb, ?_⟩
  funext a
  simp only [mullikenGross, loewdinGross, horb]

end Coelestis.Bonding
