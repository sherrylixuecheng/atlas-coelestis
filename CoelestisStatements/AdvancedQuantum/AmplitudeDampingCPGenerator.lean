import CoelestisStatements.AdvancedQuantum.AmplitudeDampingKraus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Complete positivity and the GKSL generator of qubit amplitude damping (QA-24 extension)

**Theory.** The qubit amplitude-damping map `Φ_t` of QA-24 (imported from CSDDamping,
`CSD.LF6.dampingChannel`) is a quantum channel: it is completely positive, i.e. `Φ_t ⊗ id_n`
maps positive semidefinite matrices on `ℂ² ⊗ ℂⁿ` to positive semidefinite matrices for every
finite ancilla, and it is the solution of the Gorini–Kossakowski–Sudarshan–Lindblad (GKSL)
master equation `dρ/dt = γ (σ₋ ρ σ₋† − ½ {σ₋†σ₋, ρ})` with the lowering operator `σ₋ = |0⟩⟨1|`.

**Setting and assumptions.** `γ, t : ℝ` with `0 ≤ γ t` for complete positivity (the Kraus form of
QA-36.1 needs `1 − e^{−γt} ≥ 0`); any finite ancilla type `n`. `Φ_t ⊗ id` acts on a block matrix
`X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ` by applying `Φ_t` to each `2 × 2` block
`(i, j) ↦ X (i, a) (j, b)`. Positive semidefiniteness is Mathlib's `Matrix.PosSemidef` (with the
`ComplexOrder` on `ℂ`). The master equation is stated entrywise as `HasDerivAt` in `t`, for every
real `γ`, every `t` and every initial matrix `ρ`.

**Version.** Finite-dimensional, explicit two-Kraus channel; complete positivity in the
"`Φ ⊗ id_n` is positive for all finite `n`" form; the generator is the single-jump GKSL form with
`L = √γ σ₋` and no Hamiltonian part.

**Proof sketch.** By QA-36.1, `Φ_t(ρ) = K₀ ρ K₀† + K₁ ρ K₁†`. Entrywise,
`(Φ_t ⊗ id)(X) = Σ_k (K_k ⊗ 1) X (K_k ⊗ 1)†`, and each conjugation `B X B†` of a PSD matrix is PSD.
For the generator, each matrix entry of `Φ_t(ρ)` is an explicit real exponential times an entry
of `ρ`; its `t`-derivative is the corresponding entry of the GKSL generator applied to `Φ_t(ρ)`.

**Not covered.** The general GKSL theorem (every norm-continuous quantum dynamical semigroup has
this form), uniqueness of the master-equation solution, the Choi-matrix characterization of
complete positivity, generalized amplitude damping (QA-28), dephasing.

Catalogue id: QA-24 (proposed local extension, e.g. QA-36.2 and QA-36.3). Written by Claude
Opus 5.5 medium.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace Coelestis.AdvancedQuantum

/-- `Φ ⊗ id_n`: apply a qubit map to every `2 × 2` block of a matrix on `ℂ² ⊗ ℂⁿ`. -/
def qubitMapExtend {n : Type*} (Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  Matrix.of fun p q => Φ (Matrix.of fun i j => X (i, p.2) (j, q.2)) p.1 q.1

/-- The qubit lowering operator `σ₋ = |0⟩⟨1|`. -/
def qubitLowering : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 0, 0]

/-- GKSL generator of amplitude damping, `ρ ↦ γ (σ₋ ρ σ₋† − ½ (σ₋†σ₋ ρ + ρ σ₋†σ₋))`. -/
noncomputable def amplitudeDampingGenerator (γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (γ : ℂ) • (qubitLowering * ρ * qubitLoweringᴴ -
    (1 / 2 : ℂ) • (qubitLoweringᴴ * qubitLowering * ρ + ρ * (qubitLoweringᴴ * qubitLowering)))

/-- **Complete positivity from a two-operator Kraus form.** If `Φ ρ = K₀ ρ K₀† + K₁ ρ K₁†`, then
`Φ ⊗ id_n` maps positive semidefinite matrices to positive semidefinite matrices. -/
theorem qubitMapExtend_posSemidef_of_kraus {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) (K₀ K₁ : Matrix (Fin 2) (Fin 2) ℂ)
    (hKraus : ∀ ρ, Φ ρ = K₀ * ρ * K₀ᴴ + K₁ * ρ * K₁ᴴ)
    (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (hX : X.PosSemidef) :
    (qubitMapExtend Φ X).PosSemidef := by
  sorry

/-- **Complete positivity of amplitude damping.** For `γ t ≥ 0` and every finite ancilla `n`,
`Φ_t ⊗ id_n` maps positive semidefinite matrices to positive semidefinite matrices. -/
theorem amplitude_damping_completely_positive (γ t : ℝ) (hRateTime : 0 ≤ γ * t)
    {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ)
    (hX : X.PosSemidef) :
    (qubitMapExtend (CSD.LF6.dampingChannel γ t) X).PosSemidef := by
  sorry

/-- Known answer: the GKSL generator in components,
`L(ρ) = [[γ ρ₁₁, −(γ/2) ρ₀₁], [−(γ/2) ρ₁₀, −γ ρ₁₁]]`. -/
theorem amplitudeDampingGenerator_eq (γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    amplitudeDampingGenerator γ ρ =
      !![(γ : ℂ) * ρ 1 1, -((γ : ℂ) / 2) * ρ 0 1; -((γ : ℂ) / 2) * ρ 1 0, -(γ : ℂ) * ρ 1 1] := by
  sorry

/-- **GKSL master equation.** Every matrix entry of `Φ_t(ρ)` is differentiable in `t`, with
derivative the corresponding entry of the amplitude-damping GKSL generator applied to `Φ_t(ρ)`. -/
theorem amplitude_damping_master_equation (γ t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    HasDerivAt (fun s => CSD.LF6.dampingChannel γ s ρ 0 0)
        (amplitudeDampingGenerator γ (CSD.LF6.dampingChannel γ t ρ) 0 0) t ∧
      HasDerivAt (fun s => CSD.LF6.dampingChannel γ s ρ 0 1)
        (amplitudeDampingGenerator γ (CSD.LF6.dampingChannel γ t ρ) 0 1) t ∧
      HasDerivAt (fun s => CSD.LF6.dampingChannel γ s ρ 1 0)
        (amplitudeDampingGenerator γ (CSD.LF6.dampingChannel γ t ρ) 1 0) t ∧
      HasDerivAt (fun s => CSD.LF6.dampingChannel γ s ρ 1 1)
        (amplitudeDampingGenerator γ (CSD.LF6.dampingChannel γ t ρ) 1 1) t := by
  sorry

end Coelestis.AdvancedQuantum
