import Coelestis.AdvancedQuantum.AmplitudeDampingKraus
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

/-- Entry formula for a Kronecker-lifted conjugation. -/
private lemma kronecker_conj_apply {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (p q : Fin 2 × n) :
    ((K ⊗ₖ (1 : Matrix n n ℂ)) * X * (K ⊗ₖ (1 : Matrix n n ℂ))ᴴ) p q =
      (K * (Matrix.of fun i j => X (i, p.2) (j, q.2)) * Kᴴ) p.1 q.1 := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  rw [conjTranspose_kronecker, conjTranspose_one]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    Matrix.of_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **Complete positivity from a two-operator Kraus form.** If `Φ ρ = K₀ ρ K₀† + K₁ ρ K₁†`, then
`Φ ⊗ id_n` maps positive semidefinite matrices to positive semidefinite matrices. -/
theorem qubitMapExtend_posSemidef_of_kraus {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) (K₀ K₁ : Matrix (Fin 2) (Fin 2) ℂ)
    (hKraus : ∀ ρ, Φ ρ = K₀ * ρ * K₀ᴴ + K₁ * ρ * K₁ᴴ)
    (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (hX : X.PosSemidef) :
    (qubitMapExtend Φ X).PosSemidef := by
  have hEq : qubitMapExtend Φ X =
      (K₀ ⊗ₖ (1 : Matrix n n ℂ)) * X * (K₀ ⊗ₖ (1 : Matrix n n ℂ))ᴴ +
        (K₁ ⊗ₖ (1 : Matrix n n ℂ)) * X * (K₁ ⊗ₖ (1 : Matrix n n ℂ))ᴴ := by
    ext p q
    rw [Matrix.add_apply, kronecker_conj_apply, kronecker_conj_apply, qubitMapExtend,
      Matrix.of_apply, hKraus, Matrix.add_apply]
  rw [hEq]
  exact (hX.mul_mul_conjTranspose_same _).add (hX.mul_mul_conjTranspose_same _)

/-- **Complete positivity of amplitude damping.** For `γ t ≥ 0` and every finite ancilla `n`,
`Φ_t ⊗ id_n` maps positive semidefinite matrices to positive semidefinite matrices. -/
theorem amplitude_damping_completely_positive (γ t : ℝ) (hRateTime : 0 ≤ γ * t)
    {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ)
    (hX : X.PosSemidef) :
    (qubitMapExtend (CSD.LF6.dampingChannel γ t) X).PosSemidef := by
  obtain ⟨hKraus, -⟩ := amplitude_damping_has_kraus γ t hRateTime
  exact qubitMapExtend_posSemidef_of_kraus _ _ _ hKraus X hX

/-- Known answer: the GKSL generator in components,
`L(ρ) = [[γ ρ₁₁, −(γ/2) ρ₀₁], [−(γ/2) ρ₁₀, −γ ρ₁₁]]`. -/
theorem amplitudeDampingGenerator_eq (γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    amplitudeDampingGenerator γ ρ =
      !![(γ : ℂ) * ρ 1 1, -((γ : ℂ) / 2) * ρ 0 1; -((γ : ℂ) / 2) * ρ 1 0, -(γ : ℂ) * ρ 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [amplitudeDampingGenerator, qubitLowering, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct] <;> ring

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
  have hE : HasDerivAt (fun s : ℝ => ((Real.exp (-(γ * s)) : ℝ) : ℂ))
      ((Real.exp (-(γ * t)) * -(γ * 1) : ℝ) : ℂ) t :=
    (((hasDerivAt_id' t).const_mul γ).neg.exp).ofReal_comp
  have hH : HasDerivAt (fun s : ℝ => ((Real.exp (-(γ * s) / 2) : ℝ) : ℂ))
      ((Real.exp (-(γ * t) / 2) * (-(γ * 1) / 2) : ℝ) : ℂ) t :=
    ((((hasDerivAt_id' t).const_mul γ).neg.div_const 2).exp).ofReal_comp
  have e00 : (fun s => CSD.LF6.dampingChannel γ s ρ 0 0) =
      fun s => ρ 0 0 + (1 - ((Real.exp (-(γ * s)) : ℝ) : ℂ)) * ρ 1 1 :=
    funext fun s => CSD.LF6.dampingChannel_apply_00 γ s ρ
  have e01 : (fun s => CSD.LF6.dampingChannel γ s ρ 0 1) =
      fun s => ((Real.exp (-(γ * s) / 2) : ℝ) : ℂ) * ρ 0 1 :=
    funext fun s => CSD.LF6.dampingChannel_apply_01 γ s ρ
  have e10 : (fun s => CSD.LF6.dampingChannel γ s ρ 1 0) =
      fun s => ((Real.exp (-(γ * s) / 2) : ℝ) : ℂ) * ρ 1 0 :=
    funext fun s => CSD.LF6.dampingChannel_apply_10 γ s ρ
  have e11 : (fun s => CSD.LF6.dampingChannel γ s ρ 1 1) =
      fun s => ((Real.exp (-(γ * s)) : ℝ) : ℂ) * ρ 1 1 :=
    funext fun s => CSD.LF6.dampingChannel_apply_11 γ s ρ
  rw [e00, e01, e10, e11, amplitudeDampingGenerator_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((hasDerivAt_const t (ρ 0 0)).add
      (((hasDerivAt_const t (1 : ℂ)).sub hE).mul_const (ρ 1 1))).congr_deriv ?_
    simp [-Complex.ofReal_exp] <;> ring
  · refine (hH.mul_const (ρ 0 1)).congr_deriv ?_
    simp [-Complex.ofReal_exp] <;> ring
  · refine (hH.mul_const (ρ 1 0)).congr_deriv ?_
    simp [-Complex.ofReal_exp] <;> ring
  · refine (hE.mul_const (ρ 1 1)).congr_deriv ?_
    simp [-Complex.ofReal_exp] <;> ring

end Coelestis.AdvancedQuantum
