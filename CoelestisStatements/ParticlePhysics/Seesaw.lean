import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# PP-21 · Type-I seesaw: light neutrino masses `m_ν = -m_D M⁻¹ m_Dᵀ` (statement)

**Theory.** In the type-I seesaw (Minkowski; Mohapatra–Senjanović) `n` light (active)
neutrinos with Dirac mass matrix `m_D` (`n × k`) mix with `k` heavy singlets with Majorana mass
matrix `M` (`k × k`, complex symmetric, invertible). The Majorana mass term `½ νᵀ 𝓜 ν` has the
complex symmetric mass matrix `𝓜 = [[0, m_D], [m_Dᵀ, M]]`; masses are obtained by a unitary
(Takagi) congruence `𝓜 ↦ Uᵀ 𝓜 U`, which block-diagonalizes `𝓜` into a light block
`m_ν ≈ -m_D M⁻¹ m_Dᵀ` and a heavy block `≈ M` when `‖m_D‖ ≪ ‖M‖`.

**Setting and conventions.** Finite index types `n` (light) and `k` (heavy), complex matrices;
`𝓜 = fromBlocks 0 m_D m_Dᵀ M` on `n ⊕ k`. Norms are Frobenius norms `‖A‖_F = √(Σ |A_ij|²)`
(`frobNorm`), which are submultiplicative and invariant under transpose and complex conjugation;
`ε = ‖m_D‖_F ‖M⁻¹‖_F` is the small parameter, `κ = ‖M‖_F ‖M⁻¹‖_F` the condition number of `M`.
Assumptions, as explicit hypotheses: `Mᵀ = M`, `det M` a unit, and for the unitary
block-diagonalization `ε ≤ 1/4`.

**Results.**
* PP-21.1 (exact, any `m_D`): the block `LDLᵀ` congruence
  `𝓜 = Lᵀ diag(-m_D M⁻¹ m_Dᵀ, M) L` with unipotent `L = [[1, 0], [M⁻¹ m_Dᵀ, 1]]`, i.e. the light
  mass `-m_D M⁻¹ m_Dᵀ` is the Schur complement of `M` in `𝓜` (non-unitary `L`).
* PP-21.2: `det 𝓜 = det M · det(-m_D M⁻¹ m_Dᵀ)`.
* PP-21.3 (Takagi block diagonalization with explicit constants instead of `O(·)`): if
  `ε ≤ 1/4` there are a unitary `U` and blocks `m_light`, `m_heavy` with
  `Uᵀ 𝓜 U = diag(m_light, m_heavy)` exactly, and
  `‖m_light - (-m_D M⁻¹ m_Dᵀ)‖_F ≤ 35 ‖m_D‖_F⁴ ‖M⁻¹‖_F³`,
  `‖m_heavy - M‖_F ≤ (7 + 9κ) ‖m_D‖_F² ‖M⁻¹‖_F`; moreover `U` is close to the identity with the
  seesaw mixing: `‖U₁₁ - 1‖_F, ‖U₂₂ - 1‖_F ≤ 4ε²`, `‖U₁₂ - conj(m_D M⁻¹)‖_F ≤ 12ε³` and
  `‖U₂₁ + (m_D M⁻¹)ᵀ‖_F ≤ 12ε³`. For well-conditioned `M` (`κ = O(1)`) these are the textbook
  `O(|m_D|⁴/|M|³)` and `O(|m_D|²/|M|)` corrections.
* PP-21.4: one generation, `m_D = m`, `M = M_R ∈ ℂ`, `|m| ≤ |M_R|/4`: `m_ν = -m²/M_R` up to
  `35 |m|⁴/|M_R|³` and the heavy mass is `M_R` up to `16 |m|²/|M_R|`.

**Not covered here.** The gauge-theory embedding (left-right symmetric models, `SO(10)`), the
origin of `m_D` from Yukawa couplings and the Higgs vacuum expectation value, type-II and
type-III seesaws, the further Takagi diagonalization of the light block into masses and the PMNS
matrix, sharp (optimal) constants and the operator-norm version, and renormalization-group
running. The blocks `m_light`, `m_heavy` and the unitary `U` are only shown to exist; they are
not claimed to be diagonal or unique.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ParticlePhysics/Seesaw.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id PP-21
(propositions PP-21.1–PP-21.4).
-/

namespace Coelestis.ParticlePhysics

open Matrix

/-- The Frobenius norm `‖A‖_F = √(Σᵢⱼ |Aᵢⱼ|²)` of a complex matrix. -/
noncomputable def frobNorm {m p : Type*} [Fintype m] [Fintype p] (A : Matrix m p ℂ) : ℝ :=
  √(∑ i, ∑ j, ‖A i j‖ ^ 2)

/-- The type-I seesaw mass matrix `𝓜 = [[0, m_D], [m_Dᵀ, M]]` on `light ⊕ heavy`. -/
def seesawMassMatrix {n k : Type*} (mD : Matrix n k ℂ) (M : Matrix k k ℂ) :
    Matrix (n ⊕ k) (n ⊕ k) ℂ :=
  fromBlocks 0 mD mDᵀ M

/-- The seesaw light-neutrino mass matrix `m_ν = -m_D M⁻¹ m_Dᵀ`. -/
noncomputable def seesawLightMass {n k : Type*} [Fintype k] [DecidableEq k]
    (mD : Matrix n k ℂ) (M : Matrix k k ℂ) : Matrix n n ℂ :=
  -(mD * M⁻¹ * mDᵀ)

/-! ### Results -/

/-- PP-21.1. Exact block `LDLᵀ` congruence: `𝓜 = Lᵀ diag(-m_D M⁻¹ m_Dᵀ, M) L` with the unipotent
`L = [[1, 0], [M⁻¹ m_Dᵀ, 1]]`; the light mass is the Schur complement of `M` in `𝓜`. -/
theorem seesawMassMatrix_eq_congruence {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (mD : Matrix n k ℂ) (M : Matrix k k ℂ) (hSymm : Mᵀ = M) (hInv : IsUnit M.det) :
    seesawMassMatrix mD M =
      (fromBlocks 1 0 (M⁻¹ * mDᵀ) 1)ᵀ * fromBlocks (seesawLightMass mD M) 0 0 M *
        fromBlocks 1 0 (M⁻¹ * mDᵀ) 1 := by
  sorry

/-- PP-21.2. `det 𝓜 = det M · det(-m_D M⁻¹ m_Dᵀ)`. -/
theorem seesawMassMatrix_det {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (mD : Matrix n k ℂ) (M : Matrix k k ℂ) (hInv : IsUnit M.det) :
    (seesawMassMatrix mD M).det = M.det * (seesawLightMass mD M).det := by
  sorry

/-- PP-21.3. Type-I seesaw, unitary (Takagi) block diagonalization with explicit constants:
for `ε = ‖m_D‖_F ‖M⁻¹‖_F ≤ 1/4` there is a unitary `U` with `Uᵀ 𝓜 U = diag(m_light, m_heavy)`,
`‖m_light - (-m_D M⁻¹ m_Dᵀ)‖_F ≤ 35 ‖m_D‖_F⁴ ‖M⁻¹‖_F³`,
`‖m_heavy - M‖_F ≤ (7 + 9 ‖M‖_F ‖M⁻¹‖_F) ‖m_D‖_F² ‖M⁻¹‖_F`, and blocks of `U` within
`4ε²` of `1` (diagonal) and `12ε³` of `conj(m_D M⁻¹)`, `-(m_D M⁻¹)ᵀ` (off-diagonal). -/
theorem seesaw_takagi_block {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (mD : Matrix n k ℂ) (M : Matrix k k ℂ) (hSymm : Mᵀ = M) (hInv : IsUnit M.det)
    (hSmall : frobNorm mD * frobNorm M⁻¹ ≤ 1 / 4) :
    ∃ (U : Matrix (n ⊕ k) (n ⊕ k) ℂ) (mLight : Matrix n n ℂ) (mHeavy : Matrix k k ℂ),
      U ∈ unitaryGroup (n ⊕ k) ℂ ∧
      Uᵀ * seesawMassMatrix mD M * U = fromBlocks mLight 0 0 mHeavy ∧
      frobNorm (mLight - seesawLightMass mD M) ≤ 35 * frobNorm mD ^ 4 * frobNorm M⁻¹ ^ 3 ∧
      frobNorm (mHeavy - M) ≤
        (7 + 9 * frobNorm M * frobNorm M⁻¹) * frobNorm mD ^ 2 * frobNorm M⁻¹ ∧
      frobNorm (U.toBlocks₁₁ - 1) ≤ 4 * (frobNorm mD * frobNorm M⁻¹) ^ 2 ∧
      frobNorm (U.toBlocks₂₂ - 1) ≤ 4 * (frobNorm mD * frobNorm M⁻¹) ^ 2 ∧
      frobNorm (U.toBlocks₁₂ - (mD * M⁻¹).map star) ≤ 12 * (frobNorm mD * frobNorm M⁻¹) ^ 3 ∧
      frobNorm (U.toBlocks₂₁ + (mD * M⁻¹)ᵀ) ≤ 12 * (frobNorm mD * frobNorm M⁻¹) ^ 3 := by
  sorry

/-- The Frobenius norm of a `1 × 1` matrix is the modulus of its entry. -/
theorem frobNorm_unit (a : ℂ) : frobNorm (of fun _ _ => a : Matrix Unit Unit ℂ) = ‖a‖ := by
  sorry

/-- PP-21.4. One generation: for `|m| ≤ |M_R|/4` the `2 × 2` matrix `[[0, m], [m, M_R]]` is
brought by a unitary congruence to `diag(m_ν, m_N)` with `|m_ν - (-m²/M_R)| ≤ 35 |m|⁴/|M_R|³` and
`|m_N - M_R| ≤ 16 |m|²/|M_R|`. -/
theorem seesaw_one_generation (m Mh : ℂ) (hM : Mh ≠ 0) (hSmall : ‖m‖ ≤ ‖Mh‖ / 4) :
    ∃ (U : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) (mν mN : ℂ),
      U ∈ unitaryGroup (Unit ⊕ Unit) ℂ ∧
      Uᵀ * seesawMassMatrix (of fun _ _ => m) (of fun _ _ => Mh) * U =
        fromBlocks (of fun _ _ => mν) 0 0 (of fun _ _ => mN) ∧
      ‖mν - -(m ^ 2 / Mh)‖ ≤ 35 * ‖m‖ ^ 4 / ‖Mh‖ ^ 3 ∧
      ‖mN - Mh‖ ≤ 16 * ‖m‖ ^ 2 / ‖Mh‖ := by
  sorry

end Coelestis.ParticlePhysics
