import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.MetricSpace.Contracting

/-!
# PP-21 · Type-I seesaw: light neutrino masses `m_ν = -m_D M⁻¹ m_Dᵀ` (proof)

Proofs of the statements in `CoelestisStatements/ParticlePhysics/Seesaw.lean`, under the same
names and with the same definitions.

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

**Proof sketch.**
1. PP-21.1 and PP-21.2 are block-matrix algebra with `M M⁻¹ = 1` and `(M⁻¹)ᵀ = M⁻¹`; the
   determinant is Mathlib's `det_fromBlocks₂₂`.
2. For PP-21.3 write `Q = [[1, B], [-Bᴴ, 1]]`; its block columns are orthogonal and
   `QᴴQ = diag(1 + BBᴴ, 1 + BᴴB)`. The off-diagonal block of `Qᵀ 𝓜 Q` vanishes iff `Y = conj B`
   solves `Y = (m_D - Y m_Dᵀ conj Y) M⁻¹`. This map sends the ball `‖Y‖_F ≤ 2ε` to itself and is
   a contraction with constant `4ε² ≤ 1/4`, so Banach's fixed-point theorem (Mathlib
   `ContractingWith.exists_fixedPoint'`) gives `Y`, with `‖Y - m_D M⁻¹‖_F ≤ 4ε³`.
3. Normalization without square roots: for Hermitian `H` with `‖H‖_F ≤ 1/4` the map
   `K ↦ -½ (H + KᴴK + KᴴH + HK + KᴴHK)` is a contraction (constant `3/4`) of the ball
   `‖K‖_F ≤ ‖H‖_F`; its fixed point is Hermitian and `(1 + K)ᴴ (1 + H) (1 + K) = 1`. With
   `H = BBᴴ`, `BᴴB` this gives `N₁ = 1 + K₁`, `N₂ = 1 + K₂` and the unitary `U = Q diag(N₁, N₂)`.
4. `Uᵀ 𝓜 U = diag(N₁ᵀ T₁ N₁, N₂ᵀ T₂ N₂)` with `T₁ = -Y m_Dᵀ - Y m_Dᵀ conj(Y) Yᵀ`,
   `T₂ = M + Bᵀ m_D + m_Dᵀ B`; the bounds follow from submultiplicativity:
   `‖T₁ + m_D M⁻¹ m_Dᵀ‖ ≤ 12 ε³ ‖m_D‖`, `‖T₁‖ ≤ (5/2) ε ‖m_D‖`, `‖K_i‖ ≤ 4ε²`, and
   `‖NᵀTN - S‖ ≤ ‖T - S‖ + ‖T‖ (2‖K‖ + ‖K‖²)`.

Catalogue id PP-21 (propositions PP-21.1–PP-21.4).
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
  have hT : (M⁻¹ * mDᵀ)ᵀ = mD * M⁻¹ := by
    rw [transpose_mul, transpose_transpose, transpose_nonsing_inv, hSymm]
  rw [fromBlocks_transpose, hT, transpose_one, transpose_one, transpose_zero,
    fromBlocks_multiply, fromBlocks_multiply, seesawMassMatrix, seesawLightMass]
  have h1 : M * (M⁻¹ * mDᵀ) = mDᵀ := by rw [← Matrix.mul_assoc, mul_nonsing_inv M hInv, Matrix.one_mul]
  have h2 : mD * M⁻¹ * M * (M⁻¹ * mDᵀ) = mD * M⁻¹ * mDᵀ := by rw [Matrix.mul_assoc _ M, h1]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_assoc, h1]
  congr 1
  · rw [neg_add_cancel]
  · rw [nonsing_inv_mul M hInv, Matrix.mul_one]

/-- PP-21.2. `det 𝓜 = det M · det(-m_D M⁻¹ m_Dᵀ)`. -/
theorem seesawMassMatrix_det {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (mD : Matrix n k ℂ) (M : Matrix k k ℂ) (hInv : IsUnit M.det) :
    (seesawMassMatrix mD M).det = M.det * (seesawLightMass mD M).det := by
  let _ := M.invertibleOfIsUnitDet hInv
  rw [seesawMassMatrix, det_fromBlocks₂₂, invOf_eq_nonsing_inv, seesawLightMass, zero_sub]

/-! ### Proof of the unitary block diagonalization -/

/-- Distribute matrix products over sums and right-associate them. -/
macro "seesaw_mat_norm" : tactic => `(tactic| (simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
  Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one,
  transpose_add, transpose_sub, transpose_neg, transpose_one, transpose_mul, transpose_transpose,
  conjTranspose_add, conjTranspose_sub, conjTranspose_neg, conjTranspose_one, conjTranspose_mul,
  conjTranspose_conjTranspose, neg_neg, Matrix.zero_mul, Matrix.mul_zero] <;> try abel))

section blocks
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

private lemma unitary_blocks (B : Matrix n k ℂ) (K1 : Matrix n n ℂ) (K2 : Matrix k k ℂ)
    (hN1 : (1 + K1)ᴴ * (1 + B * Bᴴ) * (1 + K1) = 1) (hN2 : (1 + K2)ᴴ * (1 + Bᴴ * B) * (1 + K2) = 1) :
    (fromBlocks (1 + K1) (B * (1 + K2)) (-(Bᴴ * (1 + K1))) (1 + K2))ᴴ *
      fromBlocks (1 + K1) (B * (1 + K2)) (-(Bᴴ * (1 + K1))) (1 + K2) = 1 := by
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one]
  refine fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ hN1; seesaw_mat_norm
  · seesaw_mat_norm
  · seesaw_mat_norm
  · refine Eq.trans ?_ hN2; seesaw_mat_norm

/-- The congruence `Uᵀ 𝓜 U` with `U` built from the fixed point `Y` (`B = conj Y`). -/
private lemma congruence_blocks (mD Y : Matrix n k ℂ) (M : Matrix k k ℂ) (K1 : Matrix n n ℂ)
    (K2 : Matrix k k ℂ) (hSymm : Mᵀ = M) (hYM : Y * M = mD - Y * mDᵀ * Y.map star) :
    (fromBlocks (1 + K1) (Y.map star * (1 + K2)) (-(Yᵀ * (1 + K1))) (1 + K2))ᵀ *
        fromBlocks 0 mD mDᵀ M *
        fromBlocks (1 + K1) (Y.map star * (1 + K2)) (-(Yᵀ * (1 + K1))) (1 + K2) =
      fromBlocks ((1 + K1)ᵀ * (-(Y * mDᵀ) - Y * mDᵀ * Y.map star * Yᵀ) * (1 + K1)) 0 0
        ((1 + K2)ᵀ * (M + (Y.map star)ᵀ * mD + mDᵀ * Y.map star) * (1 + K2)) := by
  set B := Y.map star
  have hOff : mD - Y * mDᵀ * B - Y * M = 0 := by rw [hYM]; abel
  have hOffT : mDᵀ - Bᵀ * mD * Yᵀ - M * Yᵀ = 0 := by
    have := congrArg Matrix.transpose hOff
    simpa [transpose_sub, transpose_mul, hSymm, Matrix.mul_assoc] using this
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  refine fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
  · have h' : Y * (M * Yᵀ) = mD * Yᵀ - Y * (mDᵀ * (B * Yᵀ)) := by
      rw [← Matrix.mul_assoc, hYM]; seesaw_mat_norm
    calc _ = (1 + K1)ᵀ * (-(mD * Yᵀ) - Y * mDᵀ + Y * (M * Yᵀ)) * (1 + K1) := by seesaw_mat_norm
      _ = _ := by rw [h']; seesaw_mat_norm
  · calc _ = (1 + K1)ᵀ * (mD - Y * mDᵀ * B - Y * M) * (1 + K2) := by seesaw_mat_norm
      _ = 0 := by rw [hOff]; simp
  · calc _ = (1 + K2)ᵀ * (mDᵀ - Bᵀ * mD * Yᵀ - M * Yᵀ) * (1 + K1) := by seesaw_mat_norm
      _ = 0 := by rw [hOffT]; simp
  · seesaw_mat_norm

end blocks

section Frobenius

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

private lemma exists_fixed_closedBall {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (f : E → E)
    (r q : ℝ) (hq0 : 0 ≤ q) (hq : q < 1)
    (hMaps : ∀ x, ‖x‖ ≤ r → ‖f x‖ ≤ r)
    (hLip : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖f x - f y‖ ≤ q * ‖x - y‖) (hr : 0 ≤ r) :
    ∃ x, ‖x‖ ≤ r ∧ f x = x := by
  have hsf : Set.MapsTo f (Metric.closedBall 0 r) (Metric.closedBall 0 r) := by
    intro x hx; simpa using hMaps x (by simpa using hx)
  have hC : ContractingWith ⟨q, hq0⟩ (hsf.restrict f _ _) := by
    refine ⟨by exact_mod_cast hq, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hx := x.2; have hy := y.2
    simp only [Metric.mem_closedBall, dist_zero_right] at hx hy
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact hLip x y hx hy
  obtain ⟨y, hy, hfix, -⟩ := hC.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hsf
    (x := 0) (by simpa using hr) (edist_ne_top _ _)
  exact ⟨y, by simpa using hy, hfix⟩

section
variable {l m p : Type*} [Fintype l] [Fintype m] [Fintype p]

private lemma nmul (A : Matrix l m ℂ) (B : Matrix m p ℂ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  Matrix.frobenius_norm_mul A B

private lemma nmul3 (A : Matrix l m ℂ) (B : Matrix m p ℂ) {q : Type*} [Fintype q] (C : Matrix p q ℂ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (nmul _ _).trans (mul_le_mul_of_nonneg_right (nmul _ _) (norm_nonneg _))

private lemma nH (A : Matrix l m ℂ) : ‖Aᴴ‖ = ‖A‖ := Matrix.frobenius_norm_conjTranspose A
private lemma nT (A : Matrix l m ℂ) : ‖Aᵀ‖ = ‖A‖ := Matrix.frobenius_norm_transpose A
private lemma nC (A : Matrix l m ℂ) : ‖A.map star‖ = ‖A‖ :=
  Matrix.frobenius_norm_map_eq A star (fun a => norm_star a)
end

private lemma exists_normalizer {m : Type*} [Fintype m] [DecidableEq m] (H : Matrix m m ℂ)
    (hHerm : Hᴴ = H) (hSmall : ‖H‖ ≤ 1 / 4) :
    ∃ K : Matrix m m ℂ, ‖K‖ ≤ ‖H‖ ∧ Kᴴ = K ∧ (1 + K)ᴴ * (1 + H) * (1 + K) = 1 := by
  set h := ‖H‖ with hh
  have h0 : 0 ≤ h := norm_nonneg _
  let R : Matrix m m ℂ → Matrix m m ℂ := fun K => H + Kᴴ * K + Kᴴ * H + H * K + Kᴴ * H * K
  let f : Matrix m m ℂ → Matrix m m ℂ := fun K => -((1 / 2 : ℂ) • R K)
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hRb : ∀ K : Matrix m m ℂ, ‖R K‖ ≤ h + ‖K‖ * ‖K‖ + ‖K‖ * h + h * ‖K‖ + ‖K‖ * h * ‖K‖ := by
    intro K
    have e1 := nmul Kᴴ K; have e2 := nmul Kᴴ H; have e3 := nmul H K; have e4 := nmul3 Kᴴ H K
    rw [nH] at e1 e2 e4
    calc ‖R K‖ ≤ ‖H‖ + ‖Kᴴ * K‖ + ‖Kᴴ * H‖ + ‖H * K‖ + ‖Kᴴ * H * K‖ := by
          simp only [R]
          refine (norm_add_le _ _).trans ?_; gcongr
          refine (norm_add_le _ _).trans ?_; gcongr
          refine (norm_add_le _ _).trans ?_; gcongr
          exact norm_add_le _ _
      _ ≤ _ := by gcongr
  obtain ⟨K, hK, hfix⟩ := exists_fixed_closedBall f h (3 / 4) (by norm_num) (by norm_num)
    (fun K hK => by
      have hk0 : 0 ≤ ‖K‖ := norm_nonneg _
      simp only [f, norm_neg, norm_smul, hhalf]
      have := hRb K
      have hKh : ‖K‖ * ‖K‖ ≤ h * h := mul_self_le_mul_self hk0 hK
      nlinarith [mul_le_mul_of_nonneg_left hK h0, mul_le_mul hKh hK hk0 (by positivity)])
    (fun K L hK hL => by
      have hk0 : 0 ≤ ‖K‖ := norm_nonneg _
      have hl0 : 0 ≤ ‖L‖ := norm_nonneg _
      have hD : f K - f L = -((1 / 2 : ℂ) • ((K - L)ᴴ * K + Lᴴ * (K - L) + (K - L)ᴴ * H
          + H * (K - L) + ((K - L)ᴴ * H * K + Lᴴ * H * (K - L)))) := by
        show -((1 / 2 : ℂ) • R K) - -((1 / 2 : ℂ) • R L) = _
        rw [neg_sub_neg, ← smul_sub, ← smul_neg]; congr 1; simp only [R, conjTranspose_sub]; noncomm_ring
      rw [hD, norm_neg, norm_smul, hhalf]
      set d := ‖K - L‖
      have d0 : 0 ≤ d := norm_nonneg _
      have e1 := nmul (K - L)ᴴ K; have e2 := nmul Lᴴ (K - L); have e3 := nmul (K - L)ᴴ H
      have e4 := nmul H (K - L); have e5 := nmul3 (K - L)ᴴ H K; have e6 := nmul3 Lᴴ H (K - L)
      rw [nH] at e1 e2 e3 e5 e6
      have hsum : ‖(K - L)ᴴ * K + Lᴴ * (K - L) + (K - L)ᴴ * H + H * (K - L) +
          ((K - L)ᴴ * H * K + Lᴴ * H * (K - L))‖ ≤ d * h + h * d + d * h + h * d + (d * h * h + h * h * d) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
        · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · exact e1.trans (mul_le_mul_of_nonneg_left hK d0)
              · exact e2.trans (mul_le_mul_of_nonneg_right hL d0)
            · exact e3
          · exact e4
        · exact e5.trans (mul_le_mul_of_nonneg_left hK (by positivity))
        · exact e6.trans (by gcongr)
      nlinarith [mul_nonneg d0 h0, mul_nonneg (mul_nonneg d0 h0) h0])
    h0
  have hRH : (R K)ᴴ = R K := by
    simp only [R, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, hHerm]
    noncomm_ring
  have hKH : Kᴴ = K := by
    rw [← hfix]; simp only [f, conjTranspose_neg, conjTranspose_smul, hRH]; congr 2; norm_num
  refine ⟨K, hK, hKH, ?_⟩
  have h2 : (2 : ℂ) • K = -R K := by
    conv_lhs => rw [← hfix]
    simp only [f, smul_neg, smul_smul]; norm_num
  rw [conjTranspose_add, conjTranspose_one, hKH]
  have h2' : K + K = -R K := by rw [← h2, two_smul]
  have : (1 + K) * (1 + H) * (1 + K) = 1 + (K + K + R K) := by
    simp only [R, hKH]; noncomm_ring
  rw [this, h2']; simp

private lemma frobNorm_eq {m p : Type*} [Fintype m] [Fintype p] (A : Matrix m p ℂ) : frobNorm A = ‖A‖ := by
  rw [frobNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

private lemma sandwich_bound {m : Type*} [Fintype m] [DecidableEq m] (K T S : Matrix m m ℂ) :
    ‖(1 + K)ᵀ * T * (1 + K) - S‖ ≤ ‖T - S‖ + ‖T‖ * (2 * ‖K‖ + ‖K‖ ^ 2) := by
  have hE : (1 + K)ᵀ * T * (1 + K) - S = (T - S) + (Kᵀ * T + T * K + Kᵀ * T * K) := by
    rw [transpose_add, transpose_one]; noncomm_ring
  rw [hE]
  have e1 := nmul Kᵀ T; have e2 := nmul T K; have e3 := nmul3 Kᵀ T K
  rw [nT] at e1 e3
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  nlinarith [norm_nonneg T, norm_nonneg K]

private lemma nmul4 {l m p q r : Type*} [Fintype l] [Fintype m] [Fintype p] [Fintype q] [Fintype r]
    (A : Matrix l m ℂ) (B : Matrix m p ℂ) (C : Matrix p q ℂ) (E : Matrix q r ℂ) :
    ‖A * B * C * E‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖E‖ :=
  (nmul _ _).trans (mul_le_mul_of_nonneg_right (nmul3 _ _ _) (norm_nonneg _))

private lemma mixing_bound {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (mD : Matrix n k ℂ) (M : Matrix k k ℂ) (Y : Matrix n k ℂ) :
    ‖Y * mDᵀ * Y.map star * M⁻¹‖ ≤ ‖Y‖ ^ 2 * (‖mD‖ * ‖M⁻¹‖) := by
  have h4 := nmul4 Y mDᵀ (Y.map star) M⁻¹
  rw [nT, nC] at h4
  exact h4.trans (le_of_eq (by ring))

/-- The light block: `‖N₁ᵀ T₁ N₁ - (-m_D M⁻¹ m_Dᵀ)‖ ≤ 35 ε³ δ`. -/
private lemma light_block_bound {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (mD Y : Matrix n k ℂ) (M : Matrix k k ℂ) (δ ε : ℝ) (hδ : δ = ‖mD‖)
    (δ0 : 0 ≤ δ) (ε0 : 0 ≤ ε) (hε2 : ε ^ 2 ≤ 1 / 16) (hY : ‖Y‖ ≤ 2 * ε)
    (hY3 : ‖Y‖ ^ 3 ≤ (2 * ε) ^ 3) (hYd : ‖Y - mD * M⁻¹‖ ≤ 4 * ε ^ 3) (K1 : Matrix n n ℂ)
    (hk1' : 2 * ‖K1‖ + ‖K1‖ ^ 2 ≤ 9 * ε ^ 2) :
    ‖(1 + K1)ᵀ * (-(Y * mDᵀ) - Y * mDᵀ * Y.map star * Yᵀ) * (1 + K1) - seesawLightMass mD M‖ ≤
      35 * ε ^ 3 * δ := by
  refine (sandwich_bound K1 _ _).trans ?_
  have hTS : -(Y * mDᵀ) - Y * mDᵀ * Y.map star * Yᵀ - seesawLightMass mD M =
      -((Y - mD * M⁻¹) * mDᵀ) - Y * mDᵀ * Y.map star * Yᵀ := by
    simp only [seesawLightMass]; seesaw_mat_norm
  rw [hTS]
  have a1 := nmul (Y - mD * M⁻¹) mDᵀ
  have a2 := nmul4 Y mDᵀ (Y.map star) Yᵀ
  have a3 := nmul Y mDᵀ
  rw [nT, ← hδ] at a1 a3; rw [nT, nC, nT, ← hδ] at a2
  have hc : ‖Y‖ * δ * ‖Y‖ * ‖Y‖ ≤ 8 * ε ^ 3 * δ := by
    nlinarith [mul_le_mul_of_nonneg_right hY3 δ0]
  have hTSb : ‖-((Y - mD * M⁻¹) * mDᵀ) - Y * mDᵀ * Y.map star * Yᵀ‖ ≤ 12 * ε ^ 3 * δ := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_neg]
    nlinarith [mul_le_mul_of_nonneg_right hYd δ0]
  have hTb : ‖-(Y * mDᵀ) - Y * mDᵀ * Y.map star * Yᵀ‖ ≤ 5 / 2 * ε * δ := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_neg]
    have : 8 * ε ^ 3 * δ ≤ 1 / 2 * ε * δ := by
      have := mul_le_mul_of_nonneg_right hε2 (mul_nonneg ε0 δ0); nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hY δ0]
  calc _ ≤ 12 * ε ^ 3 * δ + 5 / 2 * ε * δ * (9 * ε ^ 2) :=
        add_le_add hTSb (mul_le_mul hTb hk1' (by positivity) (by positivity))
    _ ≤ 35 * ε ^ 3 * δ := by nlinarith [mul_nonneg (pow_nonneg ε0 3) δ0]


/-- The heavy block: `‖N₂ᵀ T₂ N₂ - M‖ ≤ 7 ε δ + 9 ‖M‖ ε²`. -/
private lemma heavy_block_bound {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (mD Y : Matrix n k ℂ) (M : Matrix k k ℂ) (δ ε : ℝ) (hδ : δ = ‖mD‖)
    (δ0 : 0 ≤ δ) (ε0 : 0 ≤ ε) (hε2 : ε ^ 2 ≤ 1 / 16) (hY : ‖Y‖ ≤ 2 * ε)
    (K2 : Matrix k k ℂ) (hk2' : 2 * ‖K2‖ + ‖K2‖ ^ 2 ≤ 9 * ε ^ 2) :
    ‖(1 + K2)ᵀ * (M + (Y.map star)ᵀ * mD + mDᵀ * Y.map star) * (1 + K2) - M‖ ≤
      7 * ε * δ + 9 * ‖M‖ * ε ^ 2 := by
  refine (sandwich_bound K2 _ _).trans ?_
  have hTS : M + (Y.map star)ᵀ * mD + mDᵀ * Y.map star - M =
      (Y.map star)ᵀ * mD + mDᵀ * Y.map star := by abel
  rw [hTS]
  have a1 := nmul (Y.map star)ᵀ mD
  have a2 := nmul mDᵀ (Y.map star)
  rw [nT, nC, ← hδ] at a1; rw [nT, nC, ← hδ] at a2
  have hTSb : ‖(Y.map star)ᵀ * mD + mDᵀ * Y.map star‖ ≤ 4 * ε * δ := by
    refine (norm_add_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hY δ0]
  have hTb : ‖M + (Y.map star)ᵀ * mD + mDᵀ * Y.map star‖ ≤ ‖M‖ + 4 * ε * δ := by
    rw [add_assoc]; exact (norm_add_le _ _).trans (by linarith)
  have hM0 : 0 ≤ ‖M‖ := norm_nonneg _
  calc _ ≤ 4 * ε * δ + (‖M‖ + 4 * ε * δ) * (9 * ε ^ 2) :=
        add_le_add hTSb (mul_le_mul hTb hk2' (by positivity) (by positivity))
    _ ≤ 7 * ε * δ + 9 * ‖M‖ * ε ^ 2 := by
        have := mul_le_mul_of_nonneg_right hε2 (mul_nonneg ε0 δ0); nlinarith


/-- Step 1: the mixing block `Y = conj B` solves `Y = (m_D - Y m_Dᵀ conj Y) M⁻¹` with
`‖Y‖ ≤ 2ε` (Banach fixed point, contraction constant `1/4`). -/
private lemma exists_seesaw_mixing {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (mD : Matrix n k ℂ) (M : Matrix k k ℂ) (hSmall : ‖mD‖ * ‖M⁻¹‖ ≤ 1 / 4) :
    ∃ Y : Matrix n k ℂ, ‖Y‖ ≤ 2 * (‖mD‖ * ‖M⁻¹‖) ∧ (mD - Y * mDᵀ * Y.map star) * M⁻¹ = Y := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖mD‖ := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ‖M⁻¹‖ := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = δ * μ := ⟨_, rfl⟩
  rw [← hδ, ← hμ, ← hε] at hSmall
  rw [← hδ, ← hμ, ← hε]
  have δ0 : 0 ≤ δ := hδ ▸ norm_nonneg _
  have μ0 : 0 ≤ μ := hμ ▸ norm_nonneg _
  have ε0 : 0 ≤ ε := hε ▸ mul_nonneg δ0 μ0
  let F : Matrix n k ℂ → Matrix n k ℂ := fun Y => (mD - Y * mDᵀ * Y.map star) * M⁻¹
  have hFb : ∀ Y : Matrix n k ℂ, ‖Y * mDᵀ * Y.map star * M⁻¹‖ ≤ ‖Y‖ ^ 2 * ε := fun Y =>
    (mixing_bound mD M Y).trans (le_of_eq (by rw [hε, hδ, hμ]))
  obtain ⟨Y, hY, hYfix⟩ := exists_fixed_closedBall F (2 * ε) (1 / 4) (by norm_num) (by norm_num)
    (fun Y hY => by
      have e1 := nmul mD M⁻¹
      rw [← hδ, ← hμ, ← hε] at e1
      have hFY : F Y = mD * M⁻¹ - Y * mDᵀ * Y.map star * M⁻¹ := by simp only [F]; seesaw_mat_norm
      rw [hFY]
      refine (norm_sub_le _ _).trans ?_
      have := hFb Y
      have hY2 : ‖Y‖ ^ 2 ≤ (2 * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hY 2
      nlinarith [mul_le_mul_of_nonneg_right hY2 ε0])
    (fun Y Z hY hZ => by
      have hms : (Y - Z).map star = Y.map star - Z.map star := by ext i j; simp
      have hD : F Y - F Z = -(((Y - Z) * mDᵀ * Y.map star + Z * mDᵀ * (Y - Z).map star) * M⁻¹) := by
        rw [hms]; show (mD - Y * mDᵀ * Y.map star) * M⁻¹ - (mD - Z * mDᵀ * Z.map star) * M⁻¹ = _
        seesaw_mat_norm
      rw [hD, norm_neg]
      obtain ⟨d, hd⟩ : ∃ d, d = ‖Y - Z‖ := ⟨_, rfl⟩
      have d0 : 0 ≤ d := hd ▸ norm_nonneg _
      have e0 := nmul ((Y - Z) * mDᵀ * Y.map star + Z * mDᵀ * (Y - Z).map star) M⁻¹
      have e1 := nmul3 (Y - Z) mDᵀ (Y.map star)
      have e2 := nmul3 Z mDᵀ ((Y - Z).map star)
      rw [nT, nC] at e1 e2
      rw [← hμ] at e0
      rw [← hd, ← hδ] at e1 e2
      have hs := norm_add_le ((Y - Z) * mDᵀ * Y.map star) (Z * mDᵀ * (Y - Z).map star)
      have b1 : ‖(Y - Z) * mDᵀ * Y.map star‖ ≤ d * δ * (2 * ε) :=
        e1.trans (mul_le_mul_of_nonneg_left hY (by positivity))
      have b2 : ‖Z * mDᵀ * (Y - Z).map star‖ ≤ (2 * ε) * δ * d :=
        e2.trans (by gcongr)
      have hsum : ‖(Y - Z) * mDᵀ * Y.map star + Z * mDᵀ * (Y - Z).map star‖ * μ
          ≤ 4 * ε * ε * d := by
        calc _ ≤ (d * δ * (2 * ε) + (2 * ε) * δ * d) * μ := by
              gcongr; exact hs.trans (add_le_add b1 b2)
          _ = 4 * ε * ε * d := by rw [hε]; ring
      have : 4 * ε * ε * d ≤ 1 / 4 * d := by
        have : 4 * ε * ε ≤ 1 / 4 := by nlinarith
        exact mul_le_mul_of_nonneg_right this d0
      linarith)
    (by positivity)
  exact ⟨Y, hY, hYfix⟩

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
  simp only [frobNorm_eq] at hSmall ⊢
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖mD‖ := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ‖M⁻¹‖ := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = δ * μ := ⟨_, rfl⟩
  rw [← hδ, ← hμ, ← hε] at hSmall
  rw [← hδ, ← hμ, ← hε]
  have δ0 : 0 ≤ δ := hδ ▸ norm_nonneg _
  have μ0 : 0 ≤ μ := hμ ▸ norm_nonneg _
  have ε0 : 0 ≤ ε := hε ▸ mul_nonneg δ0 μ0
  have hFb : ∀ Y : Matrix n k ℂ, ‖Y * mDᵀ * Y.map star * M⁻¹‖ ≤ ‖Y‖ ^ 2 * ε := fun Y =>
    (mixing_bound mD M Y).trans (le_of_eq (by rw [hε, hδ, hμ]))
  obtain ⟨Y, hY, hYfix⟩ := exists_seesaw_mixing mD M (by rw [← hδ, ← hμ, ← hε]; exact hSmall)
  rw [← hδ, ← hμ, ← hε] at hY
  have hBn : ‖Y.map star‖ = ‖Y‖ := nC Y
  have hBH : (Y.map star)ᴴ = Yᵀ := by ext i j; simp [conjTranspose_apply]
  have hYM : Y * M = mD - Y * mDᵀ * Y.map star := by
    conv_lhs => rw [← hYfix]
    simp only [Matrix.mul_assoc, nonsing_inv_mul M hInv, Matrix.mul_one]
  have hYdiff : Y - mD * M⁻¹ = -(Y * mDᵀ * Y.map star * M⁻¹) := by
    conv_lhs => rw [← hYfix]
    seesaw_mat_norm
  have hY2 : ‖Y‖ ^ 2 ≤ (2 * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hY 2
  have hY3 : ‖Y‖ ^ 3 ≤ (2 * ε) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hY 3
  have hYd : ‖Y - mD * M⁻¹‖ ≤ 4 * ε ^ 3 := by
    rw [hYdiff, norm_neg]
    nlinarith [hFb Y, mul_le_mul_of_nonneg_right hY2 ε0]
  -- Step 2: normalizers.
  have hε2 : ε ^ 2 ≤ 1 / 16 := by nlinarith
  have hH1 : ‖Y.map star * (Y.map star)ᴴ‖ ≤ 4 * ε ^ 2 := by
    have := nmul (Y.map star) (Y.map star)ᴴ; rw [nH, hBn] at this; nlinarith
  have hH2 : ‖(Y.map star)ᴴ * Y.map star‖ ≤ 4 * ε ^ 2 := by
    have := nmul (Y.map star)ᴴ (Y.map star); rw [nH, hBn] at this; nlinarith
  obtain ⟨K1, hK1, -, hN1⟩ := exists_normalizer (Y.map star * (Y.map star)ᴴ)
    (by rw [conjTranspose_mul, conjTranspose_conjTranspose]) (by linarith)
  obtain ⟨K2, hK2, -, hN2⟩ := exists_normalizer ((Y.map star)ᴴ * Y.map star)
    (by rw [conjTranspose_mul, conjTranspose_conjTranspose]) (by linarith)
  have hk1 : ‖K1‖ ≤ 4 * ε ^ 2 := hK1.trans hH1
  have hk2 : ‖K2‖ ≤ 4 * ε ^ 2 := hK2.trans hH2
  have hk1' : 2 * ‖K1‖ + ‖K1‖ ^ 2 ≤ 9 * ε ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hk1 2; nlinarith
  have hk2' : 2 * ‖K2‖ + ‖K2‖ ^ 2 ≤ 9 * ε ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hk2 2; nlinarith
  -- Step 3: the unitary and the blocks.
  have hU := unitary_blocks (Y.map star) K1 K2 hN1 hN2
  rw [hBH] at hU
  refine ⟨_, _, _, (mem_unitaryGroup_iff').2 hU, congruence_blocks mD Y M K1 K2 hSymm hYM,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (light_block_bound mD Y M δ ε hδ δ0 ε0 hε2 hY hY3 hYd K1 hk1').trans (le_of_eq ?_)
    rw [hε]; ring
  · refine (heavy_block_bound mD Y M δ ε hδ δ0 ε0 hε2 hY K2 hk2').trans (le_of_eq ?_)
    rw [hε]; ring
  · simp only [toBlocks_fromBlocks₁₁, add_sub_cancel_left]; exact hk1.trans (le_of_eq rfl)
  · simp only [toBlocks_fromBlocks₂₂, add_sub_cancel_left]; exact hk2.trans (le_of_eq rfl)
  · simp only [toBlocks_fromBlocks₁₂]
    have hE : Y.map star * (1 + K2) - (mD * M⁻¹).map star =
        (Y - mD * M⁻¹).map star + Y.map star * K2 := by
      have : (Y - mD * M⁻¹).map star = Y.map star - (mD * M⁻¹).map star := by
        ext i j; simp only [Matrix.map_apply, Matrix.sub_apply, star_sub]
      rw [this]; seesaw_mat_norm
    rw [hE]
    have a1 := nmul (Y.map star) K2
    rw [hBn] at a1
    refine (norm_add_le _ _).trans ?_
    rw [nC]
    nlinarith [mul_le_mul hY hk2 (norm_nonneg _) (by positivity)]
  · simp only [toBlocks_fromBlocks₂₁]
    have hE : -(Yᵀ * (1 + K1)) + (mD * M⁻¹)ᵀ = -((Y - mD * M⁻¹)ᵀ) - Yᵀ * K1 := by
      seesaw_mat_norm
    rw [hE]
    have a1 := nmul Yᵀ K1
    rw [nT] at a1
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, nT]
    nlinarith [mul_le_mul hY hk1 (norm_nonneg _) (by positivity)]

/-- The Frobenius norm of a `1 × 1` matrix is the modulus of its entry. -/
theorem frobNorm_unit (a : ℂ) : frobNorm (of fun _ _ => a : Matrix Unit Unit ℂ) = ‖a‖ := by
  simp [frobNorm, Real.sqrt_sq (norm_nonneg a)]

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
  have hMpos : 0 < ‖Mh‖ := norm_pos_iff.2 hM
  have hInvEq : (of fun _ _ => Mh : Matrix Unit Unit ℂ)⁻¹ = of fun _ _ => Mh⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; simp [Matrix.mul_apply, inv_mul_cancel₀ hM]
  have hDet : IsUnit (of fun _ _ => Mh : Matrix Unit Unit ℂ).det := by
    simpa [Matrix.det_unique] using hM
  have hSymm : (of fun _ _ => Mh : Matrix Unit Unit ℂ)ᵀ = of fun _ _ => Mh := by ext; simp
  have hNorms : frobNorm (of fun _ _ => m : Matrix Unit Unit ℂ) *
      frobNorm (of fun _ _ => Mh : Matrix Unit Unit ℂ)⁻¹ = ‖m‖ / ‖Mh‖ := by
    rw [hInvEq, frobNorm_unit, frobNorm_unit, norm_inv, div_eq_mul_inv]
  obtain ⟨U, mL, mH, hU, hBlocks, hL, hH, -⟩ := seesaw_takagi_block (n := Unit) (k := Unit) (of fun _ _ => m) _ hSymm hDet
    (by rw [hNorms, div_le_iff₀ hMpos]; linarith)
  have hmL : mL = of fun _ _ => mL () () := by ext i j; rfl
  have hmH : mH = of fun _ _ => mH () () := by ext i j; rfl
  refine ⟨U, mL () (), mH () (), hU, by rw [hBlocks, ← hmL, ← hmH], ?_, ?_⟩
  · have hE : mL - seesawLightMass (of fun _ _ => m : Matrix Unit Unit ℂ) (of fun _ _ => Mh) =
        of fun _ _ => mL () () - -(m ^ 2 / Mh) := by
      ext i j; simp [seesawLightMass, hInvEq, Matrix.mul_apply, div_eq_mul_inv]; ring
    rw [hE, frobNorm_unit, hInvEq, frobNorm_unit, frobNorm_unit, norm_inv] at hL
    calc _ ≤ _ := hL
      _ = _ := by field_simp
  · have hE : mH - (of fun _ _ => Mh : Matrix Unit Unit ℂ) = of fun _ _ => mH () () - Mh := by
      ext i j; simp
    rw [hE, frobNorm_unit, hInvEq, frobNorm_unit, frobNorm_unit, frobNorm_unit, norm_inv] at hH
    calc _ ≤ _ := hH
      _ = _ := by field_simp; ring

end Frobenius

end Coelestis.ParticlePhysics
