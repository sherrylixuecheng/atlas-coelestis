import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# PP-20 · Landau–Yang theorem: a massive spin-1 particle cannot decay into two photons (proof)

Proofs of the statements in `CoelestisStatements/ParticlePhysics/LandauYang.lean`, under the
same names and with the same definitions.

Proof sketch:
1. (PP-20.1) For `k = e_z`, expand the trilinear amplitude in the standard basis: with transverse
   photon polarizations only the twelve components `T a b c = M e_z (e a) (e b) (e c)` with
   `b, c ∈ {x, y}` contribute. The quarter turn about `z` sends `e_x ↦ e_y`, `e_y ↦ -e_x`,
   `e_z ↦ e_z`; applied twice it multiplies every component with three transverse indices by
   `(-1)³`, so `T a b c = 0` for `a ∈ {x, y}`. The half turn about `x` sends `e_z ↦ -e_z` and,
   combined with Bose symmetry, gives `T z b c = -T z b c` for `b = c` and `T z x y = T z y x`,
   while the quarter turn gives `T z x y = -T z y x`. Hence all twelve components vanish.
2. (PP-20.2) For a unit `k` choose a unit `u ⊥ k` and take the rotation with rows
   `u, k × u, k`; its rows are orthonormal, its determinant is `|u|²|k|² - (u·k)² = 1`, and it
   sends `k` to `e_z`.
3. (PP-20.3) Rotation covariance carries the amplitude at `k` to the amplitude at `e_z`, real
   rotations preserve transversality, and step 1 applies.

Catalogue propositions PP-20.1 to PP-20.3.
-/

namespace Coelestis.ParticlePhysics

open Matrix

/-! ### Definitions -/

/-- Action of a real `3 × 3` matrix (a rotation) on a complex polarization vector. -/
def lyRotate (R : Matrix (Fin 3) (Fin 3) ℝ) (ε : Fin 3 → ℂ) : Fin 3 → ℂ :=
  R.map (Complex.ofRealHom : ℝ →+* ℂ) *ᵥ ε

/-- A complex polarization vector `ε` is transverse to the real direction `k`: `k · ε = 0`
(bilinear, no complex conjugation). -/
def LyTransverse (k : Fin 3 → ℝ) (ε : Fin 3 → ℂ) : Prop :=
  (fun i => (k i : ℂ)) ⬝ᵥ ε = 0

/-- A two-photon decay amplitude of a spin-1 particle at rest: for each direction `k` of the
first photon (the second photon moves along `-k`), a complex trilinear form
`M k ε ε₁ ε₂` in the spin-1 polarization `ε ∈ ℂ³` and the photon polarizations `ε₁, ε₂ ∈ ℂ³`. -/
abbrev LyAmplitude : Type :=
  (Fin 3 → ℝ) → (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] ℂ

/-- Rotation covariance: rotating the photon direction and all three polarization vectors by the
same proper rotation leaves the amplitude unchanged, for unit `k` and transverse photon
polarizations. -/
def LyRotationCovariant (M : LyAmplitude) : Prop :=
  ∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ k : Fin 3 → ℝ, k ⬝ᵥ k = 1 →
    ∀ ε ε₁ ε₂ : Fin 3 → ℂ, LyTransverse k ε₁ → LyTransverse k ε₂ →
      M (R *ᵥ k) (lyRotate R ε) (lyRotate R ε₁) (lyRotate R ε₂) = M k ε ε₁ ε₂

/-- Bose symmetry: exchanging the two photons, `(k, ε₁) ↔ (-k, ε₂)`, leaves the amplitude
unchanged, for unit `k` and transverse photon polarizations. -/
def LyBoseSymmetric (M : LyAmplitude) : Prop :=
  ∀ k : Fin 3 → ℝ, k ⬝ᵥ k = 1 →
    ∀ ε ε₁ ε₂ : Fin 3 → ℂ, LyTransverse k ε₁ → LyTransverse k ε₂ →
      M (-k) ε ε₂ ε₁ = M k ε ε₁ ε₂

/-- The unit vector along `z`. -/
def lyEz : Fin 3 → ℝ := ![0, 0, 1]

/-- The rotation by `π/2` about the `z` axis: `e_x ↦ e_y`, `e_y ↦ -e_x`, `e_z ↦ e_z`. -/
def lyQuarterTurnZ : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

/-- The rotation by `π` about the `x` axis: `e_x ↦ e_x`, `e_y ↦ -e_y`, `e_z ↦ -e_z`. -/
def lyHalfTurnX : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]

/-! ### Elementary facts -/

theorem lyQuarterTurnZ_mem : lyQuarterTurnZ ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lyQuarterTurnZ, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [lyQuarterTurnZ, Matrix.det_fin_three]

theorem lyHalfTurnX_mem : lyHalfTurnX ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lyHalfTurnX, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [lyHalfTurnX, Matrix.det_fin_three]

theorem lyQuarterTurnZ_ez : lyQuarterTurnZ *ᵥ lyEz = lyEz := by
  ext i
  fin_cases i <;> simp [lyQuarterTurnZ, lyEz, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem lyHalfTurnX_ez : lyHalfTurnX *ᵥ lyEz = -lyEz := by
  ext i
  fin_cases i <;> simp [lyHalfTurnX, lyEz, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem lyEz_unit : lyEz ⬝ᵥ lyEz = 1 := by
  simp [lyEz, dotProduct, Fin.sum_univ_three]

theorem lyTransverse_ez_iff (ε : Fin 3 → ℂ) : LyTransverse lyEz ε ↔ ε 2 = 0 := by
  simp [LyTransverse, lyEz, dotProduct, Fin.sum_univ_three]

/-- Proper and improper orthogonal real matrices preserve transversality. -/
theorem lyTransverse_rotate {R : Matrix (Fin 3) (Fin 3) ℝ} (hOrth : Rᵀ * R = 1)
    (k : Fin 3 → ℝ) (ε : Fin 3 → ℂ) :
    LyTransverse (R *ᵥ k) (lyRotate R ε) ↔ LyTransverse k ε := by
  have hCast : (fun i => (((R *ᵥ k) i : ℝ) : ℂ)) =
      R.map (Complex.ofRealHom : ℝ →+* ℂ) *ᵥ (fun i => (k i : ℂ)) := by
    ext i
    exact RingHom.map_mulVec Complex.ofRealHom R k i
  have hOrthC : (R.map (Complex.ofRealHom : ℝ →+* ℂ))ᵀ * R.map (Complex.ofRealHom : ℝ →+* ℂ)
      = 1 := by
    rw [← transpose_map, ← Matrix.map_mul, hOrth, Matrix.map_one _ (map_zero _) (map_one _)]
  unfold LyTransverse lyRotate
  rw [hCast, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hOrthC, vecMul_one]

/-! ### PP-20.1: the amplitude vanishes for photons along the `z` axis -/

/-- Standard basis vector of `ℂ³`, in the form used by `LinearMap.pi_apply_eq_sum_univ`. -/
private def lyE (a : Fin 3) : Fin 3 → ℂ := fun j => if a = j then 1 else 0

private lemma lyE_two_zero {a : Fin 3} (ha : a ≠ 2) : lyE a 2 = 0 := by
  simp [lyE, ha]

private lemma quarter_e0 : lyRotate lyQuarterTurnZ (lyE 0) = lyE 1 := by
  ext i
  fin_cases i <;> simp [lyRotate, lyQuarterTurnZ, lyE, Matrix.mulVec, dotProduct,
    ]

private lemma quarter_e1 : lyRotate lyQuarterTurnZ (lyE 1) = -lyE 0 := by
  ext i
  fin_cases i <;> simp [lyRotate, lyQuarterTurnZ, lyE, Matrix.mulVec, dotProduct,
    ]

private lemma quarter_e2 : lyRotate lyQuarterTurnZ (lyE 2) = lyE 2 := by
  ext i
  fin_cases i <;> simp [lyRotate, lyQuarterTurnZ, lyE, Matrix.mulVec, dotProduct,
    ]

private lemma half_e0 : lyRotate lyHalfTurnX (lyE 0) = lyE 0 := by
  ext i
  fin_cases i <;> simp [lyRotate, lyHalfTurnX, lyE, Matrix.mulVec, dotProduct,
    ]

private lemma half_e1 : lyRotate lyHalfTurnX (lyE 1) = -lyE 1 := by
  ext i
  fin_cases i <;> simp [lyRotate, lyHalfTurnX, lyE, Matrix.mulVec, dotProduct,
    ]

private lemma half_e2 : lyRotate lyHalfTurnX (lyE 2) = -lyE 2 := by
  ext i
  fin_cases i <;> simp [lyRotate, lyHalfTurnX, lyE, Matrix.mulVec, dotProduct,
    ]

/-- Trilinear expansion in the standard basis. -/
private lemma tri_expand (N : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] ℂ)
    (ε ε₁ ε₂ : Fin 3 → ℂ) :
    N ε ε₁ ε₂ = ∑ a, ∑ b, ∑ c, ε a * ε₁ b * ε₂ c * N (lyE a) (lyE b) (lyE c) := by
  conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ N ε]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ (N _) ε₁]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ (N _ _) ε₂]
  simp only [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, ← mul_assoc]; rfl

/-- **PP-20.1.** For photons along `±e_z`, invariance under the quarter turn about `z`, covariance
under the half turn about `x` (which reverses `e_z`) and Bose symmetry force the amplitude to
vanish on transverse photon polarizations. -/
theorem landauYang_zAxis (M : LyAmplitude)
    (hTurn : ∀ ε ε₁ ε₂ : Fin 3 → ℂ, LyTransverse lyEz ε₁ → LyTransverse lyEz ε₂ →
      M lyEz (lyRotate lyQuarterTurnZ ε) (lyRotate lyQuarterTurnZ ε₁)
        (lyRotate lyQuarterTurnZ ε₂) = M lyEz ε ε₁ ε₂)
    (hFlip : ∀ ε ε₁ ε₂ : Fin 3 → ℂ, LyTransverse lyEz ε₁ → LyTransverse lyEz ε₂ →
      M (-lyEz) (lyRotate lyHalfTurnX ε) (lyRotate lyHalfTurnX ε₁)
        (lyRotate lyHalfTurnX ε₂) = M lyEz ε ε₁ ε₂)
    (hBose : ∀ ε ε₁ ε₂ : Fin 3 → ℂ, LyTransverse lyEz ε₁ → LyTransverse lyEz ε₂ →
      M (-lyEz) ε ε₂ ε₁ = M lyEz ε ε₁ ε₂)
    (ε ε₁ ε₂ : Fin 3 → ℂ) (hTrans₁ : LyTransverse lyEz ε₁) (hTrans₂ : LyTransverse lyEz ε₂) :
    M lyEz ε ε₁ ε₂ = 0 := by
  have t0 : LyTransverse lyEz (lyE 0) := (lyTransverse_ez_iff _).2 (lyE_two_zero (by decide))
  have t1 : LyTransverse lyEz (lyE 1) := (lyTransverse_ez_iff _).2 (lyE_two_zero (by decide))
  -- quarter-turn relations
  have q := fun a b c (hb : LyTransverse lyEz (lyE b)) (hc : LyTransverse lyEz (lyE c)) =>
    hTurn (lyE a) (lyE b) (lyE c) hb hc
  have f := fun a b c (hb : LyTransverse lyEz (lyE b)) (hc : LyTransverse lyEz (lyE c)) =>
    hFlip (lyE a) (lyE b) (lyE c) hb hc
  have s := fun a b c (hb : LyTransverse lyEz (lyE b)) (hc : LyTransverse lyEz (lyE c)) =>
    hBose (lyE a) (lyE b) (lyE c) hb hc
  have q000 := q 0 0 0 t0 t0
  have q111 := q 1 1 1 t1 t1
  have q001 := q 0 0 1 t0 t1
  have q110 := q 1 1 0 t1 t0
  have q010 := q 0 1 0 t1 t0
  have q101 := q 1 0 1 t0 t1
  have q100 := q 1 0 0 t0 t0
  have q011 := q 0 1 1 t1 t1
  have q201 := q 2 0 1 t0 t1
  have f200 := f 2 0 0 t0 t0
  have f211 := f 2 1 1 t1 t1
  have f201 := f 2 0 1 t0 t1
  have s200 := s 2 0 0 t0 t0
  have s211 := s 2 1 1 t1 t1
  have s210 := s 2 1 0 t1 t0
  simp only [quarter_e0, quarter_e1, quarter_e2, half_e0, half_e1, half_e2, map_neg,
    LinearMap.neg_apply, neg_neg] at q000 q111 q001 q110 q010 q101 q100 q011 q201 f200 f211 f201
  have z000 : M lyEz (lyE 0) (lyE 0) (lyE 0) = 0 := by linear_combination -(q000 + q111) / 2
  have z111 : M lyEz (lyE 1) (lyE 1) (lyE 1) = 0 := by linear_combination (q000 - q111) / 2
  have z001 : M lyEz (lyE 0) (lyE 0) (lyE 1) = 0 := by linear_combination (q110 - q001) / 2
  have z110 : M lyEz (lyE 1) (lyE 1) (lyE 0) = 0 := by linear_combination (-q110 - q001) / 2
  have z010 : M lyEz (lyE 0) (lyE 1) (lyE 0) = 0 := by linear_combination (q101 - q010) / 2
  have z101 : M lyEz (lyE 1) (lyE 0) (lyE 1) = 0 := by linear_combination (-q101 - q010) / 2
  have z100 : M lyEz (lyE 1) (lyE 0) (lyE 0) = 0 := by linear_combination (q011 - q100) / 2
  have z011 : M lyEz (lyE 0) (lyE 1) (lyE 1) = 0 := by linear_combination (-q011 - q100) / 2
  have z200 : M lyEz (lyE 2) (lyE 0) (lyE 0) = 0 := by linear_combination -(f200 + s200) / 2
  have z211 : M lyEz (lyE 2) (lyE 1) (lyE 1) = 0 := by linear_combination -(f211 + s211) / 2
  have z210 : M lyEz (lyE 2) (lyE 1) (lyE 0) = 0 := by
    linear_combination (f201 - s210 - q201) / 2
  have z201 : M lyEz (lyE 2) (lyE 0) (lyE 1) = 0 := by
    linear_combination -(f201 - s210 + q201) / 2
  have e₁2 : ε₁ 2 = 0 := (lyTransverse_ez_iff _).1 hTrans₁
  have e₂2 : ε₂ 2 = 0 := (lyTransverse_ez_iff _).1 hTrans₂
  rw [tri_expand]
  simp only [Fin.sum_univ_three, e₁2, e₂2, z000, z111, z001, z110, z010, z101, z100, z011,
    z200, z211, z210, z201]
  ring

/-! ### PP-20.2: every unit direction can be rotated to the `z` axis -/

/-- **PP-20.2.** For every unit vector `k ∈ ℝ³` there is a proper rotation sending `k` to `e_z`. -/
theorem exists_rotation_to_ez (k : Fin 3 → ℝ) (hUnit : k ⬝ᵥ k = 1) :
    ∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ, R *ᵥ k = lyEz := by
  obtain ⟨u, hu, huk⟩ : ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ u ⬝ᵥ k = 0 := by
    by_cases h : k 0 = 0 ∧ k 1 = 0
    · refine ⟨![1, 0, 0], ?_, ?_⟩
      · simp [dotProduct, Fin.sum_univ_three]
      · simp [dotProduct, Fin.sum_univ_three, h.1]
    · have hs : 0 < k 0 ^ 2 + k 1 ^ 2 := by
        rcases not_and_or.1 h with h0 | h1
        · have := pow_pos (abs_pos.2 h0) 2; rw [sq_abs] at this; positivity
        · have := pow_pos (abs_pos.2 h1) 2; rw [sq_abs] at this; positivity
      set r := Real.sqrt (k 0 ^ 2 + k 1 ^ 2) with hr
      have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hs).ne'
      have hr2 : r ^ 2 = k 0 ^ 2 + k 1 ^ 2 := Real.sq_sqrt hs.le
      refine ⟨![-k 1 / r, k 0 / r, 0], ?_, ?_⟩
      · simp only [dotProduct, Fin.sum_univ_three]
        simp
        field_simp
        linear_combination -hr2
      · simp only [dotProduct, Fin.sum_univ_three]
        simp
        ring
  refine ⟨Matrix.of ![u, k ⨯₃ u, k], ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_three] at hu huk hUnit
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, cross_apply]
      all_goals first
        | linear_combination (norm := ring1) hu
        | linear_combination (norm := ring1) huk
        | linear_combination (norm := ring1) hUnit
        | ring1
        | linear_combination (norm := ring1) (k 0 * k 0 + k 1 * k 1 + k 2 * k 2) * hu + hUnit
            - (u 0 * k 0 + u 1 * k 1 + u 2 * k 2) * huk
    · simp [Matrix.det_fin_three, cross_apply]
      linear_combination (k 0 * k 0 + k 1 * k 1 + k 2 * k 2) * hu + hUnit
        - (u 0 * k 0 + u 1 * k 1 + u 2 * k 2) * huk
  · ext i
    fin_cases i
    · simpa [Matrix.mulVec, lyEz] using huk
    · simp [Matrix.mulVec, lyEz, dotProduct, Fin.sum_univ_three, cross_apply]; ring
    · simpa [Matrix.mulVec, lyEz] using hUnit

/-! ### PP-20.3: the Landau–Yang theorem -/

/-- **PP-20.3 (Landau–Yang).** A rotation-covariant, Bose-symmetric two-photon amplitude of a
spin-1 particle at rest vanishes for every unit photon direction `k`, every spin-1 polarization
`ε` and all transverse photon polarizations `ε₁, ε₂ ⊥ k`. -/
theorem landauYang (M : LyAmplitude) (hCov : LyRotationCovariant M)
    (hBose : LyBoseSymmetric M) (k : Fin 3 → ℝ) (hUnit : k ⬝ᵥ k = 1)
    (ε ε₁ ε₂ : Fin 3 → ℂ) (hTrans₁ : LyTransverse k ε₁) (hTrans₂ : LyTransverse k ε₂) :
    M k ε ε₁ ε₂ = 0 := by
  have hz : ∀ ε ε₁ ε₂ : Fin 3 → ℂ, LyTransverse lyEz ε₁ → LyTransverse lyEz ε₂ →
      M lyEz ε ε₁ ε₂ = 0 := by
    refine landauYang_zAxis M ?_ ?_ ?_
    · intro ε ε₁ ε₂ h₁ h₂
      have := hCov _ lyQuarterTurnZ_mem lyEz lyEz_unit ε ε₁ ε₂ h₁ h₂
      rwa [lyQuarterTurnZ_ez] at this
    · intro ε ε₁ ε₂ h₁ h₂
      have := hCov _ lyHalfTurnX_mem lyEz lyEz_unit ε ε₁ ε₂ h₁ h₂
      rwa [lyHalfTurnX_ez] at this
    · exact hBose lyEz lyEz_unit
  obtain ⟨R, hR, hRk⟩ := exists_rotation_to_ez k hUnit
  have hOrth : Rᵀ * R = 1 :=
    (mem_orthogonalGroup_iff' _ _).1 (mem_specialOrthogonalGroup_iff.1 hR).1
  rw [← hCov R hR k hUnit ε ε₁ ε₂ hTrans₁ hTrans₂, hRk]
  refine hz _ _ _ ?_ ?_
  · rw [← hRk]; exact (lyTransverse_rotate hOrth k ε₁).2 hTrans₁
  · rw [← hRk]; exact (lyTransverse_rotate hOrth k ε₂).2 hTrans₂

end Coelestis.ParticlePhysics
