import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# SS-30 · Harmonic lattice dynamics of the monatomic and diatomic chain (proof)

Proofs of the statements in `CoelestisStatements/SolidState/HarmonicChain.lean`, under the same
names. See that file for the theory, the setting, the assumptions and what is not covered.

Proof sketch:
1. **Bloch waves.** `w_q(n) = exp(i q n)` satisfies `w_q(n + m) = w_q(n) w_q(m)`
   (`chainBlochWave_add`), and `w_q(1) + w_q(-1) - 2 = 2 cos q - 2 = -4 sin²(q/2)`
   (`chainBlochWave_neighbour_sum`, from `2 cos x = e^{ix} + e^{-ix}` and
   `cos 2y = 2 cos² y - 1`). For `q = k a = 2π j / N`, `w_q(N) = exp(2π i j) = 1`.
2. **Monatomic chain.** The force `C (u_{n+1} - 2 u_n + u_{n-1})` on `u = w_q` is
   `C w_q(n) (w_q(1) + w_q(-1) - 2) = -4 C sin²(ka/2) w_q(n) = -M ω² w_q(n)`.
3. **Diatomic chain.** Inserting `u_n = A w_q(n)`, `v_n = B w_q(n)` into the two force laws and
   using step 1 gives `F = -M D(q) (A, B)` componentwise. The determinant of `D(q) - λ` is
   `λ² - 2C(1/M₁ + 1/M₂) λ + C² (4 - (1 + e^{iq})(1 + e^{-iq})) / (M₁ M₂)`, and
   `(1 + e^{iq})(1 + e^{-iq}) = 2 + 2 cos q = 4 - 4 sin²(q/2)`. With
   `Δ = (1/M₁ + 1/M₂)² - 4 sin²(q/2)/(M₁ M₂) ≥ (1/M₁ - 1/M₂)² ≥ 0`, the quadratic factors as
   `(λ - ω²_ac)(λ - ω²_opt)` with `ω²_{ac,opt} = C(1/M₁ + 1/M₂) ∓ C √Δ`; a vanishing determinant
   gives a nonzero kernel vector (`Matrix.exists_mulVec_eq_zero_iff`). At `q = 0`, `√Δ` is
   `1/M₁ + 1/M₂`; at `q = π`, `√Δ = 1/M₂ - 1/M₁` for `M₂ < M₁`; for every `q`,
   `√Δ ≥ 1/M₂ - 1/M₁`, which separates the branches.
4. **Acoustic sum rule.** `(Φ 1)_i = Σ_j Φ_ij`. For symmetric `Φ`,
   `E(u + c 1) = E(u) + c (Φ 1)·u + (c²/2) 1·Φ 1`; invariance at `u = 0` forces `1·Φ 1 = 0`,
   then at `u = Φ 1` forces `|Φ 1|² = 0`. For positive semidefinite `Φ`, Mathlib's
   `PosSemidef.dotProduct_mulVec_zero_iff` turns `1·Φ 1 = 0` into `Φ 1 = 0`.

Catalogue id SS-30 (partial coverage of SS-29).
-/

namespace Coelestis.SolidState

open Matrix

/-! ### Bloch waves on the chain -/

/-- Bloch plane wave `exp(i q n)` on the cell index `n ∈ ℤ`; `q = k a` is the phase advance per
cell (wave number `k`, lattice spacing `a`). -/
noncomputable def chainBlochWave (q : ℝ) (n : ℤ) : ℂ :=
  Complex.exp ((q : ℂ) * (n : ℂ) * Complex.I)

theorem chainBlochWave_add (q : ℝ) (n m : ℤ) :
    chainBlochWave q (n + m) = chainBlochWave q n * chainBlochWave q m := by
  unfold chainBlochWave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem chainBlochWave_zero_phase (n : ℤ) : chainBlochWave 0 n = 1 := by
  simp [chainBlochWave]

theorem chainBlochWave_one_mul_neg_one (q : ℝ) :
    chainBlochWave q 1 * chainBlochWave q (-1) = 1 := by
  rw [← chainBlochWave_add]
  simp [chainBlochWave]

/-- `e^{iq} + e^{-iq} - 2 = -4 sin²(q/2)`. -/
theorem chainBlochWave_neighbour_sum (q : ℝ) :
    chainBlochWave q 1 + chainBlochWave q (-1) - 2 = -(4 * ((Real.sin (q / 2) : ℝ) : ℂ) ^ 2) := by
  have hw1 : chainBlochWave q 1 = Complex.exp ((q : ℂ) * Complex.I) := by
    unfold chainBlochWave
    congr 1
    first
      | (push_cast; ring)
      | simp
  have hwm1 : chainBlochWave q (-1) = Complex.exp (-(q : ℂ) * Complex.I) := by
    unfold chainBlochWave
    congr 1
    first
      | (push_cast; ring)
      | simp
  have hcos : Complex.cos (q : ℂ) = 1 - 2 * Complex.sin ((q : ℂ) / 2) ^ 2 := by
    have h := Complex.cos_two_mul ((q : ℂ) / 2)
    rw [show (2 : ℂ) * ((q : ℂ) / 2) = q by ring] at h
    rw [h, Complex.cos_sq']
    ring
  have hsin : ((Real.sin (q / 2) : ℝ) : ℂ) = Complex.sin ((q : ℂ) / 2) := by
    rw [Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [hw1, hwm1, ← Complex.two_cos, hcos, hsin]
  ring

/-! ### Monatomic chain -/

/-- Harmonic nearest-neighbour force `C (u_{n+1} - 2 u_n + u_{n-1})` on atom `n` of the monatomic
chain with spring constant `C` and displacements `u`. -/
noncomputable def monatomicForce (C : ℝ) (u : ℤ → ℂ) (n : ℤ) : ℂ :=
  (C : ℂ) * (u (n + 1) - 2 * u n + u (n - 1))

/-- Monatomic dispersion `ω²(k) = (4C/M) sin²(ka/2)`. -/
noncomputable def monatomicOmegaSq (C M k a : ℝ) : ℝ :=
  4 * C / M * Real.sin (k * a / 2) ^ 2

theorem monatomic_bloch_eigen (C M k a : ℝ) (hMass : M ≠ 0) (n : ℤ) :
    monatomicForce C (chainBlochWave (k * a)) n =
      -(M : ℂ) * (monatomicOmegaSq C M k a : ℂ) * chainBlochWave (k * a) n := by
  have hω : (monatomicOmegaSq C M k a : ℂ) =
      4 * (C : ℂ) / M * ((Real.sin (k * a / 2) : ℝ) : ℂ) ^ 2 := by
    simp only [monatomicOmegaSq, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
  have hM : (M : ℂ) * (M : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hMass)
  have hsum := chainBlochWave_neighbour_sum (k * a)
  simp only [monatomicForce]
  rw [hω, sub_eq_add_neg n 1, chainBlochWave_add (k * a) n 1, chainBlochWave_add (k * a) n (-1)]
  linear_combination ((C : ℂ) * chainBlochWave (k * a) n) * hsum +
    (4 * (C : ℂ) * ((Real.sin (k * a / 2) : ℝ) : ℂ) ^ 2 * chainBlochWave (k * a) n) * hM

theorem chainBlochWave_periodic (N : ℕ) (j : ℤ) (a : ℝ) (hSpacing : a ≠ 0) (hCells : N ≠ 0)
    (n : ℤ) :
    chainBlochWave (2 * Real.pi * j / (N * a) * a) (n + N) =
      chainBlochWave (2 * Real.pi * j / (N * a) * a) n := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hCells
  have hr : 2 * Real.pi * j / (N * a) * a * N = j * (2 * Real.pi) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hN hSpacing)]
    ring
  have hc : ((2 * Real.pi * j / (N * a) * a : ℝ) : ℂ) * ((N : ℤ) : ℂ) * Complex.I =
      (j : ℂ) * (2 * Real.pi * Complex.I) := by
    have hrC := congrArg (fun x : ℝ => (x : ℂ)) hr
    push_cast at hrC ⊢
    linear_combination Complex.I * hrC
  have h1 : chainBlochWave (2 * Real.pi * j / (N * a) * a) (N : ℤ) = 1 := by
    unfold chainBlochWave
    rw [hc]
    exact Complex.exp_int_mul_two_pi_mul_I j
  rw [chainBlochWave_add, h1, mul_one]

theorem monatomicOmegaSq_zone_centre (C M a : ℝ) : monatomicOmegaSq C M 0 a = 0 := by
  simp [monatomicOmegaSq]

theorem monatomicOmegaSq_bounds (C M k a : ℝ) (hSpring : 0 ≤ C) (hMass : 0 < M) :
    0 ≤ monatomicOmegaSq C M k a ∧ monatomicOmegaSq C M k a ≤ 4 * C / M := by
  unfold monatomicOmegaSq
  have hc : 0 ≤ 4 * C / M := div_nonneg (by linarith) hMass.le
  have hs : Real.sin (k * a / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one (x := k * a / 2)
  exact ⟨mul_nonneg hc (sq_nonneg _), mul_le_of_le_one_right hc hs⟩

theorem monatomicOmegaSq_zone_boundary (C M a : ℝ) (hSpacing : a ≠ 0) :
    monatomicOmegaSq C M (Real.pi / a) a = 4 * C / M := by
  unfold monatomicOmegaSq
  have h : Real.pi / a * a / 2 = Real.pi / 2 := by
    calc Real.pi / a * a / 2 = (a / a) * (Real.pi / 2) := by ring
      _ = Real.pi / 2 := by rw [div_self hSpacing, one_mul]
  rw [h, Real.sin_pi_div_two]
  ring

/-! ### Diatomic chain -/

/-- Force `C (v_n + v_{n-1} - 2 u_n)` on the atom of mass `M₁` in cell `n`. -/
noncomputable def diatomicForceA (C : ℝ) (u v : ℤ → ℂ) (n : ℤ) : ℂ :=
  (C : ℂ) * (v n + v (n - 1) - 2 * u n)

/-- Force `C (u_{n+1} + u_n - 2 v_n)` on the atom of mass `M₂` in cell `n`. -/
noncomputable def diatomicForceB (C : ℝ) (u v : ℤ → ℂ) (n : ℤ) : ℂ :=
  (C : ℂ) * (u (n + 1) + u n - 2 * v n)

/-- Bloch dynamical matrix of the diatomic chain at phase `q = k a`. -/
noncomputable def diatomicDynMatrix (C M₁ M₂ q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![2 * (C : ℂ) / M₁, -((C : ℂ) * (1 + chainBlochWave q (-1))) / M₁;
     -((C : ℂ) * (1 + chainBlochWave q 1)) / M₂, 2 * (C : ℂ) / M₂]

/-- Discriminant `(1/M₁ + 1/M₂)² - 4 sin²(q/2) / (M₁ M₂)`. -/
noncomputable def diatomicDiscriminant (M₁ M₂ q : ℝ) : ℝ :=
  (1 / M₁ + 1 / M₂) ^ 2 - 4 * Real.sin (q / 2) ^ 2 / (M₁ * M₂)

/-- Acoustic branch `ω²_ac(q) = C(1/M₁ + 1/M₂) - C √Δ(q)`. -/
noncomputable def acousticOmegaSq (C M₁ M₂ q : ℝ) : ℝ :=
  C * (1 / M₁ + 1 / M₂) - C * Real.sqrt (diatomicDiscriminant M₁ M₂ q)

/-- Optical branch `ω²_opt(q) = C(1/M₁ + 1/M₂) + C √Δ(q)`. -/
noncomputable def opticalOmegaSq (C M₁ M₂ q : ℝ) : ℝ :=
  C * (1 / M₁ + 1 / M₂) + C * Real.sqrt (diatomicDiscriminant M₁ M₂ q)

theorem diatomicDynMatrix_mulVec (C M₁ M₂ q : ℝ) (x : Fin 2 → ℂ) :
    diatomicDynMatrix C M₁ M₂ q *ᵥ x =
      ![2 * (C : ℂ) / M₁ * x 0 + -((C : ℂ) * (1 + chainBlochWave q (-1))) / M₁ * x 1,
        -((C : ℂ) * (1 + chainBlochWave q 1)) / M₂ * x 0 + 2 * (C : ℂ) / M₂ * x 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, diatomicDynMatrix] <;> ring

theorem diatomic_bloch_reduction (C M₁ M₂ q : ℝ) (hMassA : M₁ ≠ 0) (hMassB : M₂ ≠ 0)
    (A B : ℂ) (n : ℤ) :
    diatomicForceA C (fun m => A * chainBlochWave q m) (fun m => B * chainBlochWave q m) n =
        -(M₁ : ℂ) * (diatomicDynMatrix C M₁ M₂ q *ᵥ ![A, B]) 0 * chainBlochWave q n ∧
      diatomicForceB C (fun m => A * chainBlochWave q m) (fun m => B * chainBlochWave q m) n =
        -(M₂ : ℂ) * (diatomicDynMatrix C M₁ M₂ q *ᵥ ![A, B]) 1 * chainBlochWave q n := by
  have hM₁ : (M₁ : ℂ) * (M₁ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hMassA)
  have hM₂ : (M₂ : ℂ) * (M₂ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hMassB)
  rw [diatomicDynMatrix_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, diatomicForceA, diatomicForceB]
  rw [sub_eq_add_neg n 1, chainBlochWave_add q n (-1), chainBlochWave_add q n 1]
  constructor
  · linear_combination
      ((2 * (C : ℂ) * A - (C : ℂ) * B * (1 + chainBlochWave q (-1))) * chainBlochWave q n) * hM₁
  · linear_combination
      ((2 * (C : ℂ) * B - (C : ℂ) * A * (1 + chainBlochWave q 1)) * chainBlochWave q n) * hM₂

theorem diatomic_charpoly (C M₁ M₂ q : ℝ) (lam : ℂ) :
    (diatomicDynMatrix C M₁ M₂ q - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      lam ^ 2 - 2 * (C : ℂ) * (1 / (M₁ : ℂ) + 1 / (M₂ : ℂ)) * lam +
        4 * (C : ℂ) ^ 2 * ((Real.sin (q / 2) : ℝ) : ℂ) ^ 2 / ((M₁ : ℂ) * M₂) := by
  have hsum := chainBlochWave_neighbour_sum q
  have hprod := chainBlochWave_one_mul_neg_one q
  rw [Matrix.det_fin_two, Matrix.one_fin_two]
  simp only [diatomicDynMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero, sub_zero]
  linear_combination (-(C : ℂ) ^ 2 / ((M₁ : ℂ) * M₂)) * hsum +
    (-(C : ℂ) ^ 2 / ((M₁ : ℂ) * M₂)) * hprod

theorem diatomicDiscriminant_lower (M₁ M₂ q : ℝ) (hMassA : 0 < M₁) (hMassB : 0 < M₂) :
    (1 / M₁ - 1 / M₂) ^ 2 ≤ diatomicDiscriminant M₁ M₂ q := by
  unfold diatomicDiscriminant
  have hs : Real.sin (q / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one (x := q / 2)
  have hinv : 0 ≤ (M₁ * M₂)⁻¹ := inv_nonneg.mpr (mul_pos hMassA hMassB).le
  have h1 : 4 * Real.sin (q / 2) ^ 2 * (M₁ * M₂)⁻¹ ≤ 4 * (M₁ * M₂)⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) hinv
  have h2 : 4 * Real.sin (q / 2) ^ 2 / (M₁ * M₂) = 4 * Real.sin (q / 2) ^ 2 * (M₁ * M₂)⁻¹ :=
    div_eq_mul_inv _ _
  have h3 : (1 / M₁ + 1 / M₂) ^ 2 - 4 * (M₁ * M₂)⁻¹ = (1 / M₁ - 1 / M₂) ^ 2 := by ring
  linarith

theorem diatomic_charpoly_factor (C M₁ M₂ q : ℝ) (hMassA : 0 < M₁) (hMassB : 0 < M₂) (lam : ℂ) :
    lam ^ 2 - 2 * (C : ℂ) * (1 / (M₁ : ℂ) + 1 / (M₂ : ℂ)) * lam +
        4 * (C : ℂ) ^ 2 * ((Real.sin (q / 2) : ℝ) : ℂ) ^ 2 / ((M₁ : ℂ) * M₂) =
      (lam - (acousticOmegaSq C M₁ M₂ q : ℂ)) * (lam - (opticalOmegaSq C M₁ M₂ q : ℂ)) := by
  have hd : 0 ≤ diatomicDiscriminant M₁ M₂ q :=
    le_trans (sq_nonneg _) (diatomicDiscriminant_lower M₁ M₂ q hMassA hMassB)
  have hr : Real.sqrt (diatomicDiscriminant M₁ M₂ q) ^ 2 = diatomicDiscriminant M₁ M₂ q :=
    Real.sq_sqrt hd
  have hrC : ((Real.sqrt (diatomicDiscriminant M₁ M₂ q) : ℝ) : ℂ) ^ 2 =
      ((diatomicDiscriminant M₁ M₂ q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, hr]
  have hdC : ((diatomicDiscriminant M₁ M₂ q : ℝ) : ℂ) =
      (1 / (M₁ : ℂ) + 1 / (M₂ : ℂ)) ^ 2 -
        4 * ((Real.sin (q / 2) : ℝ) : ℂ) ^ 2 / ((M₁ : ℂ) * M₂) := by
    simp only [diatomicDiscriminant, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  simp only [acousticOmegaSq, opticalOmegaSq, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
  linear_combination (C : ℂ) ^ 2 * hrC + (C : ℂ) ^ 2 * hdC

theorem exists_eigenvector_of_det_eq_zero (D : Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ)
    (hDet : (D - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0) :
    ∃ x : Fin 2 → ℂ, x ≠ 0 ∧ D *ᵥ x = lam • x := by
  obtain ⟨x, hx, hKer⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDet
  refine ⟨x, hx, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hKer
  exact sub_eq_zero.mp hKer

theorem diatomic_branches_are_eigenvalues (C M₁ M₂ q : ℝ) (hMassA : 0 < M₁) (hMassB : 0 < M₂) :
    (∃ x : Fin 2 → ℂ, x ≠ 0 ∧
        diatomicDynMatrix C M₁ M₂ q *ᵥ x = (acousticOmegaSq C M₁ M₂ q : ℂ) • x) ∧
      (∃ x : Fin 2 → ℂ, x ≠ 0 ∧
        diatomicDynMatrix C M₁ M₂ q *ᵥ x = (opticalOmegaSq C M₁ M₂ q : ℂ) • x) := by
  constructor
  · apply exists_eigenvector_of_det_eq_zero
    rw [diatomic_charpoly, diatomic_charpoly_factor C M₁ M₂ q hMassA hMassB]
    ring
  · apply exists_eigenvector_of_det_eq_zero
    rw [diatomic_charpoly, diatomic_charpoly_factor C M₁ M₂ q hMassA hMassB]
    ring

theorem diatomic_eigenvalue_is_branch (C M₁ M₂ q : ℝ) (hMassA : 0 < M₁) (hMassB : 0 < M₂)
    (lam : ℂ) (x : Fin 2 → ℂ) (hNonzero : x ≠ 0)
    (hEigen : diatomicDynMatrix C M₁ M₂ q *ᵥ x = lam • x) :
    lam = (acousticOmegaSq C M₁ M₂ q : ℂ) ∨ lam = (opticalOmegaSq C M₁ M₂ q : ℂ) := by
  have hdet : (diatomicDynMatrix C M₁ M₂ q - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    exact ⟨x, hNonzero, by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hEigen, sub_self]⟩
  rw [diatomic_charpoly, diatomic_charpoly_factor C M₁ M₂ q hMassA hMassB] at hdet
  rcases mul_eq_zero.mp hdet with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

theorem diatomic_zone_centre (C M₁ M₂ : ℝ) (hMassA : 0 < M₁) (hMassB : 0 < M₂) :
    acousticOmegaSq C M₁ M₂ 0 = 0 ∧ opticalOmegaSq C M₁ M₂ 0 = 2 * C * (1 / M₁ + 1 / M₂) := by
  have hd : diatomicDiscriminant M₁ M₂ 0 = (1 / M₁ + 1 / M₂) ^ 2 := by
    unfold diatomicDiscriminant
    rw [zero_div, Real.sin_zero]
    ring
  have hs : 0 ≤ 1 / M₁ + 1 / M₂ :=
    add_nonneg (one_div_nonneg.mpr hMassA.le) (one_div_nonneg.mpr hMassB.le)
  unfold acousticOmegaSq opticalOmegaSq
  rw [hd, Real.sqrt_sq hs]
  constructor <;> ring

theorem diatomic_uniform_translation_zero_mode (C M₁ M₂ : ℝ) :
    diatomicDynMatrix C M₁ M₂ 0 *ᵥ ![1, 1] = 0 := by
  rw [diatomicDynMatrix_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, chainBlochWave_zero_phase]
  have h0 : 2 * (C : ℂ) / M₁ * 1 + -((C : ℂ) * (1 + 1)) / M₁ * 1 = 0 := by ring
  have h1 : -((C : ℂ) * (1 + 1)) / M₂ * 1 + 2 * (C : ℂ) / M₂ * 1 = 0 := by ring
  rw [h0, h1]
  ext i
  fin_cases i <;> simp

theorem diatomic_zone_boundary (C M₁ M₂ : ℝ) (hMassB : 0 < M₂) (hHeavierA : M₂ < M₁) :
    acousticOmegaSq C M₁ M₂ Real.pi = 2 * C / M₁ ∧
      opticalOmegaSq C M₁ M₂ Real.pi = 2 * C / M₂ := by
  have hinv : 1 / M₁ < 1 / M₂ := one_div_lt_one_div_of_lt hMassB hHeavierA
  have hd : diatomicDiscriminant M₁ M₂ Real.pi = (1 / M₂ - 1 / M₁) ^ 2 := by
    unfold diatomicDiscriminant
    rw [Real.sin_pi_div_two]
    ring
  unfold acousticOmegaSq opticalOmegaSq
  rw [hd, Real.sqrt_sq (by linarith)]
  constructor <;> ring

theorem diatomic_gap (C M₁ M₂ : ℝ) (hSpring : 0 < C) (hMassB : 0 < M₂) (hHeavierA : M₂ < M₁)
    (q : ℝ) :
    acousticOmegaSq C M₁ M₂ q ≤ 2 * C / M₁ ∧ 2 * C / M₁ < 2 * C / M₂ ∧
      2 * C / M₂ ≤ opticalOmegaSq C M₁ M₂ q := by
  have hMassA : 0 < M₁ := by linarith
  have hinv : 1 / M₁ < 1 / M₂ := one_div_lt_one_div_of_lt hMassB hHeavierA
  have hsq : (1 / M₂ - 1 / M₁) ^ 2 ≤ diatomicDiscriminant M₁ M₂ q := by
    calc (1 / M₂ - 1 / M₁) ^ 2 = (1 / M₁ - 1 / M₂) ^ 2 := by ring
      _ ≤ diatomicDiscriminant M₁ M₂ q := diatomicDiscriminant_lower M₁ M₂ q hMassA hMassB
  have hr : 1 / M₂ - 1 / M₁ ≤ Real.sqrt (diatomicDiscriminant M₁ M₂ q) := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by linarith)] at h
  have hCr : C * (1 / M₂ - 1 / M₁) ≤ C * Real.sqrt (diatomicDiscriminant M₁ M₂ q) :=
    mul_le_mul_of_nonneg_left hr hSpring.le
  have hmid : 0 < C * (1 / M₂ - 1 / M₁) := mul_pos hSpring (by linarith)
  have e1 : 2 * C / M₁ = C * (1 / M₁ + 1 / M₂) - C * (1 / M₂ - 1 / M₁) := by ring
  have e2 : 2 * C / M₂ = C * (1 / M₁ + 1 / M₂) + C * (1 / M₂ - 1 / M₁) := by ring
  unfold acousticOmegaSq opticalOmegaSq
  refine ⟨by linarith, by linarith, by linarith⟩

theorem acousticOmegaSq_nonneg (C M₁ M₂ q : ℝ) (hSpring : 0 ≤ C) (hMassA : 0 < M₁)
    (hMassB : 0 < M₂) : 0 ≤ acousticOmegaSq C M₁ M₂ q := by
  have hs : 0 ≤ 1 / M₁ + 1 / M₂ :=
    add_nonneg (one_div_nonneg.mpr hMassA.le) (one_div_nonneg.mpr hMassB.le)
  have hup : diatomicDiscriminant M₁ M₂ q ≤ (1 / M₁ + 1 / M₂) ^ 2 := by
    unfold diatomicDiscriminant
    have h : 0 ≤ 4 * Real.sin (q / 2) ^ 2 / (M₁ * M₂) :=
      div_nonneg (by positivity) (mul_pos hMassA hMassB).le
    linarith
  have hr : Real.sqrt (diatomicDiscriminant M₁ M₂ q) ≤ 1 / M₁ + 1 / M₂ := by
    have h := Real.sqrt_le_sqrt hup
    rwa [Real.sqrt_sq hs] at h
  have hCr := mul_le_mul_of_nonneg_left hr hSpring
  unfold acousticOmegaSq
  linarith

/-! ### Acoustic sum rule for a general force-constant matrix -/

section SumRule

variable {ι : Type*} [Fintype ι]

/-- Uniform translation: every degree of freedom displaced by one unit. -/
noncomputable def uniformTranslation (ι : Type*) : ι → ℝ := fun _ => 1

/-- Harmonic potential energy `E(u) = ½ uᵀ Φ u` of the force-constant matrix `Φ`. -/
noncomputable def harmonicEnergy (Φ : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ :=
  (u ⬝ᵥ (Φ *ᵥ u)) / 2

theorem mulVec_uniform_apply (Φ : Matrix ι ι ℝ) (i : ι) :
    (Φ *ᵥ uniformTranslation ι) i = ∑ j, Φ i j := by
  simp [Matrix.mulVec, dotProduct, uniformTranslation]

theorem acoustic_sum_rule_zero_mode (Φ : Matrix ι ι ℝ) (hRowSum : ∀ i, ∑ j, Φ i j = 0) :
    Φ *ᵥ uniformTranslation ι = 0 := by
  funext i
  rw [mulVec_uniform_apply]
  exact hRowSum i

theorem harmonicEnergy_translate (Φ : Matrix ι ι ℝ) (hSymm : Φᵀ = Φ) (u : ι → ℝ) (c : ℝ) :
    harmonicEnergy Φ (u + c • uniformTranslation ι) =
      harmonicEnergy Φ u + c * ((Φ *ᵥ uniformTranslation ι) ⬝ᵥ u) +
        c ^ 2 / 2 * (uniformTranslation ι ⬝ᵥ (Φ *ᵥ uniformTranslation ι)) := by
  have h1 : uniformTranslation ι ⬝ᵥ (Φ *ᵥ u) = (Φ *ᵥ uniformTranslation ι) ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hSymm]
  have h2 : u ⬝ᵥ (Φ *ᵥ uniformTranslation ι) = (Φ *ᵥ uniformTranslation ι) ⬝ᵥ u :=
    dotProduct_comm _ _
  unfold harmonicEnergy
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  linear_combination (c / 2) * h1 + (c / 2) * h2

theorem translation_invariant_energy_iff (Φ : Matrix ι ι ℝ) (hSymm : Φᵀ = Φ) :
    (∀ (u : ι → ℝ) (c : ℝ),
        harmonicEnergy Φ (u + c • uniformTranslation ι) = harmonicEnergy Φ u) ↔
      ∀ i, ∑ j, Φ i j = 0 := by
  constructor
  · intro hInv
    have h0 := harmonicEnergy_translate Φ hSymm 0 1
    rw [hInv 0 1, dotProduct_zero] at h0
    have hS : uniformTranslation ι ⬝ᵥ (Φ *ᵥ uniformTranslation ι) = 0 := by linarith
    have h1 := harmonicEnergy_translate Φ hSymm (Φ *ᵥ uniformTranslation ι) 1
    rw [hInv, hS] at h1
    have hR : (Φ *ᵥ uniformTranslation ι) ⬝ᵥ (Φ *ᵥ uniformTranslation ι) = 0 := by linarith
    have hr0 : Φ *ᵥ uniformTranslation ι = 0 := dotProduct_self_eq_zero.mp hR
    intro i
    simpa [mulVec_uniform_apply] using congrFun hr0 i
  · intro hRowSum u c
    rw [harmonicEnergy_translate Φ hSymm, acoustic_sum_rule_zero_mode Φ hRowSum]
    simp

theorem posSemidef_zero_mode_iff (Φ : Matrix ι ι ℝ) (hPSD : Φ.PosSemidef) :
    Φ *ᵥ uniformTranslation ι = 0 ↔ ∑ i, ∑ j, Φ i j = 0 := by
  rw [← hPSD.dotProduct_mulVec_zero_iff]
  simp [dotProduct, Matrix.mulVec, uniformTranslation]

end SumRule

end Coelestis.SolidState
