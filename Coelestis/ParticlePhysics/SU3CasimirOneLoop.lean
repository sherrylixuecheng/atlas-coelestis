import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.GellMann.SpecialCases
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

/-!
# Asymptotic freedom of SU(3): the group theory of the one-loop coefficient (PP-13)

Theory. For a gauge theory with simple gauge group and `n_f` Dirac fermions in the fundamental
representation, the one-loop coefficient of the beta function `β(g) = -b₀ g³ / (16 π²)` is
`b₀ = (11/3) C_A - (4/3) T_F n_f`, where `C_A` is the quadratic Casimir of the adjoint
representation and `T_F` the Dynkin index of the fundamental. For SU(3) (QCD) this gives
`b₀ = 11 - 2 n_f / 3`, so `β < 0` for `g > 0` exactly when `n_f ≤ 16` (Gross–Wilczek, Politzer 1973).

Setting. The eight Gell-Mann matrices `λ_a` are Physlib's generalized Gell-Mann matrices for
`n = 3` (`SULieAlgebra.gellMannMatrices`, standard order `λ₁ … λ₈` via
`GellMannIndex.equivThree`, indices `0 … 7` here); the generators are `T_a = λ_a / 2`. The
structure constants are defined from the matrices by the trace formula
`f_abc = -2 i tr([T_a, T_b] T_c)`.

Derived here from the explicit matrices:
* `λ_a` are Hermitian and traceless; `tr(T_a T_b) = δ_ab / 2`, i.e. `T_F = 1/2`;
* the completeness (Fierz) relation `∑_a (T_a)_ij (T_a)_kl = (δ_il δ_jk - δ_ij δ_kl / 3) / 2`,
  and from it `∑_a T_a T_a = (4/3) I` (fundamental Casimir `C_F = 4/3`);
* `[T_a, T_b] = i ∑_c f_abc T_c`, the coefficients are unique, and `f_abc` is real;
* `∑_{c,d} f_acd f_bcd = 3 δ_ab`, i.e. `C_A = 3` (via the Fierz relation, not a table of `f`);
* with `C_A` and `T_F` read off from the matrices (`su3AdjointCasimir`, `su3FundamentalIndex`),
  `b₀ = 11 - 2 n_f / 3` and `β(g) < 0` for `g > 0` iff `n_f ≤ 16`.

Model input (not derived). `oneLoopCoeff` is the general one-loop formula
`b₀ = (11/3) C_A - (4/3) T_F n_f`, parameterised by `C_A` and `T_F`: the loop-integral factors
`11/3` (gluon and ghost loops) and `4/3` (Dirac fermion loop) come from one-loop perturbative
renormalization of Yang–Mills theory, which is not formalized here. `oneLoopBeta` is
`-b₀ g³ / (16 π²)`, the one-loop truncation.

Not covered: the renormalization of the gauge theory, the loop integrals, gauge fixing and ghosts,
scheme independence of `b₀`, higher loops, and the running coupling itself.

Catalogue id: PP-13 (propositions from PP-13.2). Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.ParticlePhysics

open Matrix SULieAlgebra

/-- The Gell-Mann matrix `λ_{a+1}` (`a : Fin 8`), Physlib's generalized Gell-Mann matrix for
  `n = 3` in the standard order. -/
noncomputable def gellMann (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  (gellMannMatrices (GellMannIndex.equivThree.symm a)).1

/-- The SU(3) generator `T_a = λ_a / 2` in the fundamental representation. -/
noncomputable def su3Gen (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 2 : ℂ) • gellMann a

/-- The structure constants, defined from the matrices by `f_abc = -2 i tr([T_a, T_b] T_c)`. -/
noncomputable def su3StructureConst (a b c : Fin 8) : ℂ :=
  -2 * Complex.I *
    trace ((su3Gen a * su3Gen b - su3Gen b * su3Gen a) * su3Gen c)

/-- The adjoint Casimir read off from the structure constants, `C_A = ∑_{c,d} f_1cd f_1cd`
  (`su3_adjoint_casimir` shows `∑_{c,d} f_acd f_bcd = C_A δ_ab` for all `a, b`). -/
noncomputable def su3AdjointCasimir : ℝ :=
  (∑ c, ∑ d, su3StructureConst 0 c d * su3StructureConst 0 c d).re

/-- The Dynkin index of the fundamental read off from the generators, `T_F = tr(T_1 T_1)`
  (`trace_su3Gen_mul` shows `tr(T_a T_b) = T_F δ_ab`). -/
noncomputable def su3FundamentalIndex : ℝ :=
  (trace (su3Gen 0 * su3Gen 0)).re

/-- **Model input.** The one-loop beta-function coefficient of a gauge theory with `nf` Dirac
  fermions in the fundamental, `b₀ = (11/3) C_A - (4/3) T_F n_f`, for given group invariants
  `C_A` and `T_F`. The loop factors `11/3` and `4/3` are not derived here. -/
noncomputable def oneLoopCoeff (casimirAdj indexFund : ℝ) (nf : ℕ) : ℝ :=
  11 / 3 * casimirAdj - 4 / 3 * indexFund * nf

/-- **Model input.** The one-loop beta function `β(g) = -b₀ g³ / (16 π²)`. -/
noncomputable def oneLoopBeta (casimirAdj indexFund : ℝ) (nf : ℕ) (g : ℝ) : ℝ :=
  -oneLoopCoeff casimirAdj indexFund nf * g ^ 3 / (16 * Real.pi ^ 2)

/-- The Gell-Mann matrices are Hermitian. -/
theorem gellMann_isHermitian (a : Fin 8) : (gellMann a).IsHermitian := by
  rw [IsHermitian, ← star_eq_conjTranspose]
  exact (gellMannMatrices (GellMannIndex.equivThree.symm a)).star_val_eq

/-- The Gell-Mann matrices are traceless. -/
theorem gellMann_trace (a : Fin 8) : trace (gellMann a) = 0 :=
  (gellMannMatrices (GellMannIndex.equivThree.symm a)).trace_val_eq_zero

/-- The eight Gell-Mann matrices written out (Physlib's `gellMannMatrices_three`). -/
theorem gellMann_eq : gellMann =
    ![!![0, 1, 0; 1, 0, 0; 0, 0, 0],
      !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0],
      !![1, 0, 0; 0, -1, 0; 0, 0, 0],
      !![0, 0, 1; 0, 0, 0; 1, 0, 0],
      !![0, 0, -Complex.I; 0, 0, 0; Complex.I, 0, 0],
      !![0, 0, 0; 0, 0, 1; 0, 1, 0],
      !![0, 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0],
      (1 / Real.sqrt 3 : ℂ) • !![1, 0, 0; 0, 1, 0; 0, 0, -2]] :=
  gellMannMatrices_three

private lemma inv_sqrt_three_sq : ((Real.sqrt 3 : ℂ))⁻¹ ^ 2 = 1 / 3 := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring

/-- The generators are traceless. -/
theorem su3Gen_trace (a : Fin 8) : trace (su3Gen a) = 0 := by
  rw [su3Gen, trace_smul, gellMann_trace, smul_zero]

/-- Normalization `tr(T_a T_b) = δ_ab / 2`: the fundamental Dynkin index is `T_F = 1/2`. -/
theorem trace_su3Gen_mul (a b : Fin 8) :
    trace (su3Gen a * su3Gen b) = if a = b then 1 / 2 else 0 := by
  simp only [su3Gen, gellMann_eq]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.trace, Fin.sum_univ_three] <;> ring_nf <;>
    simp only [inv_sqrt_three_sq, Complex.I_sq] <;> ring_nf

/-- Completeness (Fierz) relation of the SU(3) generators,
  `∑_a (T_a)_ij (T_a)_kl = (δ_il δ_jk - δ_ij δ_kl / 3) / 2`. -/
theorem su3Gen_fierz (i j k l : Fin 3) :
    ∑ c, su3Gen c i j * su3Gen c k l =
      1 / 2 * ((if i = l ∧ j = k then 1 else 0) - 1 / 3 * (if i = j ∧ k = l then 1 else 0)) := by
  simp only [su3Gen, gellMann_eq]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Fin.sum_univ_eight] <;> ring_nf <;>
    simp only [inv_sqrt_three_sq, Complex.I_sq] <;> ring_nf

/-- Every `3 × 3` matrix expands in the generators: `∑_c tr(X T_c) T_c = (X - (tr X / 3) I) / 2`. -/
theorem su3Gen_expansion (X : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ c, trace (X * su3Gen c) • su3Gen c = (1 / 2 : ℂ) • (X - (1 / 3 * trace X) • 1) := by
  ext i j
  have hEntry : (∑ c, trace (X * su3Gen c) • su3Gen c) i j =
      ∑ k, ∑ l, X k l * ∑ c, su3Gen c i j * su3Gen c l k := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, diag_apply,
      Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_eight]
    ring
  rw [hEntry]
  simp only [su3Gen_fierz]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, Matrix.trace] <;> ring

/-- `∑_c T_c X T_c = (tr X · I - X / 3) / 2`. -/
theorem su3Gen_sandwich (X : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ c, su3Gen c * X * su3Gen c = (1 / 2 : ℂ) • (trace X • 1 - (1 / 3 : ℂ) • X) := by
  ext i j
  have hEntry : (∑ c, su3Gen c * X * su3Gen c) i j =
      ∑ k, ∑ l, X k l * ∑ c, su3Gen c i k * su3Gen c l j := by
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_eight]
    ring
  rw [hEntry]
  simp only [su3Gen_fierz]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, Matrix.trace] <;> ring

/-- The fundamental quadratic Casimir: `∑_a T_a T_a = (4/3) I`, i.e. `C_F = 4/3`. -/
theorem su3_fundamental_casimir :
    ∑ a, su3Gen a * su3Gen a = (4 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hSandwich := su3Gen_sandwich 1
  simp only [Matrix.mul_one] at hSandwich
  rw [hSandwich, trace_one, Fintype.card_fin, smul_sub, smul_smul, smul_smul, ← sub_smul]
  norm_num

/-- The commutation relations `[T_a, T_b] = i ∑_c f_abc T_c`. -/
theorem su3Gen_commutator (a b : Fin 8) :
    su3Gen a * su3Gen b - su3Gen b * su3Gen a =
      Complex.I • ∑ c, su3StructureConst a b c • su3Gen c := by
  set X := su3Gen a * su3Gen b - su3Gen b * su3Gen a with hX
  have hTrace : trace X = 0 := by rw [hX, trace_sub, trace_mul_comm, sub_self]
  have hCoef : ∀ c, Complex.I * su3StructureConst a b c = 2 * trace (X * su3Gen c) := by
    intro c
    rw [su3StructureConst, ← hX]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [Finset.smul_sum]
  simp_rw [smul_smul, hCoef, mul_smul]
  rw [← Finset.smul_sum, su3Gen_expansion, hTrace, smul_smul]
  norm_num

/-- The structure constants are determined by the commutation relations: any coefficients `g`
  with `[T_a, T_b] = i ∑_c g_c T_c` equal `f_ab·`. -/
theorem su3StructureConst_unique (a b : Fin 8) (g : Fin 8 → ℂ)
    (hBracket : su3Gen a * su3Gen b - su3Gen b * su3Gen a =
      Complex.I • ∑ c, g c • su3Gen c) (c : Fin 8) :
    g c = su3StructureConst a b c := by
  rw [su3StructureConst, hBracket, Matrix.smul_mul, Finset.sum_mul, trace_smul, trace_sum]
  simp only [Matrix.smul_mul, trace_smul, trace_su3Gen_mul, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma sum_trace_comm_mul_comm (A B : Matrix (Fin 3) (Fin 3) ℂ) (hA : trace A = 0) :
    ∑ c, trace ((B * su3Gen c - su3Gen c * B) * (A * su3Gen c - su3Gen c * A)) =
      -3 * trace (A * B) := by
  have hTerm : ∀ c, trace ((B * su3Gen c - su3Gen c * B) * (A * su3Gen c - su3Gen c * A)) =
      2 * trace (B * (su3Gen c * A * su3Gen c)) - trace (A * B * (su3Gen c * su3Gen c))
        - trace (B * A * (su3Gen c * su3Gen c)) := by
    intro c
    set C := su3Gen c
    have hExpand : (B * C - C * B) * (A * C - C * A) =
        B * C * A * C - B * C * C * A - C * B * A * C + C * B * C * A := by noncomm_ring
    have h0 : trace (B * C * A * C) = trace (B * (C * A * C)) := by
      simp only [Matrix.mul_assoc]
    have h1 : trace (B * C * C * A) = trace (A * B * (C * C)) := by
      rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    have h2 : trace (C * B * A * C) = trace (B * A * (C * C)) := by
      rw [show C * B * A * C = C * (B * A * C) by simp only [Matrix.mul_assoc], trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have h3 : trace (C * B * C * A) = trace (B * (C * A * C)) := by
      rw [show C * B * C * A = C * (B * C * A) by simp only [Matrix.mul_assoc], trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hExpand, trace_add, trace_sub, trace_sub, h0, h1, h2, h3]
    ring
  rw [Finset.sum_congr rfl fun c _ => hTerm c, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← trace_sum, ← trace_sum, ← trace_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, su3Gen_sandwich, su3_fundamental_casimir, hA]
  simp [trace_smul]
  rw [trace_mul_comm B A]
  ring

private lemma sum_mul_su3StructureConst (b c : Fin 8) (w : Fin 8 → ℂ) :
    ∑ d, w d * su3StructureConst b c d =
      -2 * Complex.I * trace ((su3Gen b * su3Gen c - su3Gen c * su3Gen b) *
        ∑ d, w d • su3Gen d) := by
  simp only [su3StructureConst, Finset.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- The adjoint quadratic Casimir: `∑_{c,d} f_acd f_bcd = 3 δ_ab`, i.e. `C_A = 3`. -/
theorem su3_adjoint_casimir (a b : Fin 8) :
    ∑ c, ∑ d, su3StructureConst a c d * su3StructureConst b c d =
      3 * (if a = b then 1 else 0) := by
  have hInner : ∀ c, ∑ d, su3StructureConst a c d * su3StructureConst b c d =
      -2 * trace ((su3Gen b * su3Gen c - su3Gen c * su3Gen b) *
        (su3Gen a * su3Gen c - su3Gen c * su3Gen a)) := by
    intro c
    have hSum : ∑ d, su3StructureConst a c d • su3Gen d =
        (-Complex.I) • (su3Gen a * su3Gen c - su3Gen c * su3Gen a) := by
      rw [su3Gen_commutator a c, smul_smul]
      simp
    rw [sum_mul_su3StructureConst, hSum, Matrix.mul_smul, trace_smul, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [Finset.sum_congr rfl fun c _ => hInner c, ← Finset.mul_sum,
    sum_trace_comm_mul_comm _ _ (su3Gen_trace a), trace_su3Gen_mul]
  split_ifs <;> norm_num

/-- The structure constants are real. -/
theorem su3StructureConst_real (a b c : Fin 8) : (su3StructureConst a b c).im = 0 := by
  have hHerm : ∀ d, (su3Gen d)ᴴ = su3Gen d := by
    intro d
    rw [su3Gen, conjTranspose_smul, (gellMann_isHermitian d).eq]
    congr 1
    simp
  set M := (su3Gen a * su3Gen b - su3Gen b * su3Gen a) * su3Gen c with hM
  have hStar : star (trace M) = -trace M := by
    rw [← trace_conjTranspose, hM, conjTranspose_mul, conjTranspose_sub, conjTranspose_mul,
      conjTranspose_mul, hHerm, hHerm, hHerm, trace_mul_comm]
    have hMat : (su3Gen b * su3Gen a - su3Gen a * su3Gen b) * su3Gen c = -M := by
      rw [hM]; noncomm_ring
    rw [hMat, trace_neg]
  have hConj : starRingEnd ℂ (su3StructureConst a b c) = su3StructureConst a b c := by
    rw [su3StructureConst, ← hM, map_mul, map_mul]
    change _ * star (trace M) = _
    rw [hStar]
    simp [Complex.conj_I, map_ofNat]
  exact Complex.conj_eq_iff_im.mp hConj

/-- `C_A = 3` for SU(3). -/
theorem su3AdjointCasimir_eq : su3AdjointCasimir = 3 := by
  rw [su3AdjointCasimir, su3_adjoint_casimir]
  norm_num

/-- `T_F = 1/2` for SU(3). -/
theorem su3FundamentalIndex_eq : su3FundamentalIndex = 1 / 2 := by
  rw [su3FundamentalIndex, trace_su3Gen_mul]
  norm_num

/-- With the derived `C_A = 3` and `T_F = 1/2`, the one-loop coefficient of SU(3) with `n_f`
  fundamental Dirac fermions is `b₀ = 11 - 2 n_f / 3`. -/
theorem su3_oneLoopCoeff (nf : ℕ) :
    oneLoopCoeff su3AdjointCasimir su3FundamentalIndex nf = 11 - 2 * nf / 3 := by
  rw [oneLoopCoeff, su3AdjointCasimir_eq, su3FundamentalIndex_eq]
  ring

/-- Asymptotic freedom at one loop: for `g > 0`, the SU(3) one-loop beta function is negative
  if and only if `n_f ≤ 16`. -/
theorem su3_asymptotic_freedom (nf : ℕ) (g : ℝ) (hCoupling : 0 < g) :
    oneLoopBeta su3AdjointCasimir su3FundamentalIndex nf g < 0 ↔ nf ≤ 16 := by
  have hScale : 0 < g ^ 3 / (16 * Real.pi ^ 2) := by positivity
  have hBeta : oneLoopBeta su3AdjointCasimir su3FundamentalIndex nf g =
      -(11 - 2 * nf / 3) * (g ^ 3 / (16 * Real.pi ^ 2)) := by
    rw [oneLoopBeta, su3_oneLoopCoeff]
    ring
  rw [hBeta, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_right hScale]
  constructor
  · intro hCoeff
    by_contra hMany
    have hCast : (17 : ℝ) ≤ nf := by exact_mod_cast (Nat.lt_of_not_le hMany)
    linarith
  · intro hFew
    have hCast : (nf : ℝ) ≤ 16 := by exact_mod_cast hFew
    linarith

end Coelestis.ParticlePhysics
