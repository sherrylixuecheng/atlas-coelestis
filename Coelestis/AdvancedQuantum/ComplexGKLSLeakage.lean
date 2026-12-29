import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# QA-35 · Complex one-channel GKLS support leakage

For a Hermitian projection Q and a density matrix written RR† with support
orthogonal to Q, the Hamiltonian commutator and the anticommutator loss terms
have zero Q-weighted trace. The gain term equals tr((QLR)(QLR)†). Its real part
is nonnegative, which gives the complex instantaneous leakage statement for
one channel rather than restricting to real transposes.

QA-32 extension (appended): for finitely many channels `(γⱼ, Lⱼ)` with real rates,
`tr(Q 𝓛(RR†)) = Σⱼ γⱼ tr((Q Lⱼ R)(Q Lⱼ R)†)` (sum of the one-channel identity); with nonnegative
rates it is nonnegative, and, given `R Rinv = P` and `P R = R`, it vanishes iff `Q Lⱼ P = 0` for
every channel with `γⱼ > 0`.

Finite time (appended, sufficiency half of Baumgartner–Narnhofer 2008, Lemma 11): with a
Hermitian projector `P`, Hermitian `K` and real rates, if `(1 − P) Lⱼ P = 0` for every channel and
`(1 − P) K_eff P = 0` with `K_eff = K − (i/2) Σⱼ γⱼ Lⱼ†Lⱼ`, then `𝓛` preserves operators supported
in `P`, and so does `exp(t 𝓛)` (matrix exponential of the vectorized generator) for every real `t`.
The jump condition with `(1 − P) K P = 0` alone is not enough (counterexample in the tests).
The generator is traceless, so `exp(t 𝓛)` preserves the trace; for Hermitian `K` and real rates
it also commutes with `†` (Hermiticity preservation).
Not covered: the converse (necessity) of the support criterion and (complete) positivity of
`exp(t 𝓛)`.
-/

namespace Coelestis.AdvancedQuantum

open Matrix
open scoped Matrix ComplexOrder

/-- Single-channel dissipator plus a coherent commutator. -/
noncomputable def gklsSingleChannel {n : Type*} [Fintype n]
    (K L ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I) • (K * ρ - ρ * K) +
    (L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * (Lᴴ * L)))

/-- Complex trace identity for instantaneous leakage through a Hermitian support projector. -/
theorem complex_gkls_single_leakage {n : Type*} [Fintype n]
    (Q K L R : Matrix n n ℂ) (hQ : Q * Q = Q) (hHerm : Qᴴ = Q)
    (hLeft : Q * (R * Rᴴ) = 0) (hRight : R * Rᴴ * Q = 0) :
    trace (Q * gklsSingleChannel K L (R * Rᴴ)) =
      trace ((Q * L * R) * (Q * L * R)ᴴ) ∧
      0 ≤ (trace (Q * gklsSingleChannel K L (R * Rᴴ))).re := by
  let ρ := R * Rᴴ
  have hVan (A : Matrix n n ℂ) : trace (Q * (A * ρ)) = 0 := by
    rw [← Matrix.mul_assoc, trace_mul_comm (Q * A) ρ, ← Matrix.mul_assoc, hRight, zero_mul, trace_zero]
  have hVRight (A : Matrix n n ℂ) : trace (Q * (ρ * A)) = 0 := by
    rw [← Matrix.mul_assoc, hLeft, zero_mul, trace_zero]
  have hGain : trace (Q * (L * ρ * Lᴴ)) = trace ((Q * L * R) * (Q * L * R)ᴴ) := by
    rw [conjTranspose_mul, conjTranspose_mul, hHerm]
    calc
      _ = trace ((Q * Q) * (L * ρ * Lᴴ)) := by rw [hQ]
      _ = trace (Q * (L * ρ * Lᴴ) * Q) := by
        rw [Matrix.mul_assoc Q Q, trace_mul_comm Q _]
      _ = _ := by simp only [ρ, Matrix.mul_assoc]
  have hTrace : trace (Q * gklsSingleChannel K L ρ) =
      trace ((Q * L * R) * (Q * L * R)ᴴ) := by
    simp only [gklsSingleChannel, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, trace_add,
      trace_sub, trace_smul, hVan, hVRight, hGain, sub_self, add_zero, smul_zero, zero_add, sub_zero]
  exact ⟨hTrace, (by
    rw [hTrace]
    exact (Matrix.posSemidef_self_mul_conjTranspose (Q * L * R)).trace_nonneg.1)⟩

-- ==== appended: R-QI22-QI63-QA32 (Claude Opus 5.5 medium, 2026-12-25) ==== QA-32: multichannel sum of QA-35.1

/-- Complex GKLS generator with a coherent commutator and finitely many jump channels
`(γ j, L j)`, `γ j` real rates. -/
noncomputable def gklsMultiChannel {n ι : Type*} [Fintype n] [Fintype ι]
    (K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    Matrix n n ℂ :=
  (-Complex.I) • (K * ρ - ρ * K) +
    ∑ j, (γ j : ℂ) • (L j * ρ * (L j)ᴴ -
      (1 / 2 : ℂ) • ((L j)ᴴ * L j * ρ + ρ * ((L j)ᴴ * L j)))

/-- Multichannel complex GKLS leakage sum rule: tr(Q 𝓛(RR†)) = Σⱼ γⱼ tr((Q Lⱼ R)(Q Lⱼ R)†). -/
theorem complex_gkls_multi_leakage {n ι : Type*} [Fintype n] [Fintype ι]
    (Q K R : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ)
    (hQ : Q * Q = Q) (hHerm : Qᴴ = Q)
    (hLeft : Q * (R * Rᴴ) = 0) (hRight : R * Rᴴ * Q = 0) :
    trace (Q * gklsMultiChannel K γ L (R * Rᴴ)) =
      ∑ j, (γ j : ℂ) * trace ((Q * L j * R) * (Q * L j * R)ᴴ) := by
  have hDiss (j : ι) : trace (Q * (L j * (R * Rᴴ) * (L j)ᴴ -
      (1 / 2 : ℂ) • ((L j)ᴴ * L j * (R * Rᴴ) + R * Rᴴ * ((L j)ᴴ * L j)))) =
      trace ((Q * L j * R) * (Q * L j * R)ᴴ) := by
    have h := (complex_gkls_single_leakage Q 0 (L j) R hQ hHerm hLeft hRight).1
    simpa [gklsSingleChannel] using h
  have hComm : trace (Q * ((-Complex.I) • (K * (R * Rᴴ) - R * Rᴴ * K))) = 0 := by
    have h := (complex_gkls_single_leakage Q K 0 R hQ hHerm hLeft hRight).1
    simpa [gklsSingleChannel] using h
  rw [gklsMultiChannel, Matrix.mul_add, trace_add, hComm, zero_add, Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, trace_smul, hDiss j, smul_eq_mul]

/-- With nonnegative rates the multichannel leakage is a nonnegative real number. -/
theorem complex_gkls_multi_leakage_nonneg {n ι : Type*} [Fintype n] [Fintype ι]
    (Q K R : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ)
    (hQ : Q * Q = Q) (hHerm : Qᴴ = Q)
    (hLeft : Q * (R * Rᴴ) = 0) (hRight : R * Rᴴ * Q = 0) (hRates : ∀ j, 0 ≤ γ j) :
    0 ≤ trace (Q * gklsMultiChannel K γ L (R * Rᴴ)) := by
  rw [complex_gkls_multi_leakage Q K R γ L hQ hHerm hLeft hRight]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (Complex.zero_le_real.mpr (hRates j))
      (Matrix.posSemidef_self_mul_conjTranspose (Q * L j * R)).trace_nonneg

/-- Zero-leakage equivalence: with nonnegative rates, `R Rinv = P` and `P R = R`, the
instantaneous leakage vanishes iff `Q Lⱼ P = 0` for every channel with positive rate. -/
theorem complex_gkls_multi_leakage_zero_iff {n ι : Type*} [Fintype n] [Fintype ι]
    (P Q K R Rinv : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ)
    (hQ : Q * Q = Q) (hHerm : Qᴴ = Q)
    (hLeft : Q * (R * Rᴴ) = 0) (hRight : R * Rᴴ * Q = 0) (hRates : ∀ j, 0 ≤ γ j)
    (hRinv : R * Rinv = P) (hPR : P * R = R) :
    trace (Q * gklsMultiChannel K γ L (R * Rᴴ)) = 0 ↔
      ∀ j, 0 < γ j → Q * L j * P = 0 := by
  rw [complex_gkls_multi_leakage Q K R γ L hQ hHerm hLeft hRight]
  have hTerm (j : ι) : 0 ≤ (γ j : ℂ) * trace ((Q * L j * R) * (Q * L j * R)ᴴ) :=
    mul_nonneg (Complex.zero_le_real.mpr (hRates j))
      (Matrix.posSemidef_self_mul_conjTranspose (Q * L j * R)).trace_nonneg
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => hTerm j]
  constructor
  · intro hAll j hPos
    have hZero := hAll j (Finset.mem_univ j)
    have hγ : (γ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPos.ne'
    have hQLR : Q * L j * R = 0 :=
      Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
        ((mul_eq_zero.mp hZero).resolve_left hγ)
    rw [← hRinv, ← Matrix.mul_assoc, hQLR, zero_mul]
  · intro hInv j _
    rcases (hRates j).lt_or_eq with hPos | hEq
    · have hQLR : Q * L j * R = 0 := by
        rw [← hPR, ← Matrix.mul_assoc, hInv j hPos, zero_mul]
      rw [hQLR, zero_mul, trace_zero, mul_zero]
    · rw [← hEq, Complex.ofReal_zero, zero_mul]


-- ==== appended: R-QI22-QI63-QA32 (Claude Opus 5.5 medium, 2026-12-25) ==== QA-32: finite-time support invariance

/-- Effective non-Hermitian Hamiltonian `K_eff = K − (i/2) Σⱼ γⱼ Lⱼ† Lⱼ` of the GKLS generator. -/
noncomputable def gklsEffHam {n ι : Type*} [Fintype n] [Fintype ι]
    (K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) : Matrix n n ℂ :=
  K - (Complex.I / 2) • ∑ j, (γ j : ℂ) • ((L j)ᴴ * L j)

/-- Matrix of the GKLS superoperator on the vectorized index `n × n`: the column at `(k, l)` is
the image `𝓛(E_{kl})` of the matrix unit, read entrywise. -/
noncomputable def gklsSuperMatrix {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  Matrix.of fun p q => gklsMultiChannel K γ L (Matrix.single q.1 q.2 1) p.1 p.2

/-- GKLS evolution `ρ(t) = exp(t 𝓛) ρ`, with `exp` the matrix exponential of the
vectorized generator. -/
noncomputable def gklsEvolution {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) (t : ℝ) (ρ : Matrix n n ℂ) :
    Matrix n n ℂ :=
  Matrix.of fun i j =>
    (NormedSpace.exp ((t : ℂ) • gklsSuperMatrix K γ L) *ᵥ fun q => ρ q.1 q.2) (i, j)

/-- The GKLS generator as a `ℂ`-linear map (proof-only). -/
private noncomputable def gklsLin {n ι : Type*} [Fintype n] [Fintype ι]
    (K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := gklsMultiChannel K γ L
  map_add' X Y := by
    have hTerm : ∀ j, (γ j : ℂ) • (L j * (X + Y) * (L j)ᴴ - (1 / 2 : ℂ) •
        ((L j)ᴴ * L j * (X + Y) + (X + Y) * ((L j)ᴴ * L j))) =
        (γ j : ℂ) • (L j * X * (L j)ᴴ - (1 / 2 : ℂ) • ((L j)ᴴ * L j * X + X * ((L j)ᴴ * L j))) +
        (γ j : ℂ) • (L j * Y * (L j)ᴴ - (1 / 2 : ℂ) • ((L j)ᴴ * L j * Y + Y * ((L j)ᴴ * L j))) := by
      intro j
      simp only [Matrix.mul_add, Matrix.add_mul]
      module
    simp only [gklsMultiChannel]
    rw [Finset.sum_congr rfl fun j _ => hTerm j, Finset.sum_add_distrib]
    simp only [Matrix.mul_add, Matrix.add_mul]
    module
  map_smul' c X := by
    have hTerm : ∀ j, (γ j : ℂ) • (L j * (c • X) * (L j)ᴴ - (1 / 2 : ℂ) •
        ((L j)ᴴ * L j * (c • X) + (c • X) * ((L j)ᴴ * L j))) =
        c • ((γ j : ℂ) • (L j * X * (L j)ᴴ - (1 / 2 : ℂ) •
          ((L j)ᴴ * L j * X + X * ((L j)ᴴ * L j)))) := by
      intro j
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      module
    simp only [gklsMultiChannel, RingHom.id_apply]
    rw [Finset.sum_congr rfl fun j _ => hTerm j, ← Finset.smul_sum]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    module

private lemma gklsLin_apply {n ι : Type*} [Fintype n] [Fintype ι]
    (K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) (X : Matrix n n ℂ) :
    gklsLin K γ L X = gklsMultiChannel K γ L X := rfl

/-- The vectorized generator acts as `𝓛` on vectorized matrices. -/
private lemma gklsSuperMatrix_mulVec {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) (v : n × n → ℂ) :
    gklsSuperMatrix K γ L *ᵥ v =
      fun p => gklsMultiChannel K γ L (Matrix.of fun i j => v (i, j)) p.1 p.2 := by
  funext p
  have hDecomp : (Matrix.of fun i j => v (i, j)) =
      ∑ q : n × n, v q • Matrix.single q.1 q.2 (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Matrix.of fun i j => v (i, j))]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one, Matrix.of_apply]
  rw [hDecomp, ← gklsLin_apply, map_sum]
  simp only [map_smul, gklsLin_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, gklsSuperMatrix, Matrix.of_apply]
  exact Finset.sum_congr rfl fun q _ => mul_comm _ _

/-- Left half of the support invariance of the generator, for a generic complement `Q`. -/
private lemma gkls_left_support {n ι : Type*} [Fintype n] [Fintype ι]
    (P Q K Y : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ)
    (hQP : Q * P = 0) (hJump : ∀ j, Q * L j * P = 0) :
    Q * gklsMultiChannel K γ L (P * Y * P) =
      (-Complex.I) • (Q * gklsEffHam K γ L * P * (Y * P)) := by
  have hComm : Q * (K * (P * Y * P) - P * Y * P * K) = Q * K * P * (Y * P) := by
    rw [Matrix.mul_sub, show Q * (P * Y * P * K) = Q * P * (Y * P * K) by
      simp only [Matrix.mul_assoc], hQP, Matrix.zero_mul, sub_zero]
    simp only [Matrix.mul_assoc]
  have hDiss : ∀ j, Q * (L j * (P * Y * P) * (L j)ᴴ - (1 / 2 : ℂ) •
      ((L j)ᴴ * L j * (P * Y * P) + P * Y * P * ((L j)ᴴ * L j))) =
      -((1 / 2 : ℂ) • (Q * ((L j)ᴴ * L j) * P * (Y * P))) := by
    intro j
    have h1 : Q * (L j * (P * Y * P) * (L j)ᴴ) = 0 := by
      rw [show Q * (L j * (P * Y * P) * (L j)ᴴ) = Q * L j * P * (Y * P * (L j)ᴴ) by
        simp only [Matrix.mul_assoc], hJump j, Matrix.zero_mul]
    have h2 : Q * (P * Y * P * ((L j)ᴴ * L j)) = 0 := by
      rw [show Q * (P * Y * P * ((L j)ᴴ * L j)) = Q * P * (Y * P * ((L j)ᴴ * L j)) by
        simp only [Matrix.mul_assoc], hQP, Matrix.zero_mul]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, h1, h2, add_zero, zero_sub]
    simp only [Matrix.mul_assoc]
  rw [gklsMultiChannel, Matrix.mul_add, Matrix.mul_smul, hComm, Matrix.mul_sum]
  simp only [Matrix.mul_smul, hDiss]
  rw [gklsEffHam, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_sum, Finset.sum_mul, Finset.sum_mul,
    smul_sub, Finset.smul_sum, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_neg, smul_smul]
  congr 2
  linear_combination (γ j : ℂ) / 2 * Complex.I_sq

/-- The generator commutes with `†` for a Hermitian Hamiltonian and real rates. -/
private lemma gkls_conjTranspose {n ι : Type*} [Fintype n] [Fintype ι]
    (K X : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) (hHermK : Kᴴ = K) :
    (gklsMultiChannel K γ L X)ᴴ = gklsMultiChannel K γ L Xᴴ := by
  have h1 : star (-Complex.I) • (Xᴴ * K - K * Xᴴ) = (-Complex.I) • (K * Xᴴ - Xᴴ * K) := by
    rw [show star (-Complex.I) = Complex.I by simp]
    module
  have h2 : ∀ j, ((γ j : ℂ) • (L j * X * (L j)ᴴ - (1 / 2 : ℂ) •
      ((L j)ᴴ * L j * X + X * ((L j)ᴴ * L j))))ᴴ =
      (γ j : ℂ) • (L j * Xᴴ * (L j)ᴴ - (1 / 2 : ℂ) •
        ((L j)ᴴ * L j * Xᴴ + Xᴴ * ((L j)ᴴ * L j))) := by
    intro j
    rw [Matrix.conjTranspose_smul, show star (γ j : ℂ) = (γ j : ℂ) from Complex.conj_ofReal _]
    refine congrArg ((γ j : ℂ) • ·) ?_
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      show star (1 / 2 : ℂ) = 1 / 2 by simp]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [add_comm (Xᴴ * _)]
  unfold gklsMultiChannel
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hHermK, Matrix.conjTranspose_sum, h1,
    Finset.sum_congr rfl fun j _ => h2 j]

/-- **Generator-level support invariance** (sufficiency half of Baumgartner–Narnhofer 2008,
Lemma 11). For a Hermitian projector `P`, a Hermitian Hamiltonian `K` and real rates: if
`(1 − P) Lⱼ P = 0` for every channel and `(1 − P) K_eff P = 0`, then `𝓛` maps operators supported
in `P` (`(1 − P) X = 0 = X (1 − P)`) to operators supported in `P`. -/
theorem gkls_generator_preserves_support {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (P K X : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ)
    (hIdem : P * P = P) (hHermP : Pᴴ = P) (hHermK : Kᴴ = K)
    (hJump : ∀ j, (1 - P) * L j * P = 0) (hEff : (1 - P) * gklsEffHam K γ L * P = 0)
    (hLeft : (1 - P) * X = 0) (hRight : X * (1 - P) = 0) :
    (1 - P) * gklsMultiChannel K γ L X = 0 ∧ gklsMultiChannel K γ L X * (1 - P) = 0 := by
  have hQP : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hIdem, sub_self]
  have hX : X = P * X * P := by
    have h1 : X = P * X := by
      have := hLeft; rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this; exact this
    have h2 : X = X * P := by
      have := hRight; rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this; exact this
    rw [← h1]; exact h2
  have hXH : Xᴴ = P * Xᴴ * P := by
    conv_lhs => rw [hX]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hHermP, Matrix.mul_assoc]
  have hQH : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hHermP]
  have hL : (1 - P) * gklsMultiChannel K γ L X = 0 := by
    rw [hX, gkls_left_support P (1 - P) K X γ L hQP hJump, hEff, Matrix.zero_mul, smul_zero]
  refine ⟨hL, ?_⟩
  have hL' : (1 - P) * gklsMultiChannel K γ L Xᴴ = 0 := by
    rw [hXH, gkls_left_support P (1 - P) K Xᴴ γ L hQP hJump, hEff, Matrix.zero_mul, smul_zero]
  have h := congrArg Matrix.conjTranspose hL'
  rw [Matrix.conjTranspose_mul, gkls_conjTranspose K Xᴴ γ L hHermK,
    Matrix.conjTranspose_conjTranspose, hQH,
    Matrix.conjTranspose_zero] at h
  exact h

/-- **Finite-time support invariance** (sufficiency half of Baumgartner–Narnhofer 2008,
Lemma 11: `P` is a collecting subspace). Under the hypotheses of
`gkls_generator_preserves_support`, if `ρ` is supported in `P` then so is `exp(t 𝓛) ρ` for every
real `t`, in particular for all `t ≥ 0`. -/
theorem gkls_evolution_preserves_support {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (P K ρ : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ)
    (hIdem : P * P = P) (hHermP : Pᴴ = P) (hHermK : Kᴴ = K)
    (hJump : ∀ j, (1 - P) * L j * P = 0) (hEff : (1 - P) * gklsEffHam K γ L * P = 0)
    (hLeft : (1 - P) * ρ = 0) (hRight : ρ * (1 - P) = 0) (t : ℝ) :
    (1 - P) * gklsEvolution K γ L t ρ = 0 ∧ gklsEvolution K γ L t ρ * (1 - P) = 0 := by
  set Q : Matrix n n ℂ := 1 - P
  let W : Submodule ℂ (n × n → ℂ) :=
    { carrier := {v | Q * Matrix.of (fun i j => v (i, j)) = 0 ∧
        Matrix.of (fun i j => v (i, j)) * Q = 0}
      add_mem' := by
        rintro v w ⟨hv1, hv2⟩ ⟨hw1, hw2⟩
        refine ⟨?_, ?_⟩
        · have : Matrix.of (fun i j => (v + w) (i, j)) =
              Matrix.of (fun i j => v (i, j)) + Matrix.of (fun i j => w (i, j)) := by
            ext; rfl
          rw [this, Matrix.mul_add, hv1, hw1, add_zero]
        · have : Matrix.of (fun i j => (v + w) (i, j)) =
              Matrix.of (fun i j => v (i, j)) + Matrix.of (fun i j => w (i, j)) := by
            ext; rfl
          rw [this, Matrix.add_mul, hv2, hw2, add_zero]
      zero_mem' := by
        have : Matrix.of (fun i j => (0 : n × n → ℂ) (i, j)) = 0 := by ext; rfl
        exact ⟨by rw [this, Matrix.mul_zero], by rw [this, Matrix.zero_mul]⟩
      smul_mem' := by
        rintro c v ⟨hv1, hv2⟩
        have : Matrix.of (fun i j => (c • v) (i, j)) = c • Matrix.of (fun i j => v (i, j)) := by
          ext; rfl
        exact ⟨by rw [this, Matrix.mul_smul, hv1, smul_zero],
          by rw [this, Matrix.smul_mul, hv2, smul_zero]⟩ }
  let S : Subalgebra ℂ (Matrix (n × n) (n × n) ℂ) :=
    { carrier := {B | ∀ v ∈ W, B *ᵥ v ∈ W}
      mul_mem' := by
        intro A B hA hB v hv
        rw [← Matrix.mulVec_mulVec]; exact hA _ (hB v hv)
      one_mem' := by intro v hv; rwa [Matrix.one_mulVec]
      add_mem' := by
        intro A B hA hB v hv
        rw [Matrix.add_mulVec]; exact W.add_mem (hA v hv) (hB v hv)
      zero_mem' := by intro v _; rw [Matrix.zero_mulVec]; exact W.zero_mem
      algebraMap_mem' := by
        intro c v hv
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
        exact W.smul_mem c hv }
  have hGen : gklsSuperMatrix K γ L ∈ S := by
    intro v hv
    rw [gklsSuperMatrix_mulVec]
    exact gkls_generator_preserves_support P K _ γ L hIdem hHermP hHermK hJump hEff hv.1 hv.2
  have hClosed : IsClosed (S : Set (Matrix (n × n) (n × n) ℂ)) :=
    (Subalgebra.toSubmodule S).isClosed_of_finiteDimensional
  have hExp : NormedSpace.exp ((t : ℂ) • gklsSuperMatrix K γ L) ∈ S :=
    NormedSpace.exp_mem (R := ℂ) hClosed (S.smul_mem hGen (t : ℂ))
  have hρ : (fun q : n × n => ρ q.1 q.2) ∈ W := ⟨hLeft, hRight⟩
  exact hExp _ hρ

/-- **Trace annihilation.** The GKLS generator is traceless: `tr 𝓛(X) = 0` for every `X`. -/
theorem gkls_trace_generator {n ι : Type*} [Fintype n] [Fintype ι]
    (K X : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) :
    trace (gklsMultiChannel K γ L X) = 0 := by
  have hDiss : ∀ j, trace (L j * X * (L j)ᴴ - (1 / 2 : ℂ) •
      ((L j)ᴴ * L j * X + X * ((L j)ᴴ * L j))) = 0 := by
    intro j
    rw [trace_sub, trace_smul, trace_add, trace_mul_comm (L j * X), ← Matrix.mul_assoc,
      trace_mul_comm X, smul_eq_mul]
    ring
  rw [gklsMultiChannel, trace_add, trace_smul, trace_sub, trace_mul_comm K, sub_self, smul_zero,
    zero_add, trace_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [trace_smul, hDiss j, smul_zero]

/-- Trace of the unvectorized image of the vectorized generator vanishes (proof-only). -/
private lemma gkls_trace_superMatrix_mulVec {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] (K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) (c : ℂ)
    (w : n × n → ℂ) :
    trace (Matrix.of fun i j => ((c • gklsSuperMatrix K γ L) *ᵥ w) (i, j)) = 0 := by
  rw [Matrix.smul_mulVec, gklsSuperMatrix_mulVec]
  have h : (Matrix.of fun i j => (c • fun p : n × n =>
      gklsMultiChannel K γ L (Matrix.of fun a b => w (a, b)) p.1 p.2) (i, j)) =
      c • gklsMultiChannel K γ L (Matrix.of fun a b => w (a, b)) := by
    ext i j; rfl
  rw [h, trace_smul, gkls_trace_generator, smul_zero]

/-- **Trace preservation.** `tr(exp(t 𝓛) ρ) = tr ρ` for every real `t`. -/
theorem gkls_evolution_trace {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) (t : ℝ) (ρ : Matrix n n ℂ) :
    trace (gklsEvolution K γ L t ρ) = trace ρ := by
  set A : Matrix (n × n) (n × n) ℂ := (t : ℂ) • gklsSuperMatrix K γ L
  set v : n × n → ℂ := fun q => ρ q.1 q.2
  let ψ : Matrix (n × n) (n × n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun B => trace (Matrix.of fun i j => (B *ᵥ v) (i, j))
      map_add' := fun B C => by
        rw [← trace_add]; congr 1; ext i j; simp [Matrix.add_mulVec]
      map_smul' := fun c B => by
        rw [RingHom.id_apply, smul_eq_mul, ← smul_eq_mul, ← trace_smul]; congr 1; ext i j
        simp [Matrix.smul_mulVec] }
  have hψ : ∀ k : ℕ, 1 ≤ k → ψ (A ^ k) = 0 := by
    intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    change trace (Matrix.of fun i j => ((A ^ (k + 1)) *ᵥ v) (i, j)) = 0
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact gkls_trace_superMatrix_mulVec K γ L (t : ℂ) _
  have hSum : Summable fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k := by
    let _ : NormedRing (Matrix (n × n) (n × n) ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix (n × n) (n × n) ℂ) := Matrix.linftyOpNormedAlgebra
    exact NormedSpace.expSeries_summable' A
  have hMap : ψ (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k) =
      ∑' k : ℕ, ψ (((k.factorial : ℂ)⁻¹) • A ^ k) :=
    (LinearMap.toContinuousLinearMap ψ).map_tsum hSum
  have hEval : ψ (NormedSpace.exp A) = ψ 1 := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    change ψ (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • A ^ k) = ψ 1
    rw [hMap, tsum_eq_single 0]
    · simp
    · intro k hk
      change ψ (((k.factorial : ℂ)⁻¹) • A ^ k) = 0
      rw [map_smul, hψ k (Nat.one_le_iff_ne_zero.mpr hk), smul_zero]
  change ψ (NormedSpace.exp A) = trace ρ
  rw [hEval]
  change trace (Matrix.of fun i j => ((1 : Matrix (n × n) (n × n) ℂ) *ᵥ v) (i, j)) = trace ρ
  rw [Matrix.one_mulVec]
  rfl

/-- **Hermiticity preservation.** For a Hermitian Hamiltonian and real rates,
`(exp(t 𝓛) ρ)† = exp(t 𝓛) ρ†` for every real `t`; in particular Hermitian states stay Hermitian. -/
theorem gkls_evolution_conjTranspose {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) (hHermK : Kᴴ = K) (t : ℝ)
    (ρ : Matrix n n ℂ) :
    (gklsEvolution K γ L t ρ)ᴴ = gklsEvolution K γ L t ρᴴ := by
  let J : (n × n → ℂ) → (n × n → ℂ) := fun v q => star (v (q.2, q.1))
  have hJadd : ∀ v w, J (v + w) = J v + J w := fun v w => by
    funext q; simp [J]
  have hJsmul : ∀ (r : ℝ) (v : n × n → ℂ), J (r • v) = r • J v := fun r v => by
    funext q; simp [J, Complex.real_smul]
  let S : Subalgebra ℝ (Matrix (n × n) (n × n) ℂ) :=
    { carrier := {B | ∀ v, B *ᵥ J v = J (B *ᵥ v)}
      mul_mem' := by
        intro A B hA hB v
        rw [← Matrix.mulVec_mulVec, hB, hA, Matrix.mulVec_mulVec]
      one_mem' := by intro v; rw [Matrix.one_mulVec, Matrix.one_mulVec]
      add_mem' := by
        intro A B hA hB v
        rw [Matrix.add_mulVec, Matrix.add_mulVec, hA, hB, hJadd]
      zero_mem' := by
        intro v; rw [Matrix.zero_mulVec, Matrix.zero_mulVec]; funext q; simp [J]
      algebraMap_mem' := by
        intro r v
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, Matrix.one_mulVec, hJsmul] }
  have hGen : gklsSuperMatrix K γ L ∈ S := by
    intro v
    rw [gklsSuperMatrix_mulVec, gklsSuperMatrix_mulVec]
    have hX : (Matrix.of fun i j => J v (i, j)) = (Matrix.of fun i j => v (i, j))ᴴ := by
      ext i j; rfl
    rw [hX, ← gkls_conjTranspose K _ γ L hHermK]
    rfl
  have hClosed : IsClosed (S : Set (Matrix (n × n) (n × n) ℂ)) :=
    (Subalgebra.toSubmodule S).isClosed_of_finiteDimensional
  have hA : ((t : ℂ) • gklsSuperMatrix K γ L) ∈ S := by
    rw [Complex.coe_smul]
    exact S.smul_mem hGen t
  have hExp := NormedSpace.exp_mem (R := ℝ) hClosed hA (fun q => ρ q.1 q.2)
  ext i j
  simp only [gklsEvolution, Matrix.conjTranspose_apply, Matrix.of_apply]
  exact (congrFun hExp (i, j)).symm

-- BEGIN QA-32 finite-time invariance (Claude Opus 5.5 medium, 2026-12-25)

/-- Abstract invariance: an idempotent linear `Pm` whose range `G` preserves stays invariant
along right-differentiable solutions of `ρ' = G ρ`. -/
private lemma linear_invariance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (G Pm : E →ₗ[ℝ] E) (hIdem : ∀ X, Pm (Pm X) = Pm X)
    (hPres : ∀ X, Pm X = X → Pm (G X) = G X) (ρ : ℝ → E)
    (hCont : ContinuousOn ρ (Set.Ici 0))
    (hDeriv : ∀ t, 0 ≤ t → HasDerivWithinAt ρ (G (ρ t)) (Set.Ici t) t)
    (hInit : Pm (ρ 0) = ρ 0) (t : ℝ) (ht : 0 ≤ t) : Pm (ρ t) = ρ t := by
  let M : E →ₗ[ℝ] E := G - Pm ∘ₗ G
  let Mc := LinearMap.toContinuousLinearMap M
  let Pc := LinearMap.toContinuousLinearMap Pm
  have hDecomp : ∀ s, G (ρ s) - Pm (G (ρ s)) = M (ρ s - Pm (ρ s)) := by
    intro s
    have hG := hPres (Pm (ρ s)) (hIdem _)
    simp only [M, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hG]
    abel
  have hEq : Set.EqOn (fun s => ρ s - Pm (ρ s)) (fun _ => 0) (Set.Icc 0 t) := by
    refine ODE_solution_unique (v := fun _ X => Mc X) (K := ‖Mc‖₊)
      (fun _ => Mc.lipschitzWith) ?_ ?_ continuousOn_const ?_ ?_
    · exact (hCont.mono Set.Icc_subset_Ici_self).sub
        (Pc.continuous.comp_continuousOn (hCont.mono Set.Icc_subset_Ici_self))
    · intro s hs
      have h1 := hDeriv s hs.1
      have h2 := Pc.hasFDerivAt.comp_hasDerivWithinAt s h1
      have h3 : HasDerivWithinAt (fun s => ρ s - Pm (ρ s)) (G (ρ s) - Pm (G (ρ s)))
          (Set.Ici s) s := h1.sub h2
      rw [hDecomp s] at h3
      exact h3
    · intro s _
      simp only [map_zero]
      exact hasDerivWithinAt_const _ _ _
    · simp [hInit]
  have h := hEq ⟨ht, le_rfl⟩
  simp only [sub_eq_zero] at h
  exact h.symm

/-- **Finite-time support invariance.** Let `P` be a Hermitian projector with complement
`Q = 1 − P`, `K` Hermitian, and suppose no positive-or-negative-rate jump leaves the support
(`Q Lⱼ P = 0` whenever `γⱼ ≠ 0`) and the effective Hamiltonian
`K − (i/2) Σⱼ γⱼ Lⱼ†Lⱼ` does not map the support out of itself (`Q H_eff P = 0`). Then every
solution of `ρ' = 𝓛 ρ` on `t ≥ 0` with `P ρ(0) P = ρ(0)` satisfies `P ρ(t) P = ρ(t)` for all
`t ≥ 0`. -/
theorem complex_gkls_support_invariant {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (P Q K : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ)
    (hP : P * P = P) (hPHerm : Pᴴ = P) (hPQ : P + Q = 1) (hK : Kᴴ = K)
    (hJump : ∀ j, γ j ≠ 0 → Q * L j * P = 0)
    (hEff : Q * (K - (Complex.I / 2) • ∑ j, (γ j : ℂ) • ((L j)ᴴ * L j)) * P = 0)
    (ρ : ℝ → Matrix n n ℂ) (hCont : ContinuousOn ρ (Set.Ici 0))
    (hDeriv : ∀ t, 0 ≤ t → HasDerivWithinAt ρ (gklsMultiChannel K γ L (ρ t)) (Set.Ici t) t)
    (hInit : P * ρ 0 * P = ρ 0) :
    ∀ t, 0 ≤ t → P * ρ t * P = ρ t := by
  -- Algebraic facts about the projector.
  have hQ : Q = 1 - P := eq_sub_of_add_eq' hPQ
  have hQP : Q * P = 0 := by rw [hQ, Matrix.sub_mul, Matrix.one_mul, hP, sub_self]
  -- The generator is additive and commutes with `ᴴ` (Hermitian `K`, real rates).
  have hAdd : ∀ A B : Matrix n n ℂ, gklsMultiChannel K γ L (A + B) =
      gklsMultiChannel K γ L A + gklsMultiChannel K γ L B := by
    intro A B
    simp only [gklsMultiChannel, Matrix.mul_add, Matrix.add_mul, smul_add, smul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  have hSmul : ∀ (c : ℂ) (A : Matrix n n ℂ), gklsMultiChannel K γ L (c • A) =
      c • gklsMultiChannel K γ L A := by
    intro c A
    simp only [gklsMultiChannel, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub,
      Finset.smul_sum, smul_comm c]
  have hStar : ∀ A : Matrix n n ℂ, (gklsMultiChannel K γ L A)ᴴ = gklsMultiChannel K γ L Aᴴ := by
    intro A
    rw [gklsMultiChannel, gklsMultiChannel, conjTranspose_add, conjTranspose_smul,
      conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hK, conjTranspose_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Complex.star_def, map_neg, Complex.conj_I, neg_neg, neg_smul, ← smul_neg, neg_sub]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : star (γ j : ℂ) = (γ j : ℂ) := Complex.conj_ofReal _
      have h2 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
      simp only [conjTranspose_smul, conjTranspose_sub, conjTranspose_add, conjTranspose_mul,
        conjTranspose_conjTranspose, h1, h2, Matrix.mul_assoc]
      rw [add_comm (Aᴴ * _)]
  -- Left leakage of a supported matrix vanishes.
  have hLeft : ∀ X : Matrix n n ℂ, P * X * P = X → Q * gklsMultiChannel K γ L X = 0 := by
    intro X hX
    have hPX : P * X = X := by rw [← hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP]
    have hQX : Q * X = 0 := by rw [← hPX, ← Matrix.mul_assoc, hQP, Matrix.zero_mul]
    have hTerm : ∀ j, Q * ((γ j : ℂ) • (L j * X * (L j)ᴴ -
        (1 / 2 : ℂ) • ((L j)ᴴ * L j * X + X * ((L j)ᴴ * L j)))) =
        -((1 / 2 : ℂ) • ((γ j : ℂ) • (Q * ((L j)ᴴ * L j) * P * X))) := by
      intro j
      by_cases hγ : γ j = 0
      · simp [hγ]
      have hQLX : Q * L j * X = 0 := by
        rw [← hPX, ← Matrix.mul_assoc, hJump j hγ, Matrix.zero_mul]
      rw [Matrix.mul_assoc _ P X, hPX]
      simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, hQLX,
        hQX, Matrix.zero_mul, zero_sub, smul_neg, add_zero]
      rw [smul_comm]
    have hExpand : Q * gklsMultiChannel K γ L X =
        (-Complex.I) • (Q * (K - (Complex.I / 2) • ∑ j, (γ j : ℂ) • ((L j)ᴴ * L j)) * P * X) := by
      have hS : Q * (∑ j, (γ j : ℂ) • ((L j)ᴴ * L j)) * P * X =
          ∑ j, (γ j : ℂ) • (Q * ((L j)ᴴ * L j) * P * X) := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      calc Q * gklsMultiChannel K γ L X
          = (-Complex.I) • (Q * K * X) +
              ∑ j, -((1 / 2 : ℂ) • ((γ j : ℂ) • (Q * ((L j)ᴴ * L j) * P * X))) := by
            rw [gklsMultiChannel, Matrix.mul_add, Matrix.mul_sum,
              Finset.sum_congr rfl fun j _ => hTerm j, Matrix.mul_smul, Matrix.mul_sub,
              ← Matrix.mul_assoc Q X K, hQX, Matrix.zero_mul, sub_zero, ← Matrix.mul_assoc]
        _ = (-Complex.I) • (Q * K * P * X) -
              (1 / 2 : ℂ) • (Q * (∑ j, (γ j : ℂ) • ((L j)ᴴ * L j)) * P * X) := by
            rw [hS, Matrix.mul_assoc (Q * K) P X, hPX, Finset.sum_neg_distrib, ← Finset.smul_sum,
              sub_eq_add_neg]
        _ = _ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.smul_mul, smul_sub, smul_smul]
            congr 2
            ring_nf
            rw [Complex.I_sq]
            ring
    rw [hExpand, hEff, Matrix.zero_mul, smul_zero]
  -- Hence `𝓛` maps supported matrices to supported matrices.
  have hPres : ∀ X : Matrix n n ℂ, P * X * P = X →
      P * gklsMultiChannel K γ L X * P = gklsMultiChannel K γ L X := by
    intro X hX
    have hXs : P * Xᴴ * P = Xᴴ := by
      conv_rhs => rw [← hX]
      rw [conjTranspose_mul, conjTranspose_mul, hPHerm, Matrix.mul_assoc]
    have hR : gklsMultiChannel K γ L X * Q = 0 := by
      have hQHerm : Qᴴ = Q := by
        rw [hQ, conjTranspose_sub, conjTranspose_one, hPHerm]
      have h := congrArg conjTranspose (hLeft Xᴴ hXs)
      rwa [conjTranspose_mul, hStar, conjTranspose_conjTranspose, hQHerm,
        conjTranspose_zero] at h
    have hL := hLeft X hX
    set Y := gklsMultiChannel K γ L X
    have h1 : Y = P * Y := by
      calc Y = (P + Q) * Y := by rw [hPQ, Matrix.one_mul]
        _ = P * Y := by rw [Matrix.add_mul, hL, add_zero]
    calc P * Y * P = P * Y * (P + Q) := by
          rw [Matrix.mul_add, Matrix.mul_assoc P Y Q, hR, Matrix.mul_zero, add_zero]
      _ = P * Y := by rw [hPQ, Matrix.mul_one]
      _ = Y := h1.symm
  -- Linear-ODE uniqueness (abstract lemma) with the entrywise sup norm on matrices.
  have hR : ∀ (r : ℝ) (A : Matrix n n ℂ), r • A = (r : ℂ) • A := by
    intro r A; ext i j; simp [Complex.real_smul]
  let _ : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
  let G : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := gklsMultiChannel K γ L
      map_add' := hAdd
      map_smul' := fun r A => by
        simp only [RingHom.id_apply]
        rw [hR, hSmul, hR] }
  let Pm : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := fun X => P * X * P
      map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hIdem : ∀ X, Pm (Pm X) = Pm X := by
    intro X
    change P * (P * X * P) * P = P * X * P
    simp only [← Matrix.mul_assoc, hP]
    rw [Matrix.mul_assoc _ P P, hP]
  intro t ht
  exact linear_invariance G Pm hIdem hPres ρ hCont hDeriv hInit t ht
-- END QA-32 finite-time invariance

end Coelestis.AdvancedQuantum
