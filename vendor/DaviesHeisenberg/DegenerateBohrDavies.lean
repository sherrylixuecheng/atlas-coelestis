/-
  DegenerateBohrDavies.lean
  Section 3 formalization:
  - Basis-independent degenerate-eigenspace omega = 0 Dirichlet identity (arbitrary multiplicities)
  - Rank-1 eigenbasis pinching counterexample & intra-eigenspace dephasing witness
  - Exact characterization of v1's inverted-KMS pathology (hot-Gibbs stationarity,
    negative-Dirichlet open cone q^2*b < a < b, exact global minimum and attainment)
  - Exact n-dimensional pairwise +-omega weighted-commutator Dirichlet identity & positivity
  - Complete formal proof of repaired Proposition 1 (witness lower bound)
  - Exact discrepancy formula & single-block indefiniteness refuting v1 Lemma 2
  Compiled with Lean 4.36.0 (-DwarningAsError=true, 0 sorry, 0 native_decide).
-/

import RatFieldCore

namespace DaviesHeisenberg

section DegenerateBohrAlg

variable {F : Type} [Lean.Grind.Field F]

/-- Single-channel Heisenberg Lindbladian block:
    L_block(gamma, L)(O) = gamma * (L^T O L - (1/2)(L^T L O + O L^T L)). -/
def lindbladBlock {n : Nat} (gamma : F) (L O : Mat F n) : Mat F n :=
  matScale gamma
    (matSub (matMul (matMul (matT L) O) L)
      (matScale ((2 : F)⁻¹) (matAntiComm (matMul (matT L) L) O)))

/-- Dirichlet form of a single Lindblad block: -<O, L_block(O)>_sigma. -/
def blockDirichlet {n : Nat} (s : Fin n → F) (gamma : F) (L O : Mat F n) : F :=
  -kmsInner s O (lindbladBlock gamma L O)

/-- Pairwise (+-omega) Dirichlet form with lowering operator L, rate gamma_+,
    partner raising operator L^T, and KMS rate gamma_- = r^-2 * gamma_+ (r = e^{beta*omega/2}). -/
def pairDirichlet {n : Nat} (s : Fin n → F) (gammaPlus r : F) (L O : Mat F n) : F :=
  blockDirichlet s gammaPlus L O +
  blockDirichlet s (gammaPlus * (r⁻¹ * r⁻¹)) (matT L) O

/-- Lowering Bohr intertwining condition: sigma^{1/2} L = r * L * sigma^{1/2},
    i.e., s_i * L_{ij} = r * (L_{ij} * s_j) for all i, j. -/
def IsBohrLowering {n : Nat} (s : Fin n → F) (r : F) (L : Mat F n) : Prop :=
  ∀ i j : Fin n, s i * L i j = r * (L i j * s j)

/-- Symmetry condition L^T = L (for Hermitian / real-symmetric omega=0 coupling S(0)). -/
def IsSymmMat {n : Nat} (A : Mat F n) : Prop := ∀ i j : Fin n, A j i = A i j

/-- Block-diagonal commutation with sigma^{1/2} (r = 1 Bohr intertwining, allowing
    arbitrary eigenvalue degeneracies s_i = s_j with nonzero off-diagonal entries!). -/
def CommutesWithDiag {n : Nat} (s : Fin n → F) (A : Mat F n) : Prop :=
  ∀ i j : Fin n, s i * A i j = A i j * s j

theorem isBohrLowering_transpose {n : Nat} {s : Fin n → F} {r : F} {L : Mat F n}
    (hr : r ≠ 0) (hL : IsBohrLowering s r L) :
    IsBohrLowering s r⁻¹ (matT L) := by
  intro i j
  unfold matT
  have h := hL j i
  grind

theorem kmsInner_jump_bohr {n : Nat} {s : Fin n → F} {r : F} {L : Mat F n}
    (hr : r ≠ 0) (hL : IsBohrLowering s r L) (O : Mat F n) :
    kmsInner s O (matMul (matMul (matT L) O) L) =
    r⁻¹ * kmsInner s (matMul L O) (matMul O L) := by
  unfold kmsInner matMul matT
  have hlhs : finSum (fun i => finSum (fun j => s i * s j * (O i j *
      finSum (fun b => finSum (fun a => L a i * O a b) * L b j)))) =
      finSum (fun i => finSum (fun j => finSum (fun b => finSum (fun a =>
        s i * s j * (O i j * ((L a i * O a b) * L b j)))))) := by
    refine finSum_congr (fun i => finSum_congr (fun j => ?_))
    rw [← finSum_mul_left (O i j), ← finSum_mul_left (s i * s j)]
    refine finSum_congr (fun b => ?_)
    rw [← finSum_mul_right _ (L b j), ← finSum_mul_left (O i j), ← finSum_mul_left (s i * s j)]
  have hrhs : r⁻¹ * finSum (fun a => finSum (fun j => s a * s j *
      (finSum (fun i => L a i * O i j) * finSum (fun b => O a b * L b j)))) =
      finSum (fun a => finSum (fun j => finSum (fun i => finSum (fun b =>
        r⁻¹ * (s a * s j * ((L a i * O i j) * (O a b * L b j))))))) := by
    rw [← finSum_mul_left r⁻¹]
    refine finSum_congr (fun a => ?_)
    rw [← finSum_mul_left r⁻¹]
    refine finSum_congr (fun j => ?_)
    rw [← finSum_mul_right _ (finSum (fun b => O a b * L b j)),
        ← finSum_mul_left (s a * s j), ← finSum_mul_left r⁻¹]
    refine finSum_congr (fun i => ?_)
    rw [← finSum_mul_left (L a i * O i j), ← finSum_mul_left (s a * s j), ← finSum_mul_left r⁻¹]
  rw [hlhs, hrhs]
  have hswap : finSum (fun a => finSum (fun j => finSum (fun i => finSum (fun b =>
      r⁻¹ * (s a * s j * ((L a i * O i j) * (O a b * L b j))))))) =
      finSum (fun j => finSum (fun i => finSum (fun b => finSum (fun a =>
      r⁻¹ * (s a * s j * ((L a i * O i j) * (O a b * L b j))))))) := by
    rw [finSum_comm]
    refine finSum_congr (fun j => ?_)
    rw [finSum_comm]
    refine finSum_congr (fun i => ?_)
    rw [finSum_comm]
  rw [hswap]
  rw [finSum_comm (fun j i => finSum (fun b => finSum (fun a =>
      r⁻¹ * (s a * s j * ((L a i * O i j) * (O a b * L b j))))))]
  refine finSum_congr (fun i => finSum_congr (fun j => finSum_congr (fun b => finSum_congr (fun a => ?_))))
  have hkey := hL a i
  grind

theorem kmsInner_left_antidiss_bohr {n : Nat} {s : Fin n → F} {r : F} {L : Mat F n}
    (hr : r ≠ 0) (hL : IsBohrLowering s r L) (O : Mat F n) :
    kmsInner s O (matMul (matMul (matT L) L) O) =
    r⁻¹ * kmsNormSq s (matMul L O) := by
  unfold kmsNormSq kmsInner matMul matT
  have hlhs : finSum (fun i => finSum (fun j => s i * s j * (O i j *
      finSum (fun k => finSum (fun a => L a i * L a k) * O k j)))) =
      finSum (fun i => finSum (fun j => finSum (fun k => finSum (fun a =>
        s i * s j * (O i j * ((L a i * L a k) * O k j)))))) := by
    refine finSum_congr (fun i => finSum_congr (fun j => ?_))
    rw [← finSum_mul_left (O i j), ← finSum_mul_left (s i * s j)]
    refine finSum_congr (fun k => ?_)
    rw [← finSum_mul_right _ (O k j), ← finSum_mul_left (O i j), ← finSum_mul_left (s i * s j)]
  have hrhs : r⁻¹ * finSum (fun a => finSum (fun j => s a * s j *
      (finSum (fun i => L a i * O i j) * finSum (fun k => L a k * O k j)))) =
      finSum (fun a => finSum (fun j => finSum (fun i => finSum (fun k =>
        r⁻¹ * (s a * s j * ((L a i * O i j) * (L a k * O k j))))))) := by
    rw [← finSum_mul_left r⁻¹]
    refine finSum_congr (fun a => ?_)
    rw [← finSum_mul_left r⁻¹]
    refine finSum_congr (fun j => ?_)
    rw [← finSum_mul_right _ (finSum (fun k => L a k * O k j)),
        ← finSum_mul_left (s a * s j), ← finSum_mul_left r⁻¹]
    refine finSum_congr (fun i => ?_)
    rw [← finSum_mul_left (L a i * O i j), ← finSum_mul_left (s a * s j), ← finSum_mul_left r⁻¹]
  rw [hlhs, hrhs]
  have hswap : finSum (fun a => finSum (fun j => finSum (fun i => finSum (fun k =>
      r⁻¹ * (s a * s j * ((L a i * O i j) * (L a k * O k j))))))) =
      finSum (fun j => finSum (fun i => finSum (fun k => finSum (fun a =>
      r⁻¹ * (s a * s j * ((L a i * O i j) * (L a k * O k j))))))) := by
    rw [finSum_comm]
    refine finSum_congr (fun j => ?_)
    rw [finSum_comm]
    refine finSum_congr (fun i => ?_)
    rw [finSum_comm]
  rw [hswap]
  rw [finSum_comm (fun j i => finSum (fun k => finSum (fun a =>
      r⁻¹ * (s a * s j * ((L a i * O i j) * (L a k * O k j))))))]
  refine finSum_congr (fun i => finSum_congr (fun j => finSum_congr (fun k => finSum_congr (fun a => ?_))))
  have hkey := hL a i
  grind

theorem kmsInner_right_antidiss_bohr {n : Nat} {s : Fin n → F} {r : F} {L : Mat F n}
    (hr : r ≠ 0) (hL : IsBohrLowering s r L) (O : Mat F n) :
    kmsInner s O (matMul O (matMul (matT L) L)) =
    r⁻¹ * kmsNormSq s (matMul O (matT L)) := by
  unfold kmsNormSq kmsInner matMul matT
  have hlhs : finSum (fun i => finSum (fun j => s i * s j * (O i j *
      finSum (fun k => O i k * finSum (fun a => L a k * L a j))))) =
      finSum (fun i => finSum (fun j => finSum (fun k => finSum (fun a =>
        s i * s j * (O i j * (O i k * (L a k * L a j))))))) := by
    refine finSum_congr (fun i => finSum_congr (fun j => ?_))
    rw [← finSum_mul_left (O i j), ← finSum_mul_left (s i * s j)]
    refine finSum_congr (fun k => ?_)
    rw [← finSum_mul_left (O i k), ← finSum_mul_left (O i j), ← finSum_mul_left (s i * s j)]
  have hrhs : r⁻¹ * finSum (fun i => finSum (fun a => s i * s a *
      (finSum (fun j => O i j * L a j) * finSum (fun k => O i k * L a k)))) =
      finSum (fun i => finSum (fun a => finSum (fun j => finSum (fun k =>
        r⁻¹ * (s i * s a * ((O i j * L a j) * (O i k * L a k))))))) := by
    rw [← finSum_mul_left r⁻¹]
    refine finSum_congr (fun i => ?_)
    rw [← finSum_mul_left r⁻¹]
    refine finSum_congr (fun a => ?_)
    rw [← finSum_mul_right _ (finSum (fun k => O i k * L a k)),
        ← finSum_mul_left (s i * s a), ← finSum_mul_left r⁻¹]
    refine finSum_congr (fun j => ?_)
    rw [← finSum_mul_left (O i j * L a j), ← finSum_mul_left (s i * s a), ← finSum_mul_left r⁻¹]
  rw [hlhs, hrhs]
  refine finSum_congr (fun i => ?_)
  have hswap : finSum (fun a => finSum (fun j => finSum (fun k =>
      r⁻¹ * (s i * s a * ((O i j * L a j) * (O i k * L a k)))))) =
      finSum (fun j => finSum (fun k => finSum (fun a =>
      r⁻¹ * (s i * s a * ((O i j * L a j) * (O i k * L a k)))))) := by
    rw [finSum_comm]
    refine finSum_congr (fun j => ?_)
    rw [finSum_comm]
  rw [hswap]
  refine finSum_congr (fun j => finSum_congr (fun k => finSum_congr (fun a => ?_)))
  have hkey := hL a j
  grind

/-- Headline Theorem 5 (Exact Single-Block Bohr Dirichlet Identity):
    For any matrix L satisfying sigma^{1/2} L = r L sigma^{1/2} (r != 0),
    - <O, L_block(gamma, L)(O)>_sigma = gamma * r^-1 * ((1/2)||LO||^2 + (1/2)||O L^T||^2 - <LO, OL>). -/
theorem bohr_single_block_dirichlet_exact {n : Nat} {s : Fin n → F} {gamma r : F} {L : Mat F n}
    (hr : r ≠ 0) (hL : IsBohrLowering s r L) (O : Mat F n) :
    blockDirichlet s gamma L O =
    gamma * r⁻¹ * ((2 : F)⁻¹ * kmsNormSq s (matMul L O) +
      (2 : F)⁻¹ * kmsNormSq s (matMul O (matT L)) - kmsInner s (matMul L O) (matMul O L)) := by
  unfold blockDirichlet lindbladBlock matAntiComm
  rw [kmsInner_scale_right, kmsInner_sub_right, kmsInner_scale_right, kmsInner_add_right]
  rw [kmsInner_jump_bohr hr hL O, kmsInner_left_antidiss_bohr hr hL O,
      kmsInner_right_antidiss_bohr hr hL O]
  grind

/-- Headline Theorem 6 (Exact Degenerate-Eigenspace omega = 0 Dirichlet Identity):
    For ANY symmetric S(0) commuting with sigma^{1/2} (allowing arbitrary energy degeneracies,
    i.e., block-diagonal S(0) without assuming S(0) is diagonal!),
    E_sigma^(0)(O) = (gamma(0) / 2) * ||[S(0), O]||_{2,sigma}^2 for every O in M_n(F). -/
theorem omega0_dirichlet_degenerate_block {n : Nat} {s : Fin n → F} {gamma0 : F} {S0 : Mat F n}
    (h2ne : (2 : F) ≠ 0)
    (hsymm : IsSymmMat S0) (hcomm : CommutesWithDiag s S0) (O : Mat F n) :
    blockDirichlet s gamma0 S0 O = (2 : F)⁻¹ * gamma0 * kmsNormSq s (matComm S0 O) := by
  have h1ne : (1 : F) ≠ 0 := by grind
  have hbohr : IsBohrLowering s 1 S0 := fun i j => by have := hcomm i j; grind
  have hT : matT S0 = S0 := by funext i j; exact hsymm i j
  rw [bohr_single_block_dirichlet_exact h1ne hbohr O, hT]
  unfold matComm
  rw [kmsNormSq_sub]
  grind

/-- Headline Theorem 7 (Exact Pairwise +-omega Weighted-Commutator Dirichlet Identity):
    For any n-dimensional lowering Bohr operator L (sigma^{1/2} L = r L sigma^{1/2}, r != 0)
    and KMS-balanced partner L^T with rate gamma_- = r^-2 * gamma_+,
    E_sigma^{(+-omega)}(O) = (1/2) * gamma_+ * r^-1 * (||[L, O]||^2 + ||[L^T, O]||^2). -/
theorem pairwise_bohr_dirichlet_exact {n : Nat} {s : Fin n → F} {gammaPlus r : F} {L : Mat F n}
    (h2ne : (2 : F) ≠ 0) (hr : r ≠ 0) (hL : IsBohrLowering s r L) (O : Mat F n) :
    pairDirichlet s gammaPlus r L O =
    (2 : F)⁻¹ * (gammaPlus * r⁻¹) *
      (kmsNormSq s (matComm L O) + kmsNormSq s (matComm (matT L) O)) := by
  have hr_inv_ne : r⁻¹ ≠ 0 := by grind
  have hLT : IsBohrLowering s r⁻¹ (matT L) := isBohrLowering_transpose hr hL
  have hTT : matT (matT L) = L := by funext i j; rfl
  unfold pairDirichlet
  rw [bohr_single_block_dirichlet_exact hr hL O,
      bohr_single_block_dirichlet_exact hr_inv_ne hLT O, hTT]
  unfold matComm
  rw [kmsNormSq_sub, kmsNormSq_sub]
  grind

/-- Total secular Davies Dirichlet form with omega = 0 block plus m pairs (+-omega_k). -/
def totalDaviesDirichlet {n m : Nat} (s : Fin n → F) (gamma0 : F) (S0 : Mat F n)
    (gammas rs : Fin m → F) (Ls : Fin m → Mat F n) (O : Mat F n) : F :=
  blockDirichlet s gamma0 S0 O +
  finSum (fun k => pairDirichlet s (gammas k) (rs k) (Ls k) O)

-- ============================================================
-- 2x2 Matrix Constructors & Exact Algebraic Identities
-- ============================================================

def i0 : Fin 2 := ⟨0, by omega⟩
def i1 : Fin 2 := ⟨1, by omega⟩

theorem finSum2 (f : Fin 2 → F) : finSum f = f i0 + f i1 := by
  change (0 + f i0) + f i1 = f i0 + f i1
  grind

def mat2 (a b c d : F) : Mat F 2 := fun i j =>
  if i.val = 0 then (if j.val = 0 then a else b)
  else (if j.val = 0 then c else d)

def sigmaX2 : Mat F 2 := mat2 0 1 1 0
def sigmaZ2 : Mat F 2 := mat2 1 0 0 (-1)
def lowering2 : Mat F 2 := mat2 0 1 0 0
def raising2 : Mat F 2 := mat2 0 0 1 0
def diagPinch2 (A : Mat F 2) : Mat F 2 := mat2 (A i0 i0) 0 0 (A i1 i1)
def hadamardPinch2_entry01 (A : Mat F 2) : F := (2 : F)⁻¹ * (A i0 i1 + A i1 i0)

/-- Headline Theorem 8 (Basis-Dependence of Rank-1 Pinching on Degenerate Eigenspaces):
    For H_S = E * I_2 (2-fold degenerate) and S = sigma_x, computational-basis rank-1 pinching
    has (0,1) entry 0, whereas Hadamard-basis rank-1 pinching has (0,1) entry 1 != 0. -/
theorem rank1_pinching_basis_dependent (h2ne : (2 : F) ≠ 0) :
    diagPinch2 (sigmaX2 : Mat F 2) i0 i1 ≠ hadamardPinch2_entry01 (sigmaX2 : Mat F 2) := by
  unfold diagPinch2 hadamardPinch2_entry01 sigmaX2 mat2 i0 i1
  simp only [↓reduceIte, Nat.one_ne_zero]
  grind

/-- Schrodinger-picture 2-level inverted-KMS generator action on diagonal state diag(d0, d1):
    L_inv uses raising operator |1><0| with rate gamma_+ and lowering |0><1| with rate q*gamma_+
    (matching v1 Sec. 3.1 & App. C.1). -/
def invKmsSchrod00 (gammaPlus q d0 d1 : F) : F := gammaPlus * (q * d1 - d0)
def invKmsSchrod11 (gammaPlus q d0 d1 : F) : F := gammaPlus * (d0 - q * d1)

/-- Headline Theorem 9 (Exact Inverted-Temperature Gibbs Stationarity of L_inv):
    The inverted-temperature Gibbs state sigma_inv = diag(q*p0, p0) (proportional to e^{+beta H_S})
    is the exact stationary state of v1's inverted-KMS generator! -/
theorem inverted_kms_hot_gibbs_stationary (gammaPlus p0 q : F) :
    invKmsSchrod00 gammaPlus q (q * p0) p0 = 0 ∧
    invKmsSchrod11 gammaPlus q (q * p0) p0 = 0 := by
  unfold invKmsSchrod00 invKmsSchrod11
  constructor <;> grind

/-- Inverted-KMS 2-level Dirichlet form on O = diag(a, b) with s = (s0, s1), q = s1^2 / s0^2. -/
def invKmsDirichletDiag (s0 s1 gammaPlus a b : F) : F :=
  blockDirichlet (fun i => if i.val = 0 then s0 else s1) gammaPlus raising2 (mat2 a 0 0 b) +
  blockDirichlet (fun i => if i.val = 0 then s0 else s1)
    (gammaPlus * ((s1 * s1) / (s0 * s0))) lowering2 (mat2 a 0 0 b)

/-- Headline Theorem 10 (Exact Quadratic Form of Inverted-KMS Dirichlet Form):
    E_sigma^{inv}(diag(a, b)) = gamma_+ * s0^2 * (a - b) * (a - q^2 * b), where q = s1^2 / s0^2. -/
theorem inverted_kms_dirichlet_exact_quadratic {s0 s1 gammaPlus a b : F}
    (h2ne : (2 : F) ≠ 0) (hs0 : s0 ≠ 0) :
    invKmsDirichletDiag s0 s1 gammaPlus a b =
    gammaPlus * (s0 * s0) * ((a - b) * (a - ((s1 * s1) / (s0 * s0)) * ((s1 * s1) / (s0 * s0)) * b)) := by
  unfold invKmsDirichletDiag blockDirichlet lindbladBlock kmsInner matAntiComm
    matSub matAdd matScale matMul matT raising2 lowering2 mat2
  simp only [finSum2, i0, i1, ↓reduceIte, Nat.one_ne_zero]
  grind

/-- v1 Lemma 2 unweighted formula on 2-level transition (L = |0><1|, L^T = |1><0|,
    rates gamma_+ and gamma_- = r^-2 * gamma_+):
    E_v1(O) = (1/2) * (gamma_+ * ||[L, O]||^2 + gamma_- * ||[L^T, O]||^2). -/
def v1Lemma2Formula (s0 s1 gammaPlus r : F) (O : Mat F 2) : F :=
  (2 : F)⁻¹ * (gammaPlus * kmsNormSq (fun i => if i.val = 0 then s0 else s1) (matComm lowering2 O) +
    gammaPlus * (r⁻¹ * r⁻¹) * kmsNormSq (fun i => if i.val = 0 then s0 else s1) (matComm raising2 O))

end DegenerateBohrAlg

-- ============================================================
-- Ordered-Field Positivity, Proposition 1, & Counterexample Theorems
-- ============================================================

section DegenerateBohrOrder

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

/-- Headline Theorem 11 (Nonnegativity of Degenerate-Eigenspace omega = 0 Dirichlet Form): -/
theorem omega0_dirichlet_nonneg {n : Nat} {s : Fin n → F} {gamma0 : F} {S0 : Mat F n}
    (hs : ∀ i, (0 : F) ≤ s i) (hg : (0 : F) ≤ gamma0)
    (hsymm : IsSymmMat S0) (hcomm : CommutesWithDiag s S0) (O : Mat F n) :
    (0 : F) ≤ blockDirichlet s gamma0 S0 O := by
  have h2pos : (0 : F) < (2 : F) := by grind
  rw [omega0_dirichlet_degenerate_block (by grind) hsymm hcomm O]
  have hhalf : (0 : F) ≤ (2 : F)⁻¹ := by have := inv_pos_of h2pos; grind
  exact mul_nonneg_of (mul_nonneg_of hhalf hg) (kmsNormSq_nonneg s hs _)

/-- Headline Theorem 12 (Pairwise +-omega Positivity under Consistent Lowering KMS): -/
theorem pairwise_bohr_dirichlet_nonneg {n : Nat} {s : Fin n → F} {gammaPlus r : F} {L : Mat F n}
    (hs : ∀ i, (0 : F) ≤ s i) (hg : (0 : F) ≤ gammaPlus) (hr : (0 : F) < r)
    (hL : IsBohrLowering s r L) (O : Mat F n) :
    (0 : F) ≤ pairDirichlet s gammaPlus r L O := by
  have h2pos : (0 : F) < (2 : F) := by grind
  rw [pairwise_bohr_dirichlet_exact (by grind) (by grind) hL O]
  have hhalf : (0 : F) ≤ (2 : F)⁻¹ := by have := inv_pos_of h2pos; grind
  have hrinv : (0 : F) ≤ r⁻¹ := by have := inv_pos_of hr; grind
  have hsum : (0 : F) ≤ kmsNormSq s (matComm L O) + kmsNormSq s (matComm (matT L) O) := by
    have h1 := kmsNormSq_nonneg s hs (matComm L O)
    have h2 := kmsNormSq_nonneg s hs (matComm (matT L) O)
    grind
  exact mul_nonneg_of (mul_nonneg_of hhalf (mul_nonneg_of hg hrinv)) hsum

/-- Headline Theorem 13 (Repaired Proposition 1 — Exact Witness Lower Bound):
    For any secular Davies generator under consistent KMS detailed balance,
    E_sigma(O) >= E_sigma^(0)(O) = (gamma(0)/2) ||[S(0), O]||_{2,sigma}^2,
    hence E_sigma(O) / ||O||^2 >= (gamma(0)/2) * R(O) whenever ||O||^2 > 0. -/
theorem proposition1_witness_floor {n m : Nat} {s : Fin n → F} {gamma0 : F} {S0 : Mat F n}
    {gammas rs : Fin m → F} {Ls : Fin m → Mat F n}
    (hs : ∀ i, (0 : F) ≤ s i)
    (hsymm : IsSymmMat S0) (hcomm : CommutesWithDiag s S0)
    (hg : ∀ k, (0 : F) ≤ gammas k) (hr : ∀ k, (0 : F) < rs k)
    (hL : ∀ k, IsBohrLowering s (rs k) (Ls k))
    (O : Mat F n) (hO : (0 : F) < kmsNormSq s O) :
    (2 : F)⁻¹ * gamma0 * (kmsNormSq s (matComm S0 O) / kmsNormSq s O) ≤
    totalDaviesDirichlet s gamma0 S0 gammas rs Ls O / kmsNormSq s O := by
  have h2ne : (2 : F) ≠ 0 := by grind
  have hpair_nonneg : (0 : F) ≤ finSum (fun k => pairDirichlet s (gammas k) (rs k) (Ls k) O) :=
    finSum_nonneg (fun k => pairwise_bohr_dirichlet_nonneg hs (hg k) (hr k) (hL k) O)
  have hdir_ge : (2 : F)⁻¹ * gamma0 * kmsNormSq s (matComm S0 O) ≤
      totalDaviesDirichlet s gamma0 S0 gammas rs Ls O := by
    unfold totalDaviesDirichlet
    rw [omega0_dirichlet_degenerate_block h2ne hsymm hcomm O]
    grind
  rw [le_div_iff_of hO]
  have hmul : (2 : F)⁻¹ * gamma0 * (kmsNormSq s (matComm S0 O) / kmsNormSq s O) * kmsNormSq s O =
      (2 : F)⁻¹ * gamma0 * kmsNormSq s (matComm S0 O) := by
    have hne : kmsNormSq s O ≠ 0 := by grind
    grind
  grind

/-- Headline Theorem 14 (Intra-Eigenspace Dephasing on a Completely Degenerate Eigenspace):
    For s = (s0, s0) (E_0 = E_1), S(0) = sigma_x commutes with sigma^{1/2}
    and yields E_sigma^(0)(sigma_z) = 4 * gamma0 * s0^2 > 0. -/
theorem degenerate_intrablock_dephasing_nonzero {s0 gamma0 : F}
    (hs0 : (0 : F) < s0) (hg : (0 : F) < gamma0) :
    blockDirichlet (fun (_ : Fin 2) => s0) gamma0 sigmaX2 sigmaZ2 =
      4 * gamma0 * (s0 * s0) ∧
    (0 : F) < blockDirichlet (fun (_ : Fin 2) => s0) gamma0 sigmaX2 sigmaZ2 := by
  have heq : blockDirichlet (fun (_ : Fin 2) => s0) gamma0 sigmaX2 sigmaZ2 =
      4 * gamma0 * (s0 * s0) := by
    unfold blockDirichlet lindbladBlock kmsInner matAntiComm matSub matAdd matScale matMul matT
      sigmaX2 sigmaZ2 mat2
    simp only [finSum2, i0, i1, ↓reduceIte, Nat.one_ne_zero]
    grind
  refine ⟨heq, ?_⟩
  rw [heq]
  have h4 : (0 : F) < 4 := by grind
  exact mul_pos_of (mul_pos_of h4 hg) (mul_pos_of hs0 hs0)

/-- Headline Theorem 15 (Inverted-KMS Breaks Thermal Stationarity):
    For p0 > 0, 0 < q < 1, L_inv(sigma)_{00} = -gamma_+ * p0 * (1 - q^2) < 0. -/
theorem inverted_kms_stationarity_failure {gammaPlus p0 q : F}
    (hg : (0 : F) < gammaPlus) (hp0 : (0 : F) < p0) (hq0 : (0 : F) < q) (hq1 : q < 1) :
    invKmsSchrod00 gammaPlus q p0 (q * p0) = -(gammaPlus * p0 * (1 - q * q)) ∧
    invKmsSchrod00 gammaPlus q p0 (q * p0) < 0 := by
  have heq : invKmsSchrod00 gammaPlus q p0 (q * p0) = -(gammaPlus * p0 * (1 - q * q)) := by
    unfold invKmsSchrod00; grind
  refine ⟨heq, ?_⟩
  rw [heq]
  have hqsq : q * q < 1 := by
    have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hq1 hq0
    grind
  have hpos := mul_pos_of (mul_pos_of hg hp0) (by grind : (0 : F) < 1 - q * q)
  grind

/-- Headline Theorem 16 (Open Negative-Dirichlet Cone of v1's Inverted-KMS Generator):
    For b > 0 and q^2 * b < a < b (q = s1^2 / s0^2), E_sigma^{inv}(diag(a, b)) < 0 strictly! -/
theorem inverted_kms_negative_dirichlet_cone {s0 s1 gammaPlus a b : F}
    (hs0 : (0 : F) < s0) (hg : (0 : F) < gammaPlus)
    (hlow : ((s1 * s1) / (s0 * s0)) * ((s1 * s1) / (s0 * s0)) * b < a)
    (hhigh : a < b) :
    invKmsDirichletDiag s0 s1 gammaPlus a b < 0 := by
  rw [inverted_kms_dirichlet_exact_quadratic (by grind) (by grind)]
  have hpos1 : (0 : F) < gammaPlus * (s0 * s0) := mul_pos_of hg (mul_pos_of hs0 hs0)
  have hpos2 : (0 : F) < a - ((s1 * s1) / (s0 * s0)) * ((s1 * s1) / (s0 * s0)) * b := by grind
  have hneg : a - b < 0 := by grind
  have hprod : (a - b) * (a - ((s1 * s1) / (s0 * s0)) * ((s1 * s1) / (s0 * s0)) * b) < 0 := by
    have h := mul_neg_of_pos_neg hpos2 hneg
    grind
  exact mul_neg_of_pos_neg hpos1 hprod

/-- Headline Theorem 17 (Exact Minimum & Attainment of Inverted-KMS Dirichlet Form):
    E_sigma^{inv}(diag(a, b)) >= -(1/4) * gamma_+ * s0^2 * b^2 * (1 - q^2)^2 for all a, b,
    attained with exact equality at a_* = (1/2)(1 + q^2) b. -/
theorem inverted_kms_exact_minimum {s0 s1 gammaPlus a b : F}
    (hs0 : (0 : F) < s0) (hg : (0 : F) ≤ gammaPlus) :
    -((4 : F)⁻¹ * gammaPlus * (s0 * s0) * (b * b) *
      ((1 - ((s1 * s1) / (s0 * s0)) * ((s1 * s1) / (s0 * s0))) *
       (1 - ((s1 * s1) / (s0 * s0)) * ((s1 * s1) / (s0 * s0))))) ≤
    invKmsDirichletDiag s0 s1 gammaPlus a b := by
  rw [inverted_kms_dirichlet_exact_quadratic (by grind) (by grind)]
  let q2 : F := ((s1 * s1) / (s0 * s0)) * ((s1 * s1) / (s0 * s0))
  have hsq : (0 : F) ≤ (a - (2 : F)⁻¹ * (1 + q2) * b) * (a - (2 : F)⁻¹ * (1 + q2) * b) := sq_nonneg _
  have hfac : (0 : F) ≤ gammaPlus * (s0 * s0) := mul_nonneg_of hg (sq_nonneg s0)
  have hnonneg := mul_nonneg_of hfac hsq
  have hid : gammaPlus * (s0 * s0) * ((a - b) * (a - q2 * b)) -
      (-(4 : F)⁻¹ * gammaPlus * (s0 * s0) * (b * b) * ((1 - q2) * (1 - q2))) =
      gammaPlus * (s0 * s0) * ((a - (2 : F)⁻¹ * (1 + q2) * b) * (a - (2 : F)⁻¹ * (1 + q2) * b)) := by
    have h4 : (4 : F) ≠ 0 := by grind
    have h2 : (2 : F) ≠ 0 := by grind
    grind
  change -((4 : F)⁻¹ * gammaPlus * (s0 * s0) * (b * b) * ((1 - q2) * (1 - q2))) ≤
    gammaPlus * (s0 * s0) * ((a - b) * (a - q2 * b))
  grind

theorem inverted_kms_minimum_attained {s0 s1 gammaPlus b : F} (hs0 : (0 : F) < s0) :
    invKmsDirichletDiag s0 s1 gammaPlus
      ((2 : F)⁻¹ * (1 + ((s1 * s1) / (s0 * s0)) * ((s1 * s1) / (s0 * s0))) * b) b =
    -((4 : F)⁻¹ * gammaPlus * (s0 * s0) * (b * b) *
      ((1 - ((s1 * s1) / (s0 * s0)) * ((s1 * s1) / (s0 * s0))) *
       (1 - ((s1 * s1) / (s0 * s0)) * ((s1 * s1) / (s0 * s0))))) := by
  rw [inverted_kms_dirichlet_exact_quadratic (by grind) (by grind)]
  have h4 : (4 : F) ≠ 0 := by grind
  have h2 : (2 : F) ≠ 0 := by grind
  grind

/-- Headline Theorem 18 (Exact Discrepancy Formula Refuting v1's Unweighted Lemma 2):
    For 2 levels with s0 = r * s1 (r > 0, r != 1), on O = |0><0| = diag(1, 0),
    E_v1(O) - E_exact(O) = (1/2) * gamma_+ * s1^2 * (r - 1)^2 / r > 0 strictly for ALL r != 1! -/
theorem v1_lemma2_exact_discrepancy {s1 gammaPlus r : F}
    (hs1 : (0 : F) < s1) (hg : (0 : F) < gammaPlus) (hr : (0 : F) < r) (hr1 : r ≠ 1) :
    v1Lemma2Formula (r * s1) s1 gammaPlus r (mat2 1 0 0 0) -
    pairDirichlet (fun i => if i.val = 0 then r * s1 else s1) gammaPlus r lowering2 (mat2 1 0 0 0) =
      (2 : F)⁻¹ * gammaPlus * (s1 * s1) * ((r - 1) * (r - 1)) * r⁻¹ ∧
    pairDirichlet (fun i => if i.val = 0 then r * s1 else s1) gammaPlus r lowering2 (mat2 1 0 0 0) <
      v1Lemma2Formula (r * s1) s1 gammaPlus r (mat2 1 0 0 0) := by
  have heq : v1Lemma2Formula (r * s1) s1 gammaPlus r (mat2 1 0 0 0) -
      pairDirichlet (fun i => if i.val = 0 then r * s1 else s1) gammaPlus r lowering2 (mat2 1 0 0 0) =
      (2 : F)⁻¹ * gammaPlus * (s1 * s1) * ((r - 1) * (r - 1)) * r⁻¹ := by
    unfold v1Lemma2Formula pairDirichlet blockDirichlet lindbladBlock kmsNormSq kmsInner
      matComm matAntiComm matSub matAdd matScale matMul matT lowering2 raising2 mat2
    simp only [finSum2, i0, i1, ↓reduceIte, Nat.one_ne_zero]
    have h2 : (2 : F) ≠ 0 := by grind
    have hrne : r ≠ 0 := by grind
    grind
  refine ⟨heq, ?_⟩
  have hpos := mul_pos_of (mul_pos_of (mul_pos_of (mul_pos_of (inv_pos_of (by grind : (0 : F) < 2)) hg)
    (mul_pos_of hs1 hs1)) (sq_pos_of_ne (by grind : r - 1 ≠ 0))) (inv_pos_of hr)
  grind

/-- Headline Theorem 19 (Single-Block Indefiniteness Under Correct KMS):
    Even under the corrected KMS convention, a SINGLE nonzero Bohr block L = |0><1|
    is NOT positive semidefinite: on O = diag(2, 1), blockDirichlet(gamma_+, L, O) = -gamma_+*s1^2 < 0! -/
theorem v1_lemma2_single_block_indefinite {s0 s1 gammaPlus : F}
    (hs1 : (0 : F) < s1) (hg : (0 : F) < gammaPlus) :
    blockDirichlet (fun i => if i.val = 0 then s0 else s1) gammaPlus lowering2 (mat2 2 0 0 1) =
      -(gammaPlus * (s1 * s1)) ∧
    blockDirichlet (fun i => if i.val = 0 then s0 else s1) gammaPlus lowering2 (mat2 2 0 0 1) < 0 := by
  have heq : blockDirichlet (fun i => if i.val = 0 then s0 else s1) gammaPlus lowering2 (mat2 2 0 0 1) =
      -(gammaPlus * (s1 * s1)) := by
    unfold blockDirichlet lindbladBlock kmsInner matAntiComm matSub matAdd matScale matMul matT
      lowering2 mat2
    simp only [finSum2, i0, i1, ↓reduceIte, Nat.one_ne_zero]
    have h2 : (2 : F) ≠ 0 := by grind
    grind
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos := mul_pos_of hg (mul_pos_of hs1 hs1)
  grind

end DegenerateBohrOrder
end DaviesHeisenberg
