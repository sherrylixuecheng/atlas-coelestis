import Mathlib

/-!
# RS-08 · Coupled-perturbed Hartree–Fock equations (proof)

Proofs of the statements in `CoelestisStatements/Response/CoupledPerturbedHF.lean`, under the same
names; definitions, setting, hypotheses and what is not covered are documented there. Only Mathlib
is used (matrices, `Matrix.fromBlocks`, nonsingular inverses, one-variable derivatives); the
real-orbital closed-shell setting does not fit lean_dft's complex `fockMat` (whose transposed
density convention and complex amplitudes give the `(A, B)` rather than the `A + B` system), and
RS-04 concerns an exact eigenvalue rather than a Hartree–Fock energy.

Proof sketch.
1. In the MO basis, `X = X D₀ + D₀ X` for symmetric `X` says that the `oo` and `vv` blocks vanish,
   i.e. `X = ovDensity (voBlock X)`. The `ai` entry of `[V + G(X), D₀] + [diag ε, X]` is
   `V_ai + G(X)_ai + (ε_a − ε_i) X_ai`, and for a pure rotation
   `G(X)_ai = Σ_bj [4 (ai|bj) − (ab|ij) − (aj|ib)] U_bj` (real-orbital ERI symmetries), which is
   the `ai` row of `(A + B) U + V_vo`. The `ia` entry is minus the same quantity, because `V` and
   `G(X)` are symmetric; the `oo` and `vv` entries vanish (RS-08.1).
2. Differentiating `D² = D`, `Dᵀ = D` and `F D − D F = 0` entrywise (they hold near `0`, so the
   derivatives of both sides agree) gives `D' = D' D₀ + D₀ D'`, `D'ᵀ = D'` and
   `[V + G(D'), D₀] + [F₀, D'] = 0`; with the canonical reference this is the hypothesis of
   RS-08.1 (RS-08.2).
3. Nonsingular `A + B`: multiply by the inverse (RS-08.3, RS-08.4).
4. `dE/dλ = 2 Σ D V + 2 Σ D' F + (Σ D G(D') − Σ D' G(D))`. The bracket vanishes by the pair
   symmetry of the ERIs, and `Σ D' F = tr(F D') = 0` because `D D' D = 0` and `F D = D F`
   (RS-08.5).

Catalogue id RS-08 (propositions RS-08.1–RS-08.5).
-/

namespace Coelestis.Response

open Matrix Filter
open scoped Topology

section General

variable {n : Type*} [Fintype n]

/-- Real two-electron integrals `eri p q r s = (pq|rs)` with the permutational symmetries of real
orbitals, `(pq|rs) = (qp|rs)` and `(pq|rs) = (rs|pq)`. -/
def IsRealERI (eri : n → n → n → n → ℝ) : Prop :=
  ∀ p q r s, eri p q r s = eri q p r s ∧ eri p q r s = eri r s p q

/-- The closed-shell two-electron Fock matrix `G(D)_pq = Σ_rs D_rs (2 (pq|rs) − (pr|qs))`. -/
def rhfTwoElectron (eri : n → n → n → n → ℝ) (D : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun p q => ∑ r, ∑ s, D r s * (2 * eri p q r s - eri p r q s)

/-- The Fock matrix of the perturbed problem, `F(λ, D) = h + λ V + G(D)`. -/
def rhfFock (h V : Matrix n n ℝ) (eri : n → n → n → n → ℝ) (t : ℝ) (D : Matrix n n ℝ) :
    Matrix n n ℝ :=
  h + t • V + rhfTwoElectron eri D

/-- The closed-shell HF energy `E(λ, D) = Σ_pq D_pq (2 (h + λ V)_pq + G(D)_pq)`. -/
def rhfEnergy (h V : Matrix n n ℝ) (eri : n → n → n → n → ℝ) (t : ℝ) (D : Matrix n n ℝ) : ℝ :=
  ∑ p, ∑ q, D p q * (2 * (h + t • V) p q + rhfTwoElectron eri D p q)

/-- `D` solves the closed-shell HF equations for the Fock matrix `F` with `N` doubly occupied
orbitals: `D` is symmetric, `D² = D`, `tr D = N` and `F D = D F`. -/
structure IsRHFSolution (F D : Matrix n n ℝ) (N : ℕ) : Prop where
  symm : D.IsSymm
  idem : D * D = D
  trace_eq : D.trace = N
  comm : F * D = D * F

/-! ### Algebraic lemmas -/

omit [Fintype n] in
lemma IsRealERI.swap34 {eri : n → n → n → n → ℝ} (hERI : IsRealERI eri) (p q r s : n) :
    eri p q r s = eri p q s r := by
  rw [(hERI p q r s).2, (hERI r s p q).1, ← (hERI p q s r).2]

lemma rhfTwoElectron_symm_apply {eri : n → n → n → n → ℝ} (hERI : IsRealERI eri)
    {X : Matrix n n ℝ} (hX : X.IsSymm) (p q : n) :
    rhfTwoElectron eri X q p = rhfTwoElectron eri X p q := by
  simp only [rhfTwoElectron, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hX.apply s r, (hERI q p s r).1, hERI.swap34 p q s r, (hERI q s p r).2]

private lemma sum_swap_pairs (f : n → n → n → n → ℝ) :
    ∑ p, ∑ q, ∑ r, ∑ s, f p q r s = ∑ r, ∑ s, ∑ p, ∑ q, f p q r s := by
  calc _ = ∑ p, ∑ r, ∑ q, ∑ s, f p q r s := Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ r, ∑ p, ∑ q, ∑ s, f p q r s := Finset.sum_comm
    _ = ∑ r, ∑ p, ∑ s, ∑ q, f p q r s :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun r _ => Finset.sum_comm

/-- The two-electron energy is a symmetric bilinear form: `Σ X G(Y) = Σ Y G(X)`. -/
lemma sum_mul_rhfTwoElectron_comm {eri : n → n → n → n → ℝ} (hERI : IsRealERI eri)
    (X Y : Matrix n n ℝ) :
    ∑ p, ∑ q, X p q * rhfTwoElectron eri Y p q = ∑ p, ∑ q, Y p q * rhfTwoElectron eri X p q := by
  simp only [rhfTwoElectron, of_apply, Finset.mul_sum]
  rw [sum_swap_pairs]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [(hERI r s p q).2, ← (hERI p r s q).1, hERI.swap34 p r s q]
  ring

/-- `tr(F D') = 0` when `F D = D F`, `D² = D` and `D' = D' D + D D'`. -/
lemma trace_mul_eq_zero_of_comm [DecidableEq n] {F D D' : Matrix n n ℝ} (hFD : F * D = D * F)
    (hDD : D * D = D) (hD' : D' = D' * D + D * D') : trace (F * D') = 0 := by
  have h1 : D * D' * D = 0 := by
    have e : D * D' = D * D' * D + D * D' := by
      conv_lhs => rw [hD']
      rw [mul_add, ← mul_assoc, ← mul_assoc, hDD]
    have := congrArg (· - D * D') e
    simpa using this.symm
  have h2 : trace (F * D * D') = 0 := by
    calc trace (F * D * D') = trace (F * D * (D * D')) := by
          rw [← mul_assoc (F * D), mul_assoc F D D, hDD]
      _ = trace (D * D' * (F * D)) := trace_mul_comm _ _
      _ = trace (D * D' * D * F) := by rw [hFD, ← mul_assoc]
      _ = 0 := by rw [h1, zero_mul, trace_zero]
  have h3 : trace (F * (D' * D)) = trace (F * D * D') := by
    rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← hFD]
  rw [hD', mul_add, trace_add, h3, ← mul_assoc, h2, add_zero]

/-! ### Entrywise derivatives -/

variable {m : Type*} [Fintype m]

private lemma hasDerivAt_mul_apply {A B : ℝ → Matrix m m ℝ} {A' B' : Matrix m m ℝ} {t₀ : ℝ}
    (hA : ∀ p q, HasDerivAt (fun t => A t p q) (A' p q) t₀)
    (hB : ∀ p q, HasDerivAt (fun t => B t p q) (B' p q) t₀) (p q : m) :
    HasDerivAt (fun t => (A t * B t : Matrix m m ℝ) p q) ((A' * B t₀ + A t₀ * B') p q) t₀ := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun r _ => (hA p r).mul (hB r q)

lemma hasDerivAt_rhfTwoElectron_apply (eri : m → m → m → m → ℝ) {D : ℝ → Matrix m m ℝ}
    {D' : Matrix m m ℝ} {t₀ : ℝ} (hD : ∀ p q, HasDerivAt (fun t => D t p q) (D' p q) t₀)
    (p q : m) :
    HasDerivAt (fun t => rhfTwoElectron eri (D t) p q) (rhfTwoElectron eri D' p q) t₀ := by
  simp only [rhfTwoElectron, of_apply]
  exact HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun s _ => (hD r s).mul_const _

lemma hasDerivAt_rhfFock_apply (h V : Matrix m m ℝ) (eri : m → m → m → m → ℝ)
    {D : ℝ → Matrix m m ℝ} {D' : Matrix m m ℝ} {t₀ : ℝ}
    (hD : ∀ p q, HasDerivAt (fun t => D t p q) (D' p q) t₀) (p q : m) :
    HasDerivAt (fun t => rhfFock h V eri t (D t) p q)
      ((V + rhfTwoElectron eri D') p q) t₀ := by
  simp only [rhfFock, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hlin : HasDerivAt (fun t : ℝ => t * V p q) (V p q) t₀ := by
    simpa using (hasDerivAt_id t₀).mul_const (V p q)
  exact (hlin.const_add (h p q)).add (hasDerivAt_rhfTwoElectron_apply eri hD p q)

private lemma deriv_eq_of_eventuallyEq {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (hfg : f =ᶠ[𝓝 x] g) : f' = g' :=
  (hf.congr_of_eventuallyEq hfg.symm).unique hg

omit [Fintype m] in
lemma deriv_isSymm {D : ℝ → Matrix m m ℝ} {D' : Matrix m m ℝ} {t₀ : ℝ}
    (hD : ∀ p q, HasDerivAt (fun t => D t p q) (D' p q) t₀)
    (hSymm : ∀ᶠ t in 𝓝 t₀, (D t).IsSymm) : D'.IsSymm := by
  ext p q
  refine deriv_eq_of_eventuallyEq (hD q p) (hD p q) ?_
  filter_upwards [hSymm] with t ht using ht.apply p q

lemma deriv_idem [DecidableEq m] {D : ℝ → Matrix m m ℝ} {D' : Matrix m m ℝ} {t₀ : ℝ}
    (hD : ∀ p q, HasDerivAt (fun t => D t p q) (D' p q) t₀)
    (hIdem : ∀ᶠ t in 𝓝 t₀, D t * D t = D t) : D' = D' * D t₀ + D t₀ * D' := by
  ext p q
  refine (deriv_eq_of_eventuallyEq (hasDerivAt_mul_apply hD hD p q) (hD p q) ?_).symm
  filter_upwards [hIdem] with t ht using by rw [ht]

end General

section Blocks

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- The unperturbed density in its canonical MO basis, `diag(1_o, 0_v)`. -/
def occProj : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  Matrix.fromBlocks 1 0 0 0

/-- The virtual–occupied block `X_ai` of a matrix in the MO basis. -/
def voBlock (X : Matrix (o ⊕ v) (o ⊕ v) ℝ) : v × o → ℝ :=
  fun ai => X (Sum.inr ai.1) (Sum.inl ai.2)

/-- The symmetric density response of the occupied–virtual rotation `U`: `vo` block `U_ai`,
`ov` block its transpose, zero `oo` and `vv` blocks. -/
def ovDensity (U : v × o → ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  Matrix.fromBlocks 0 (Matrix.of fun i a => U (a, i)) (Matrix.of fun a i => U (a, i)) 0

/-- The real (singlet) orbital Hessian of closed-shell HF,
`(A + B)_{ai,bj} = δ_ab δ_ij (ε_a − ε_i) + 4 (ai|bj) − (ab|ij) − (aj|ib)`. -/
def cphfMatrix (ε : o ⊕ v → ℝ) (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) :
    Matrix (v × o) (v × o) ℝ :=
  Matrix.diagonal (fun ai => ε (Sum.inr ai.1) - ε (Sum.inl ai.2)) +
    Matrix.of fun ai bj =>
      4 * eri (Sum.inr ai.1) (Sum.inl ai.2) (Sum.inr bj.1) (Sum.inl bj.2) -
        eri (Sum.inr ai.1) (Sum.inr bj.1) (Sum.inl ai.2) (Sum.inl bj.2) -
        eri (Sum.inr ai.1) (Sum.inl bj.2) (Sum.inl ai.2) (Sum.inr bj.1)

/-! ### Block lemmas -/

omit [DecidableEq v] in
@[simp] lemma mul_occProj_inl (X : Matrix (o ⊕ v) (o ⊕ v) ℝ) (p : o ⊕ v) (j : o) :
    (X * (occProj : Matrix (o ⊕ v) (o ⊕ v) ℝ)) p (Sum.inl j) = X p (Sum.inl j) := by
  simp [occProj, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

omit [DecidableEq v] in
@[simp] lemma mul_occProj_inr (X : Matrix (o ⊕ v) (o ⊕ v) ℝ) (p : o ⊕ v) (b : v) :
    (X * (occProj : Matrix (o ⊕ v) (o ⊕ v) ℝ)) p (Sum.inr b) = 0 := by
  simp [occProj, Matrix.mul_apply, Fintype.sum_sum_type]

omit [DecidableEq v] in
@[simp] lemma occProj_mul_inl (X : Matrix (o ⊕ v) (o ⊕ v) ℝ) (i : o) (q : o ⊕ v) :
    ((occProj : Matrix (o ⊕ v) (o ⊕ v) ℝ) * X) (Sum.inl i) q = X (Sum.inl i) q := by
  simp [occProj, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

omit [DecidableEq v] in
@[simp] lemma occProj_mul_inr (X : Matrix (o ⊕ v) (o ⊕ v) ℝ) (a : v) (q : o ⊕ v) :
    ((occProj : Matrix (o ⊕ v) (o ⊕ v) ℝ) * X) (Sum.inr a) q = 0 := by
  simp [occProj, Matrix.mul_apply, Fintype.sum_sum_type]

omit [DecidableEq v] in
lemma isOV_iff {X : Matrix (o ⊕ v) (o ⊕ v) ℝ} (hX : X.IsSymm) :
    X = X * occProj + occProj * X ↔ X = ovDensity (voBlock X) := by
  constructor
  · intro hEq
    ext p q
    have e := congrFun (congrFun hEq p) q
    rcases p with i | a <;> rcases q with j | b
    · simp only [Matrix.add_apply, mul_occProj_inl, occProj_mul_inl] at e
      simp [ovDensity]; linarith
    · simp [ovDensity, voBlock, hX.apply (Sum.inl i) (Sum.inr b)]
    · simp [ovDensity, voBlock]
    · simp only [Matrix.add_apply, mul_occProj_inr, occProj_mul_inr, add_zero] at e
      simpa [ovDensity] using e
  · intro hEq
    rw [hEq]
    generalize voBlock X = U
    ext p q
    rcases p with i | a <;> rcases q with j | b <;> simp [ovDensity]

omit [DecidableEq o] [DecidableEq v] in
lemma rhfTwoElectron_ovDensity_vo {eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ}
    (hERI : IsRealERI eri) (U : v × o → ℝ) (a : v) (i : o) :
    rhfTwoElectron eri (ovDensity U) (Sum.inr a) (Sum.inl i) =
      ∑ bj : v × o, (4 * eri (Sum.inr a) (Sum.inl i) (Sum.inr bj.1) (Sum.inl bj.2) -
        eri (Sum.inr a) (Sum.inr bj.1) (Sum.inl i) (Sum.inl bj.2) -
        eri (Sum.inr a) (Sum.inl bj.2) (Sum.inl i) (Sum.inr bj.1)) * U bj := by
  simp only [rhfTwoElectron, of_apply, Fintype.sum_sum_type, ovDensity, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, Fintype.sum_prod_type]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hERI.swap34 (Sum.inr a) (Sum.inl i) (Sum.inl j) (Sum.inr b)]
  ring

lemma cphfMatrix_mulVec_apply {eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ}
    (hERI : IsRealERI eri) (ε : o ⊕ v → ℝ) (U : v × o → ℝ) (a : v) (i : o) :
    (cphfMatrix ε eri *ᵥ U) (a, i) =
      (ε (Sum.inr a) - ε (Sum.inl i)) * U (a, i) +
        rhfTwoElectron eri (ovDensity U) (Sum.inr a) (Sum.inl i) := by
  rw [cphfMatrix, add_mulVec, Pi.add_apply, mulVec_diagonal, rhfTwoElectron_ovDensity_vo hERI]
  rfl

/-- **RS-08.1 · CPHF equations are the linearized HF equations.** -/
theorem linearizedRHF_iff_cphf (ε : o ⊕ v → ℝ) (V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (hERI : IsRealERI eri) (hV : V.IsSymm)
    (X : Matrix (o ⊕ v) (o ⊕ v) ℝ) (hX : X.IsSymm) :
    (X = X * occProj + occProj * X ∧
        (V + rhfTwoElectron eri X) * occProj - occProj * (V + rhfTwoElectron eri X) +
          (diagonal ε * X - X * diagonal ε) = 0) ↔
      (X = ovDensity (voBlock X) ∧ cphfMatrix ε eri *ᵥ voBlock X = -voBlock V) := by
  rw [isOV_iff hX]
  set Y := V + rhfTwoElectron eri X with hY
  have hYsymm : ∀ p q, Y q p = Y p q := fun p q => by
    simp only [hY, Matrix.add_apply, hV.apply p q, rhfTwoElectron_symm_apply hERI hX p q]
  refine and_congr_right fun hOV => ?_
  -- the `ai` row of the CPHF system
  have hrow : ∀ a i, (cphfMatrix ε eri *ᵥ voBlock X) (a, i) + voBlock V (a, i) =
      Y (Sum.inr a) (Sum.inl i) + (ε (Sum.inr a) - ε (Sum.inl i)) * X (Sum.inr a) (Sum.inl i) := by
    intro a i
    rw [cphfMatrix_mulVec_apply hERI, ← hOV]
    simp only [hY, voBlock, Matrix.add_apply]
    ring
  constructor
  · intro hE
    funext ⟨a, i⟩
    have e := congrFun (congrFun hE (Sum.inr a)) (Sum.inl i)
    simp only [Matrix.add_apply, Matrix.sub_apply, mul_occProj_inl, occProj_mul_inr, diagonal_mul,
      mul_diagonal, Matrix.zero_apply, sub_zero] at e
    have := hrow a i
    simp only [Pi.neg_apply]
    linarith
  · intro hC
    have hrow' : ∀ a i, Y (Sum.inr a) (Sum.inl i) +
        (ε (Sum.inr a) - ε (Sum.inl i)) * X (Sum.inr a) (Sum.inl i) = 0 := by
      intro a i
      rw [← hrow, hC]
      simp
    have hoo : ∀ i j, X (Sum.inl i) (Sum.inl j) = 0 := fun i j => by
      rw [hOV]; simp [ovDensity]
    have hvv : ∀ a b, X (Sum.inr a) (Sum.inr b) = 0 := fun a b => by
      rw [hOV]; simp [ovDensity]
    ext p q
    rcases p with i | a <;> rcases q with j | b <;>
      simp only [Matrix.add_apply, Matrix.sub_apply, mul_occProj_inl, mul_occProj_inr, occProj_mul_inl,
        occProj_mul_inr, diagonal_mul, mul_diagonal, Matrix.zero_apply]
    · rw [hoo]; ring
    · have := hrow' b i
      rw [hYsymm, hX.apply]
      linarith
    · have := hrow' a j
      linarith
    · rw [hvv]; ring

/-- **RS-08.2 · Differentiating the HF equations gives the CPHF equations.** -/
theorem rhf_density_derivative_cphf (h V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ) (N : ℕ)
    (D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℝ) (D' : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (hERI : IsRealERI eri) (hV : V.IsSymm)
    (hDiff : ∀ p q, HasDerivAt (fun t => D t p q) (D' p q) 0)
    (hHF : ∀ᶠ t in 𝓝 0, IsRHFSolution (rhfFock h V eri t (D t)) (D t) N)
    (hRef : D 0 = occProj) (hCanon : rhfFock h V eri 0 occProj = diagonal ε) :
    D' = ovDensity (voBlock D') ∧ cphfMatrix ε eri *ᵥ voBlock D' = -voBlock V := by
  have hSymm : D'.IsSymm := deriv_isSymm hDiff (hHF.mono fun t ht => ht.symm)
  have hIdem : D' = D' * occProj + occProj * D' := by
    simpa [hRef] using deriv_idem hDiff (hHF.mono fun t ht => ht.idem)
  have hF := hasDerivAt_rhfFock_apply h V eri hDiff
  have hComm : (V + rhfTwoElectron eri D') * occProj - occProj * (V + rhfTwoElectron eri D') +
      (diagonal ε * D' - D' * diagonal ε) = 0 := by
    ext p q
    have e := deriv_eq_of_eventuallyEq
      ((hasDerivAt_mul_apply hF hDiff p q).sub (hasDerivAt_mul_apply hDiff hF p q))
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)) (by
        filter_upwards [hHF] with t ht
        simp only [Pi.sub_apply, ht.comm, sub_self])
    simp only [hRef, hCanon, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at e ⊢
    linarith
  exact (linearizedRHF_iff_cphf ε V eri hERI hV D' hSymm).mp ⟨hIdem, hComm⟩

/-- **RS-08.3 · Unique solution of the CPHF system.** -/
theorem cphf_solution_unique (ε : o ⊕ v → ℝ) (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (hDet : (cphfMatrix ε eri).det ≠ 0) (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (U : v × o → ℝ) :
    cphfMatrix ε eri *ᵥ U = -voBlock V ↔ U = -((cphfMatrix ε eri)⁻¹ *ᵥ voBlock V) := by
  have hU : IsUnit (cphfMatrix ε eri).det := isUnit_iff_ne_zero.mpr hDet
  constructor
  · intro hC
    calc U = (cphfMatrix ε eri)⁻¹ *ᵥ (cphfMatrix ε eri *ᵥ U) := by
          rw [mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]
      _ = _ := by rw [hC, mulVec_neg]
  · intro hC
    rw [hC, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]

/-- **RS-08.4 · The first-order density response is determined by the reference.** -/
theorem rhf_density_derivative_eq (h V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ) (N : ℕ)
    (D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℝ) (D' : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (hERI : IsRealERI eri) (hV : V.IsSymm)
    (hDiff : ∀ p q, HasDerivAt (fun t => D t p q) (D' p q) 0)
    (hHF : ∀ᶠ t in 𝓝 0, IsRHFSolution (rhfFock h V eri t (D t)) (D t) N)
    (hRef : D 0 = occProj) (hCanon : rhfFock h V eri 0 occProj = diagonal ε)
    (hDet : (cphfMatrix ε eri).det ≠ 0) :
    D' = ovDensity (-((cphfMatrix ε eri)⁻¹ *ᵥ voBlock V)) := by
  obtain ⟨hOV, hC⟩ :=
    rhf_density_derivative_cphf h V eri ε N D D' hERI hV hDiff hHF hRef hCanon
  rw [← (cphf_solution_unique ε eri hDet V _).mp hC]
  exact hOV

end Blocks

/-- **RS-08.5 · First energy derivative without orbital response (Hellmann–Feynman).** -/
theorem hasDerivAt_rhfEnergy {n : Type*} [Fintype n] (h V : Matrix n n ℝ)
    (eri : n → n → n → n → ℝ) (hERI : IsRealERI eri)
    (D : ℝ → Matrix n n ℝ) (D' : Matrix n n ℝ) (t₀ : ℝ)
    (hDiff : ∀ p q, HasDerivAt (fun t => D t p q) (D' p q) t₀)
    (hProj : ∀ᶠ t in 𝓝 t₀, (D t).IsSymm ∧ D t * D t = D t)
    (hComm : rhfFock h V eri t₀ (D t₀) * D t₀ = D t₀ * rhfFock h V eri t₀ (D t₀)) :
    HasDerivAt (fun t => rhfEnergy h V eri t (D t)) (2 * ∑ p, ∑ q, D t₀ p q * V p q) t₀ := by
  classical
  set F := rhfFock h V eri t₀ (D t₀) with hFdef
  set D₀ := D t₀
  have hSymm : D'.IsSymm := deriv_isSymm hDiff (hProj.mono fun t ht => ht.1)
  have hD' : D' = D' * D₀ + D₀ * D' := deriv_idem hDiff (hProj.mono fun t ht => ht.2)
  have hDD : D₀ * D₀ = D₀ := hProj.self_of_nhds.2
  have htr : ∑ p, ∑ q, D' p q * F p q = 0 := by
    rw [← trace_mul_eq_zero_of_comm hComm hDD hD']
    simp only [trace, diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hSymm.apply p q, mul_comm]
  have hbil := sum_mul_rhfTwoElectron_comm hERI D₀ D'
  -- the derivative of the energy along the family
  have hE : HasDerivAt (fun t => rhfEnergy h V eri t (D t))
      (∑ p, ∑ q, (D' p q * (2 * (h + t₀ • V) p q + rhfTwoElectron eri D₀ p q) +
        D₀ p q * (2 * V p q + rhfTwoElectron eri D' p q))) t₀ := by
    unfold rhfEnergy
    refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => (hDiff p q).mul ?_
    have hlin : HasDerivAt (fun t : ℝ => 2 * (h + t • V) p q) (2 * V p q) t₀ := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simpa using (((hasDerivAt_id t₀).mul_const (V p q)).const_add (h p q)).const_mul 2
    exact hlin.add (hasDerivAt_rhfTwoElectron_apply eri hDiff p q)
  refine hE.congr_deriv ?_
  have hFapp : ∀ p q, F p q = (h + t₀ • V) p q + rhfTwoElectron eri D₀ p q := fun p q => by
    simp [hFdef, rhfFock, Matrix.add_apply]
  calc _ = ∑ p, ∑ q, (2 * (D' p q * F p q) + 2 * (D₀ p q * V p q) +
        (D₀ p q * rhfTwoElectron eri D' p q - D' p q * rhfTwoElectron eri D₀ p q)) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [hFapp]; ring
    _ = 2 * ∑ p, ∑ q, D' p q * F p q + 2 * ∑ p, ∑ q, D₀ p q * V p q +
        (∑ p, ∑ q, D₀ p q * rhfTwoElectron eri D' p q -
          ∑ p, ∑ q, D' p q * rhfTwoElectron eri D₀ p q) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by rw [htr, hbil]; ring

end Coelestis.Response
