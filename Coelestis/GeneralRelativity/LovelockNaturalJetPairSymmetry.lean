import Coelestis.GeneralRelativity.LovelockPolynomialJetDivergence

/-!
# GR-15 · Pair symmetries of the derivative coefficients of a natural divergence-free tensor

**Theory.** Navarro–Navarro, *Lovelock's theorem revisited* (arXiv:1005.2386),
reduce Lovelock's theorem to the algebra of the derivative coefficients
`T^{ij a₁b₁c₁d₁ … a_mb_mc_md_m} = ∂^m A^{ij}/∂g_{a₁b₁,c₁d₁} ⋯ ∂g_{a_mb_m,c_md_m}` of
a natural divergence-free tensor at a normal jet: these lie in `Div^m` (their
Definition 1.10, eq. (5)), and `Div^m` is the space of arrays with the pair
symmetries of their Lemma 2.1. Earlier modules derived the pair-permutation and
cyclic symmetries, and from them the dimension cutoff, from four array-level
inputs (`hSwap`, `hBlock`, `hNormal`, `hDiv` in `LovelockDivergencePairSymmetry`;
round 1 took `hSwap`, `hPerm`, `hCycle` in `LovelockPairCyclicVanishing`), and
`LovelockPolynomialJetDivergence` derived eq. (4) for the first derivative of an
actual jet-dependent tensor. This module connects the two: it reads the
derivatives of an actual tensor `A_ij` on the jet space `LovelockJet ι` as pair
arrays and discharges every array-level input from properties of `A`.

**Setting.** `A i j : LovelockJet ι → ℝ` is a tensor component depending on the
value, first and second derivatives of the metric. The normal jets are
`lovelockPolyJet q 0 0 = (δ, 0, ½(q + qᵀ))`. The `m`-th derivative pair array
`lovelockJetDerivPair A m J x` is the `m`-th Fréchet derivative of
`A (x 0).1 (x 0).2` at `J` in the directions `lovelockJetSymBasis a b c d`
(the second-derivative unit array symmetrised in `ab` and in `cd`) read off the
blocks of `x`; for `m = 1`, `lovelockJetPair DA x` is the same array built from a
given derivative `DA`.

**Hypotheses on `A` (all explicit).**
* `hSym`: `A i j = A j i` (symmetric tensor).
* `hDiv`: `A` is divergence-free along every cubic metric through the normal
  jet (as in `LovelockPolynomialJetDivergence`; the reduction of the covariant
  divergence to this coordinate divergence where `∂g = 0` is documented there,
  not formalized).
* `hNat`: invariance under coordinate changes `x = y + ⅙ c(y, y, y)` with `c`
  symmetric in its last three indices. At a jet `(δ, 0, Q)` such a change fixes
  the value and the first derivatives of the metric, has Jacobian `1` at the
  origin, and changes the second derivatives by
  `lovelockCoordChangeJet c = c_{abef} + c_{baef}`; a natural tensor is therefore
  unchanged. This jet computation is the standard one and is stated here, not
  formalized. It replaces N–N's restriction to normal coordinates, in which the
  derivatives are taken along the space `N` of normal tensors.
* Regularity: Fréchet differentiability at the jet (first derivative), smoothness
  (`ContDiff ℝ ∞`, eq. (5) and the normal identity for every `m`), analyticity
  (`ContDiff ℝ ω`, used only for the symmetry of the iterated derivative under
  interchanging two derivative variables, which Mathlib provides for analytic
  maps).

**Results.**
* First derivative (`m = 1`, three pairs): `lovelockJetPair_div` (round 3's
  eq. (4) as round-1/round-2 `hCycle` = `hDiv` at positions `0`, `2`),
  `lovelockJetPair_normal` (`hNormal` from `hNat`), `lovelockJetPair_perm`
  (round-1 `hPerm`), `lovelockJetPair_dimension_cutoff` (round-1 cutoff with
  `hSwap`, `hPerm`, `hCycle` all derived: in at most two coordinates the first
  derivative coefficients vanish).
* Every order: `lovelockJetDerivPair_div` (N–N eq. (5): the cyclic sum over
  `j c d` across the free pair and the `cd` pair of the last derivative variable
  vanishes), `lovelockJetDerivPair_normal` (the normal-tensor identity in the
  last derivative variable), and `lovelockJetDerivPair_dimension_cutoff` (round-2
  cutoff with `hSwap`, `hBlock`, `hNormal`, `hDiv` all derived: in `n`
  coordinates the `(m+1)`-th derivative coefficients vanish when
  `n < 2(m+1)+1`).

**Not covered.** The two documented jet computations above (covariant =
coordinate divergence at `∂g = 0`; the jet of a cubic coordinate change), the
invariant theory of N–N Lemma 2.2, the reconstruction of `A` from its
derivatives on normal jets, the Hessian representation `hCoordinates` of
GR-54.1, and the symmetry of iterated derivatives of merely smooth maps.
Catalogue: GR-15.
-/

set_option autoImplicit false

open scoped ContDiff

namespace Coelestis.GeneralRelativity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unit second-derivative jet `g_{ab,cd} ↦ 1`, symmetrised in `ab` and in `cd`. -/
noncomputable def lovelockJetSymBasis (a b c d : ι) : LovelockJet ι :=
  (0, 0, fun a' b' c' d' => 1 / 4 *
    (((if a' = a then 1 else 0) * (if b' = b then 1 else 0) +
        (if a' = b then 1 else 0) * (if b' = a then 1 else 0)) *
      ((if c' = c then 1 else 0) * (if d' = d then 1 else 0) +
        (if c' = d then 1 else 0) * (if d' = c then 1 else 0))))

/-- Change of the second derivatives `g_{ab,ef}` at a jet `(δ, 0, Q)` under the
coordinate change `x = y + ⅙ c(y, y, y)`: `c_{abef} + c_{baef}`. -/
noncomputable def lovelockCoordChangeJet (c : ι → ι → ι → ι → ℝ) : LovelockJet ι :=
  (0, 0, fun a b e f => c a b e f + c b a e f)

/-- The first-derivative pair array `T(ij|ab|cd) = K^{ij}_{ab,cd}` of a family of
linear forms (the symmetrised coefficients of `L i j` at `g_{ab,cd}`). -/
noncomputable def lovelockJetPair (L : ι → ι → LovelockJet ι →L[ℝ] ℝ)
    (x : Fin (1 * 2 + 1) → ι × ι) : ℝ :=
  lovelockJetSymCoeff (L (x 0).1 (x 0).2) (x 1).1 (x 1).2 (x 2).1 (x 2).2

/-- The derivative directions read off the blocks of a pair array. -/
noncomputable def lovelockJetBlockDir {m : ℕ} (x : Fin (m * 2 + 1) → ι × ι) (h : Fin m) :
    LovelockJet ι :=
  lovelockJetSymBasis (x (lovelockBlockSlot h 0)).1 (x (lovelockBlockSlot h 0)).2
    (x (lovelockBlockSlot h 1)).1 (x (lovelockBlockSlot h 1)).2

/-- The `m`-th derivative pair array `T(ij|a₁b₁|c₁d₁|…|a_mb_m|c_md_m)` of `A` at `J`. -/
noncomputable def lovelockJetDerivPair (A : ι → ι → LovelockJet ι → ℝ) (m : ℕ)
    (J : LovelockJet ι) (x : Fin (m * 2 + 1) → ι × ι) : ℝ :=
  iteratedFDeriv ℝ m (A (x 0).1 (x 0).2) J (lovelockJetBlockDir x)

/-! ### Linear algebra of the symmetrised coefficients -/

theorem lovelockJetSymBasis_apply (L : LovelockJet ι →L[ℝ] ℝ) (a b c d : ι) :
    L (lovelockJetSymBasis a b c d) = lovelockJetSymCoeff L a b c d := by
  rw [lovelockJetSymBasis, lovelockJetCoeff_expand]
  simp only [lovelockJetSymCoeff]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

omit [Fintype ι] in
theorem lovelockJetSymBasis_swap01 (a b c d : ι) :
    lovelockJetSymBasis b a c d = lovelockJetSymBasis a b c d := by
  simp only [lovelockJetSymBasis, Prod.mk.injEq, true_and]
  funext a' b' c' d'
  ring

omit [Fintype ι] in
theorem lovelockJetSymBasis_swap23 (a b c d : ι) :
    lovelockJetSymBasis a b d c = lovelockJetSymBasis a b c d := by
  simp only [lovelockJetSymBasis, Prod.mk.injEq, true_and]
  funext a' b' c' d'
  ring

/-- A sum of four Kronecker deltas picks one component. -/
theorem lovelock_sum4_single (M : ι → ι → ι → ι → ℝ) (a' b' e' f' : ι) :
    ∑ a, ∑ b, ∑ e, ∑ f, M a b e f *
      (lovelockKd a a' * (lovelockKd b b' * lovelockKd e e' * lovelockKd f f')) =
      M a' b' e' f' := by
  rw [Fintype.sum_eq_single a' (fun a ha => by simp [lovelockKd, ha])]
  rw [Fintype.sum_eq_single b' (fun b hb => by simp [lovelockKd, hb])]
  rw [Fintype.sum_eq_single e' (fun e he => by simp [lovelockKd, he])]
  rw [Fintype.sum_eq_single f' (fun f hf => by simp [lovelockKd, hf])]
  simp [lovelockKd]

/-- A linear form on jets that annihilates the directions of the cubic coordinate
changes has symmetrised coefficients satisfying the normal-tensor cyclic
identity (Navarro–Navarro Definition 1.2). -/
theorem lovelockJetSymCoeff_normal (L : LovelockJet ι →L[ℝ] ℝ)
    (hL : ∀ c : ι → ι → ι → ι → ℝ, (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → L (lovelockCoordChangeJet c) = 0)
    (a b c d : ι) :
    lovelockJetSymCoeff L a b c d + lovelockJetSymCoeff L a c d b +
      lovelockJetSymCoeff L a d b c = 0 := by
  set S := lovelockJetSymCoeff L with hSdef
  have hS1 : ∀ a b e f, S a b e f = S b a e f := fun _ _ _ _ => by
    simp only [hSdef, lovelockJetSymCoeff]; ring
  have hS2 : ∀ a b e f, S a b e f = S a b f e := fun _ _ _ _ => by
    simp only [hSdef, lovelockJetSymCoeff]; ring
  -- `∑ S c = 0` for every `c` symmetric in its last three indices
  have hpair : ∀ c : ι → ι → ι → ι → ℝ, (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) →
      ∑ a, ∑ b, ∑ e, ∑ f, S a b e f * c a b e f = 0 := by
    intro c hc1 hc2
    have h0 := hL c hc1 hc2
    rw [lovelockCoordChangeJet, lovelockJetCoeff_expand,
      ← lovelockJetSymCoeff_pair L _ (fun a b e f => add_comm _ _)
        (fun a b e f => by rw [hc2 a b e f, hc2 b a e f])] at h0
    have hswap : ∑ a, ∑ b, ∑ e, ∑ f, S a b e f * c b a e f =
        ∑ a, ∑ b, ∑ e, ∑ f, S a b e f * c a b e f := by
      rw [Finset.sum_comm]
      simp only [← hS1]
    simp only [mul_add, Finset.sum_add_distrib] at h0
    rw [hswap] at h0
    linarith
  set c0 : ι → ι → ι → ι → ℝ := fun a' b' e' f' => lovelockKd a' a *
    (lovelockKd b' b * lovelockKd e' c * lovelockKd f' d +
      lovelockKd b' b * lovelockKd e' d * lovelockKd f' c +
      lovelockKd b' c * lovelockKd e' b * lovelockKd f' d +
      lovelockKd b' c * lovelockKd e' d * lovelockKd f' b +
      lovelockKd b' d * lovelockKd e' b * lovelockKd f' c +
      lovelockKd b' d * lovelockKd e' c * lovelockKd f' b) with hc0
  have h := hpair c0 (fun _ _ _ _ => by simp only [hc0]; ring)
    (fun _ _ _ _ => by simp only [hc0]; ring)
  simp only [hc0, mul_add, Finset.sum_add_distrib, lovelock_sum4_single] at h
  have e1 := hS2 a b d c
  have e2 := hS2 a c b d
  have e3 := hS2 a d c b
  linarith

omit [DecidableEq ι] in
/-- Along a line, a derivative annihilates every direction in which the function is constant. -/
theorem lovelock_fderiv_coordChange_eq_zero (f : LovelockJet ι → ℝ)
    (Df : LovelockJet ι →L[ℝ] ℝ) (P : LovelockJet ι) (hDf : HasFDerivAt f Df P)
    (hNat : ∀ c : ι → ι → ι → ι → ℝ, (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) → f (P + lovelockCoordChangeJet c) = f P)
    (c : ι → ι → ι → ι → ℝ) (hc1 : ∀ a b e f, c a b e f = c a e b f)
    (hc2 : ∀ a b e f, c a b e f = c a b f e) : Df (lovelockCoordChangeJet c) = 0 := by
  set V := lovelockCoordChangeJet c
  have hline : HasDerivAt (fun s : ℝ => P + s • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add P
  have h1 : HasFDerivAt f Df (P + (0 : ℝ) • V) := by simpa using hDf
  have hcomp := h1.comp_hasDerivAt (0 : ℝ) hline
  have hconst : (f ∘ fun s : ℝ => P + s • V) = fun _ => f P := by
    funext s
    have hsV : s • V = lovelockCoordChangeJet (s • c) := by
      simp only [V, lovelockCoordChangeJet, Prod.smul_mk, smul_zero, Prod.mk.injEq, true_and]
      funext a b e f
      simp [mul_add]
    simp only [Function.comp_apply, hsV]
    exact hNat (s • c) (fun a b e f => by simp [hc1 a b e f])
      (fun a b e f => by simp [hc2 a b e f])
  rw [hconst] at hcomp
  exact hcomp.unique (hasDerivAt_const (0 : ℝ) (f P))

/-! ### First derivative: re-indexing round 3 and discharging round 1 and round 2 -/

theorem lovelockBlockSlot_one_zero : lovelockBlockSlot (0 : Fin 1) 0 = (1 : Fin (1 * 2 + 1)) := by
  decide

theorem lovelockBlockSlot_one_one : lovelockBlockSlot (0 : Fin 1) 1 = (2 : Fin (1 * 2 + 1)) := by
  decide

/-- Round 3's eq. (4) as the cyclic identity across the free pair and the `cd`
pair (round 1's `hCycle` at positions `0`, `2`; round 2's `hDiv`). -/
theorem lovelockJetPair_div (A : ι → ι → LovelockJet ι → ℝ)
    (DA : ι → ι → LovelockJet ι →L[ℝ] ℝ) (q : ι → ι → ι → ι → ℝ)
    (hDA : ∀ i j, HasFDerivAt (A i j) (DA i j) (lovelockPolyJet q 0 0))
    (hDiv : ∀ t : ι → ι → ι → ι → ι → ℝ, (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockPolyDivergence A q t i = 0) :
    LovelockPairCyclic (lovelockJetPair DA) 0 (lovelockBlockSlot (0 : Fin 1) 1) := by
  rw [lovelockBlockSlot_one_one]
  intro x
  have h02 : (0 : Fin (1 * 2 + 1)) ≠ 2 := by decide
  have h12 : (1 : Fin (1 * 2 + 1)) ≠ 2 := by decide
  have h10 : (1 : Fin (1 * 2 + 1)) ≠ 0 := by decide
  have h := lovelock_cyclic_of_polyDivergence A DA q hDA hDiv (x 0).1 (x 1).1 (x 1).2 (x 0).2
    (x 2).1 (x 2).2
  simp only [lovelockJetPair, Function.update_self, Function.update_of_ne h02,
    Function.update_of_ne h12, Function.update_of_ne h10]
  linarith

/-- Naturality gives the normal-tensor identity inside the derivative variable
(round 2's `hNormal`). -/
theorem lovelockJetPair_normal (A : ι → ι → LovelockJet ι → ℝ)
    (DA : ι → ι → LovelockJet ι →L[ℝ] ℝ) (P : LovelockJet ι)
    (hDA : ∀ i j, HasFDerivAt (A i j) (DA i j) P)
    (hNat : ∀ c : ι → ι → ι → ι → ℝ, (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) →
      ∀ i j, A i j (P + lovelockCoordChangeJet c) = A i j P) :
    LovelockPairCyclic (lovelockJetPair DA) (lovelockBlockSlot (0 : Fin 1) 0)
      (lovelockBlockSlot (0 : Fin 1) 1) := by
  rw [lovelockBlockSlot_one_zero, lovelockBlockSlot_one_one]
  intro x
  have h01 : (0 : Fin (1 * 2 + 1)) ≠ 1 := by decide
  have h02 : (0 : Fin (1 * 2 + 1)) ≠ 2 := by decide
  have h12 : (1 : Fin (1 * 2 + 1)) ≠ 2 := by decide
  have h := lovelockJetSymCoeff_normal (DA (x 0).1 (x 0).2)
    (fun c hc1 hc2 => lovelock_fderiv_coordChange_eq_zero _ _ P (hDA _ _)
      (fun c hc1 hc2 => hNat c hc1 hc2 _ _) c hc1 hc2) (x 1).1 (x 1).2 (x 2).1 (x 2).2
  simp only [lovelockJetPair, Function.update_self, Function.update_of_ne h02,
    Function.update_of_ne h12, Function.update_of_ne h01]
  exact h

omit [Fintype ι] in
/-- Symmetry inside each pair of the first-derivative array of a symmetric tensor. -/
theorem lovelockJetPair_swap (DA : ι → ι → LovelockJet ι →L[ℝ] ℝ)
    (hDsym : ∀ i j, DA i j = DA j i) (x : Fin (1 * 2 + 1) → ι × ι) (r : Fin (1 * 2 + 1)) :
    lovelockJetPair DA (Function.update x r (x r).swap) = lovelockJetPair DA x := by
  have h01 : (0 : Fin (1 * 2 + 1)) ≠ 1 := by decide
  have h02 : (0 : Fin (1 * 2 + 1)) ≠ 2 := by decide
  have h12 : (1 : Fin (1 * 2 + 1)) ≠ 2 := by decide
  fin_cases r
  · simp only [lovelockJetPair]
    simp only [Fin.zero_eta, Function.update_self, Prod.fst_swap, Prod.snd_swap,
      Function.update_of_ne h01.symm, Function.update_of_ne h02.symm]
    rw [hDsym]
  · simp only [lovelockJetPair]
    simp only [Fin.mk_one, Function.update_self, Prod.fst_swap, Prod.snd_swap,
      Function.update_of_ne h01, Function.update_of_ne h12.symm, lovelockJetSymCoeff]
    ring
  · simp only [lovelockJetPair]
    have h2 : (⟨2, by decide⟩ : Fin (1 * 2 + 1)) = 2 := rfl
    simp only [h2, Function.update_self, Prod.fst_swap, Prod.snd_swap,
      Function.update_of_ne h02, Function.update_of_ne h12, lovelockJetSymCoeff]
    ring

omit [Fintype ι] [DecidableEq ι] in
theorem lovelock_fderiv_symm (A : ι → ι → LovelockJet ι → ℝ)
    (DA : ι → ι → LovelockJet ι →L[ℝ] ℝ) (P : LovelockJet ι)
    (hDA : ∀ i j, HasFDerivAt (A i j) (DA i j) P) (hSym : ∀ i j, A i j = A j i) (i j : ι) :
    DA i j = DA j i :=
  (hDA i j).unique (by rw [hSym i j]; exact hDA j i)

/-- Invariance of the first-derivative array under every permutation of its
three pairs (round 1's `hPerm`), from symmetry, naturality and the divergence
condition. -/
theorem lovelockJetPair_perm (A : ι → ι → LovelockJet ι → ℝ)
    (DA : ι → ι → LovelockJet ι →L[ℝ] ℝ) (q : ι → ι → ι → ι → ℝ)
    (hSym : ∀ i j, A i j = A j i)
    (hDA : ∀ i j, HasFDerivAt (A i j) (DA i j) (lovelockPolyJet q 0 0))
    (hNat : ∀ c : ι → ι → ι → ι → ℝ, (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) →
      ∀ i j, A i j (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c) = A i j (lovelockPolyJet q 0 0))
    (hDiv : ∀ t : ι → ι → ι → ι → ι → ℝ, (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockPolyDivergence A q t i = 0)
    (x : Fin (1 * 2 + 1) → ι × ι) (σ : Equiv.Perm (Fin (1 * 2 + 1))) :
    lovelockJetPair DA (x ∘ σ) = lovelockJetPair DA x := by
  refine lovelockBlock_perm (lovelockJetPair DA)
    (lovelockJetPair_swap DA (lovelock_fderiv_symm A DA _ hDA hSym)) ?_ 0
    (lovelockJetPair_normal A DA _ hDA hNat) (lovelockJetPair_div A DA q hDA hDiv) x σ
  intro h l y
  have hh : h = 0 := Subsingleton.elim _ _
  have hl : l = 0 := Subsingleton.elim _ _
  subst hh hl
  simp [lovelockBlockSwap]

/-- Dimension cutoff for the first derivative: in at most two coordinates the
coefficients `∂A_ij/∂g_{ab,cd}` (symmetrised) of a symmetric natural tensor that is
divergence-free along cubic metrics vanish at the normal jet. Round 1's
`lovelockPair_dimension_cutoff` with `hSwap`, `hPerm` and `hCycle` derived. -/
theorem lovelockJetPair_dimension_cutoff {n : ℕ} (hDim : n < 1 * 2 + 1)
    (A : Fin n → Fin n → LovelockJet (Fin n) → ℝ)
    (DA : Fin n → Fin n → LovelockJet (Fin n) →L[ℝ] ℝ) (q : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hSym : ∀ i j, A i j = A j i)
    (hDA : ∀ i j, HasFDerivAt (A i j) (DA i j) (lovelockPolyJet q 0 0))
    (hNat : ∀ c : Fin n → Fin n → Fin n → Fin n → ℝ, (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) →
      ∀ i j, A i j (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c) = A i j (lovelockPolyJet q 0 0))
    (hDiv : ∀ t : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ,
      (∀ a b c d j, t a b c d j = t b a c d j) → ∀ i, lovelockPolyDivergence A q t i = 0)
    (i j a b c d : Fin n) : lovelockJetSymCoeff (DA i j) a b c d = 0 := by
  have h02 : (0 : Fin (1 * 2 + 1)) ≠ 2 := by decide
  have hcyc := lovelockJetPair_div A DA q hDA hDiv
  rw [lovelockBlockSlot_one_one] at hcyc
  exact lovelockPair_dimension_cutoff hDim (lovelockJetPair DA)
    (lovelockJetPair_swap DA (lovelock_fderiv_symm A DA _ hDA hSym))
    (lovelockJetPair_perm A DA q hSym hDA hNat hDiv) 0 2 h02 hcyc ![(i, j), (a, b), (c, d)]

/-! ### Every order -/

theorem lovelockBlockSlot_inj {m : ℕ} {h l : Fin m} {e e' : Fin 2}
    (H : lovelockBlockSlot h e = lovelockBlockSlot l e') : h = l ∧ e = e' :=
  have H' := finProdFinEquiv.injective (Fin.succ_injective _ H)
  ⟨congrArg Prod.fst H', congrArg Prod.snd H'⟩

/-- The normal jets form an affine slice: moving along a second-derivative
direction symmetric in its last pair stays among them. -/
theorem lovelockPolyJet_add_dir (q T : ι → ι → ι → ι → ℝ)
    (hT : ∀ a b e f, T a b e f = T a b f e) (s : ℝ) :
    lovelockPolyJet q 0 0 + s • ((0, 0, T) : LovelockJet ι) = lovelockPolyJet (q + s • T) 0 0 := by
  simp only [lovelockPolyJet, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext a b
    simp [lovelockPolyMetric]
  · funext a b e
    simp [lovelockPolyFirst]
  · funext a b e f
    have h' : s * T a b e f = s * T a b f e := by rw [hT a b e f]
    simp [lovelockPolySecond]
    linarith

/-- The `m`-th iterated derivative of a smooth function that vanishes on a set `S`
vanishes there in directions along which `S` is invariant. -/
theorem lovelock_iteratedFDeriv_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F) (hG : ContDiff ℝ ∞ G) (S D : Set E)
    (hSD : ∀ x ∈ S, ∀ d ∈ D, ∀ s : ℝ, x + s • d ∈ S) (hS : ∀ x ∈ S, G x = 0) :
    ∀ (m : ℕ) (x : E), x ∈ S → ∀ v : Fin m → E, (∀ k, v k ∈ D) →
      iteratedFDeriv ℝ m G x v = 0 := by
  intro m
  induction m with
  | zero => intro x hx v _; simp [hS x hx]
  | succ m ih =>
    intro x hx v hv
    rw [iteratedFDeriv_succ_apply_left]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m G) x :=
      (hG.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top m)).differentiableAt
    have hline : HasDerivAt (fun s : ℝ => x + s • v 0) (v 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v 0)).const_add x
    have h1 : HasFDerivAt (iteratedFDeriv ℝ m G) (fderiv ℝ (iteratedFDeriv ℝ m G) x)
        (x + (0 : ℝ) • v 0) := by
      simpa using hdiff.hasFDerivAt
    have hcomp := (h1.continuousMultilinear_apply_const (Fin.tail v)).comp_hasDerivAt (0 : ℝ) hline
    have hzero : ((fun y => iteratedFDeriv ℝ m G y (Fin.tail v)) ∘ fun s : ℝ => x + s • v 0) =
        fun _ => 0 := by
      funext s
      exact ih _ (hSD x hx (v 0) (hv 0) s) _ (fun k => hv k.succ)
    rw [hzero] at hcomp
    simpa using hcomp.unique (hasDerivAt_const (0 : ℝ) (0 : F))

/-- The normal jets `(δ, 0, ½(q + qᵀ))` are invariant under moving along
second-derivative directions symmetric in their last pair. -/
theorem lovelock_normalJets_invariant :
    ∀ x ∈ Set.range (fun q : ι → ι → ι → ι → ℝ => lovelockPolyJet q 0 0),
      ∀ d ∈ {v : LovelockJet ι | v.1 = 0 ∧ v.2.1 = 0 ∧ ∀ a b e f, v.2.2 a b e f = v.2.2 a b f e},
        ∀ s : ℝ, x + s • d ∈ Set.range (fun q : ι → ι → ι → ι → ℝ => lovelockPolyJet q 0 0) := by
  rintro _ ⟨q, rfl⟩ ⟨d1, d2, T⟩ ⟨hd1, hd2, hT⟩ s
  simp only at hd1 hd2 hT
  subst hd1 hd2
  exact ⟨q + s • T, (lovelockPolyJet_add_dir q T hT s).symm⟩

omit [Fintype ι] in
theorem lovelockJetSymBasis_mem (a b c d : ι) :
    lovelockJetSymBasis a b c d ∈
      {v : LovelockJet ι | v.1 = 0 ∧ v.2.1 = 0 ∧ ∀ a b e f, v.2.2 a b e f = v.2.2 a b f e} := by
  refine ⟨rfl, rfl, fun a' b' e f => ?_⟩
  simp only [lovelockJetSymBasis]
  ring

omit [Fintype ι] in
/-- The block directions of the first `m` blocks only see those blocks. -/
theorem lovelockJetBlockDir_init {m : ℕ} (x y : Fin ((m + 1) * 2 + 1) → ι × ι)
    (hxy : ∀ k : Fin m, ∀ e, y (lovelockBlockSlot k.castSucc e) = x (lovelockBlockSlot k.castSucc e)) :
    Fin.init (lovelockJetBlockDir y) = Fin.init (lovelockJetBlockDir x) := by
  funext k
  simp only [Fin.init, lovelockJetBlockDir, hxy]

theorem lovelockBlockSlot_castSucc_ne_last {m : ℕ} (k : Fin m) (e e' : Fin 2) :
    lovelockBlockSlot k.castSucc e ≠ lovelockBlockSlot (Fin.last m) e' := by
  intro H
  exact (Fin.castSucc_lt_last k).ne (lovelockBlockSlot_inj H).1

/-- The cyclic identity (5) for the derivative of `fderiv A` in directions along
the normal jets (core of `lovelockJetDerivPair_div`). -/
theorem lovelock_iteratedFDeriv_fderiv_cyclic (A : ι → ι → LovelockJet ι → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (hDiv : ∀ (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ),
      (∀ a b c d j, t a b c d j = t b a c d j) → ∀ i, lovelockPolyDivergence A q t i = 0)
    (m : ℕ) (q : ι → ι → ι → ι → ℝ) (v : Fin m → LovelockJet ι)
    (hv : ∀ k, v k ∈
      {v : LovelockJet ι | v.1 = 0 ∧ v.2.1 = 0 ∧ ∀ a b e f, v.2.2 a b e f = v.2.2 a b f e})
    (i j a b c d : ι) :
    iteratedFDeriv ℝ m (fun J => fderiv ℝ (A i j) J) (lovelockPolyJet q 0 0) v
        (lovelockJetSymBasis a b c d) +
      iteratedFDeriv ℝ m (fun J => fderiv ℝ (A i c) J) (lovelockPolyJet q 0 0) v
        (lovelockJetSymBasis a b d j) +
      iteratedFDeriv ℝ m (fun J => fderiv ℝ (A i d) J) (lovelockPolyJet q 0 0) v
        (lovelockJetSymBasis a b j c) = 0 := by
  have hcd : ∀ k, ContDiff ℝ ∞ (fun J => fderiv ℝ (A i k) J) := fun k =>
    (hA i k).fderiv_right (by exact_mod_cast le_top)
  have hm : (m : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hGsmooth : ContDiff ℝ ∞ ((fun J => fderiv ℝ (A i j) J (lovelockJetSymBasis a b c d)) +
      (fun J => fderiv ℝ (A i c) J (lovelockJetSymBasis a b d j)) +
      (fun J => fderiv ℝ (A i d) J (lovelockJetSymBasis a b j c))) :=
    (((hcd j).clm_apply contDiff_const).add ((hcd c).clm_apply contDiff_const)).add
      ((hcd d).clm_apply contDiff_const)
  have hz := lovelock_iteratedFDeriv_eq_zero _ hGsmooth _ _ lovelock_normalJets_invariant
    (by
      rintro _ ⟨q', rfl⟩
      have hDA : ∀ i' j', HasFDerivAt (A i' j') (fderiv ℝ (A i' j') (lovelockPolyJet q' 0 0))
          (lovelockPolyJet q' 0 0) := fun i' j' =>
        ((hA i' j').differentiable (by simp)).differentiableAt.hasFDerivAt
      have h := lovelock_cyclic_of_polyDivergence A _ q' hDA (hDiv q') i a b j c d
      simp only [Pi.add_apply, lovelockJetSymBasis_apply]
      linarith)
    m (lovelockPolyJet q 0 0) ⟨q, rfl⟩ v hv
  rw [iteratedFDeriv_add_apply, iteratedFDeriv_add_apply] at hz
  · simp only [add_apply] at hz
    rw [iteratedFDeriv_clm_apply_const_apply (hcd j) hm,
      iteratedFDeriv_clm_apply_const_apply (hcd c) hm,
      iteratedFDeriv_clm_apply_const_apply (hcd d) hm] at hz
    exact hz
  · exact ((hcd j).clm_apply contDiff_const).contDiffAt.of_le hm
  · exact ((hcd c).clm_apply contDiff_const).contDiffAt.of_le hm
  · exact (((hcd j).clm_apply contDiff_const).add
      ((hcd c).clm_apply contDiff_const)).contDiffAt.of_le hm
  · exact ((hcd d).clm_apply contDiff_const).contDiffAt.of_le hm

/-- The `(m+1)`-th derivative array through the `m`-th derivative of `fderiv A`,
for arrays that agree with `x` on the first `m` blocks. -/
theorem lovelockJetDerivPair_succ (A : ι → ι → LovelockJet ι → ℝ) (m : ℕ) (J : LovelockJet ι)
    (x y : Fin ((m + 1) * 2 + 1) → ι × ι)
    (hy : ∀ k : Fin m, ∀ e, y (lovelockBlockSlot k.castSucc e) = x (lovelockBlockSlot k.castSucc e)) :
    lovelockJetDerivPair A (m + 1) J y =
      iteratedFDeriv ℝ m (fun J' => fderiv ℝ (A (y 0).1 (y 0).2) J') J
        (Fin.init (lovelockJetBlockDir x))
        (lovelockJetSymBasis (y (lovelockBlockSlot (Fin.last m) 0)).1
          (y (lovelockBlockSlot (Fin.last m) 0)).2 (y (lovelockBlockSlot (Fin.last m) 1)).1
          (y (lovelockBlockSlot (Fin.last m) 1)).2) := by
  rw [lovelockJetDerivPair, iteratedFDeriv_succ_apply_right, lovelockJetBlockDir_init x y hy]
  rfl

/-- Navarro–Navarro eq. (5): for a smooth tensor `A` that is divergence-free
along every cubic metric through every normal jet, the `(m+1)`-th derivative
array at a normal jet satisfies the cyclic identity over `j c d` across the free
pair `ij` and the pair `cd` of the last derivative variable. -/
theorem lovelockJetDerivPair_div (A : ι → ι → LovelockJet ι → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (hDiv : ∀ (q : ι → ι → ι → ι → ℝ) (t : ι → ι → ι → ι → ι → ℝ),
      (∀ a b c d j, t a b c d j = t b a c d j) → ∀ i, lovelockPolyDivergence A q t i = 0)
    (m : ℕ) (q : ι → ι → ι → ι → ℝ) :
    LovelockPairCyclic (lovelockJetDerivPair A (m + 1) (lovelockPolyJet q 0 0)) 0
      (lovelockBlockSlot (Fin.last m) 1) := by
  intro x
  have hL1 : lovelockBlockSlot (Fin.last m) 1 ≠ 0 := lovelockBlockSlot_ne_zero _ _
  have hL0 : lovelockBlockSlot (Fin.last m) 0 ≠ 0 := lovelockBlockSlot_ne_zero _ _
  have hL01 : lovelockBlockSlot (Fin.last m) 0 ≠ lovelockBlockSlot (Fin.last m) 1 :=
    lovelockBlockSlot_ne _ _ 0 1 (by decide)
  have hfix : ∀ (p p' : ι × ι) (k : Fin m) (e : Fin 2),
      Function.update (Function.update x 0 p) (lovelockBlockSlot (Fin.last m) 1) p'
        (lovelockBlockSlot k.castSucc e) = x (lovelockBlockSlot k.castSucc e) := by
    intro p p' k e
    rw [Function.update_of_ne (lovelockBlockSlot_castSucc_ne_last k e 1),
      Function.update_of_ne (lovelockBlockSlot_ne_zero _ _)]
  rw [lovelockJetDerivPair_succ A m _ x x (fun _ _ => rfl),
    lovelockJetDerivPair_succ A m _ x _ (hfix _ _), lovelockJetDerivPair_succ A m _ x _ (hfix _ _)]
  simp only [Function.update_self, Function.update_of_ne hL1.symm, Function.update_of_ne hL01,
    Function.update_of_ne hL0]
  exact lovelock_iteratedFDeriv_fderiv_cyclic A hA hDiv m q _
    (fun k => lovelockJetSymBasis_mem _ _ _ _) _ _ _ _ _ _

/-- The normal-tensor identity inside the last derivative variable of the
`(m+1)`-th derivative array, from naturality at every normal jet. -/
theorem lovelockJetDerivPair_normal (A : ι → ι → LovelockJet ι → ℝ)
    (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (hNat : ∀ (q c : ι → ι → ι → ι → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) →
      ∀ i j, A i j (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c) = A i j (lovelockPolyJet q 0 0))
    (m : ℕ) (q : ι → ι → ι → ι → ℝ) :
    LovelockPairCyclic (lovelockJetDerivPair A (m + 1) (lovelockPolyJet q 0 0))
      (lovelockBlockSlot (Fin.last m) 0) (lovelockBlockSlot (Fin.last m) 1) := by
  intro x
  have hL1 : lovelockBlockSlot (Fin.last m) 1 ≠ 0 := lovelockBlockSlot_ne_zero _ _
  have hL0 : lovelockBlockSlot (Fin.last m) 0 ≠ 0 := lovelockBlockSlot_ne_zero _ _
  have hL01 : lovelockBlockSlot (Fin.last m) 0 ≠ lovelockBlockSlot (Fin.last m) 1 :=
    lovelockBlockSlot_ne _ _ 0 1 (by decide)
  have hfix : ∀ (p p' : ι × ι) (k : Fin m) (e : Fin 2),
      Function.update (Function.update x (lovelockBlockSlot (Fin.last m) 0) p)
        (lovelockBlockSlot (Fin.last m) 1) p' (lovelockBlockSlot k.castSucc e) =
        x (lovelockBlockSlot k.castSucc e) := by
    intro p p' k e
    rw [Function.update_of_ne (lovelockBlockSlot_castSucc_ne_last k e 1),
      Function.update_of_ne (lovelockBlockSlot_castSucc_ne_last k e 0)]
  rw [lovelockJetDerivPair_succ A m _ x x (fun _ _ => rfl),
    lovelockJetDerivPair_succ A m _ x _ (hfix _ _), lovelockJetDerivPair_succ A m _ x _ (hfix _ _)]
  simp only [Function.update_self, Function.update_of_ne hL1.symm, Function.update_of_ne hL0.symm,
    Function.update_of_ne hL01]
  have hm : (m : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hcd : ContDiff ℝ ∞ (fun J => fderiv ℝ (A (x 0).1 (x 0).2) J) :=
    (hA _ _).fderiv_right (by exact_mod_cast le_top)
  have h := lovelockJetSymCoeff_normal (iteratedFDeriv ℝ m (fun J => fderiv ℝ (A (x 0).1 (x 0).2) J)
    (lovelockPolyJet q 0 0) (Fin.init (lovelockJetBlockDir x))) (by
      intro c hc1 hc2
      rw [← iteratedFDeriv_clm_apply_const_apply hcd hm]
      refine lovelock_iteratedFDeriv_eq_zero _ (hcd.clm_apply contDiff_const) _ _
        lovelock_normalJets_invariant ?_ m _ ⟨q, rfl⟩ _ (fun k => lovelockJetSymBasis_mem _ _ _ _)
      rintro _ ⟨q', rfl⟩
      have hDA := ((hA (x 0).1 (x 0).2).differentiable (by simp)).differentiableAt
        (x := lovelockPolyJet q' 0 0)
      exact lovelock_fderiv_coordChange_eq_zero _ _ _ hDA.hasFDerivAt
        (fun c hc1 hc2 => hNat q' c hc1 hc2 _ _) c hc1 hc2)
    (x (lovelockBlockSlot (Fin.last m) 0)).1 (x (lovelockBlockSlot (Fin.last m) 0)).2
    (x (lovelockBlockSlot (Fin.last m) 1)).1 (x (lovelockBlockSlot (Fin.last m) 1)).2
  simp only [← lovelockJetSymBasis_apply] at h
  exact h

/-- Interchanging two derivative variables moves block `h'` to block `swap h l h'`. -/
theorem lovelockBlockSwap_slot' {m : ℕ} (h l h' : Fin m) (e : Fin 2) :
    lovelockBlockSwap h l (lovelockBlockSlot h' e) = lovelockBlockSlot (Equiv.swap h l h') e := by
  by_cases hh : h' = h
  · subst hh
    rw [Equiv.swap_apply_left, lovelockBlockSwap_slot]
  by_cases hl : h' = l
  · subst hl
    have hcomm : lovelockBlockSwap h h' = lovelockBlockSwap h' h := by
      simp only [lovelockBlockSwap, Equiv.swap_comm (lovelockBlockSlot h 0),
        Equiv.swap_comm (lovelockBlockSlot h 1)]
    rw [Equiv.swap_apply_right, hcomm, lovelockBlockSwap_slot]
  rw [Equiv.swap_apply_of_ne_of_ne hh hl, lovelockBlockSwap, Equiv.Perm.mul_apply]
  have hne : ∀ e' (k : Fin m), h' ≠ k → lovelockBlockSlot h' e ≠ lovelockBlockSlot k e' :=
    fun e' k hk H => hk (lovelockBlockSlot_inj H).1
  rw [Equiv.swap_apply_of_ne_of_ne (hne 1 h hh) (hne 1 l hl),
    Equiv.swap_apply_of_ne_of_ne (hne 0 h hh) (hne 0 l hl)]

/-- Dimension cutoff at every order: for an analytic symmetric tensor `A` that is
natural and divergence-free along cubic metrics through every normal jet, in `n`
coordinates the `(m+1)`-th derivative array at a normal jet vanishes when
`n < 2(m+1)+1`. Round 2's `lovelockBlock_dimension_cutoff` with `hSwap`, `hBlock`,
`hNormal` and `hDiv` all derived. -/
theorem lovelockJetDerivPair_dimension_cutoff {m n : ℕ} (hDim : n < (m + 1) * 2 + 1)
    (A : Fin n → Fin n → LovelockJet (Fin n) → ℝ)
    (hA : ∀ i j, ContDiff ℝ ω (A i j)) (hSym : ∀ i j, A i j = A j i)
    (hNat : ∀ (q c : Fin n → Fin n → Fin n → Fin n → ℝ), (∀ a b e f, c a b e f = c a e b f) →
      (∀ a b e f, c a b e f = c a b f e) →
      ∀ i j, A i j (lovelockPolyJet q 0 0 + lovelockCoordChangeJet c) = A i j (lovelockPolyJet q 0 0))
    (hDiv : ∀ (q : Fin n → Fin n → Fin n → Fin n → ℝ) (t : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ),
      (∀ a b c d j, t a b c d j = t b a c d j) → ∀ i, lovelockPolyDivergence A q t i = 0)
    (q : Fin n → Fin n → Fin n → Fin n → ℝ) (x : Fin ((m + 1) * 2 + 1) → Fin n × Fin n) :
    lovelockJetDerivPair A (m + 1) (lovelockPolyJet q 0 0) x = 0 := by
  have hA' : ∀ i j, ContDiff ℝ ∞ (A i j) := fun i j => (hA i j).of_le le_top
  refine lovelockBlock_dimension_cutoff hDim _ ?_ ?_ (Fin.last m)
    (lovelockJetDerivPair_normal A hA' hNat m q) (lovelockJetDerivPair_div A hA' hDiv m q) x
  · -- symmetry inside each pair
    intro y r
    by_cases hr : r = 0
    · subst hr
      have hdir : lovelockJetBlockDir (Function.update y 0 (y 0).swap) = lovelockJetBlockDir y := by
        funext h
        simp only [lovelockJetBlockDir, Function.update_of_ne (lovelockBlockSlot_ne_zero _ _)]
      simp only [lovelockJetDerivPair, hdir, Function.update_self, Prod.fst_swap, Prod.snd_swap]
      rw [hSym]
    · obtain ⟨h, e, rfl⟩ := lovelockBlockSlot_surj r hr
      have hdir : lovelockJetBlockDir (Function.update y (lovelockBlockSlot h e)
          (y (lovelockBlockSlot h e)).swap) = lovelockJetBlockDir y := by
        funext h'
        simp only [lovelockJetBlockDir, Function.update_apply]
        split_ifs with h1 h2 h2
        · exact absurd (h1.trans h2.symm) (lovelockBlockSlot_ne _ _ 0 1 (by decide))
        · rw [← h1]
          exact lovelockJetSymBasis_swap01 _ _ _ _
        · rw [← h2]
          exact lovelockJetSymBasis_swap23 _ _ _ _
        · rfl
      simp only [lovelockJetDerivPair, hdir,
        Function.update_of_ne (lovelockBlockSlot_ne_zero h e).symm]
  · -- interchange of two derivative variables
    intro h l y
    have hdir : lovelockJetBlockDir (y ∘ lovelockBlockSwap h l) =
        lovelockJetBlockDir y ∘ Equiv.swap h l := by
      funext h'
      simp only [lovelockJetBlockDir, Function.comp_apply, lovelockBlockSwap_slot']
    simp only [lovelockJetDerivPair, hdir, Function.comp_apply, lovelockBlockSwap_zero]
    exact (hA _ _).contDiffAt.iteratedFDeriv_comp_perm _ _

end Coelestis.GeneralRelativity
