import CoelestisStatements.GeneralRelativity.LovelockPolynomialJetDivergence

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

/-- Round 3's eq. (4) as the cyclic identity across the free pair and the `cd`
pair (round 1's `hCycle` at positions `0`, `2`; round 2's `hDiv`). -/
theorem lovelockJetPair_div (A : ι → ι → LovelockJet ι → ℝ)
    (DA : ι → ι → LovelockJet ι →L[ℝ] ℝ) (q : ι → ι → ι → ι → ℝ)
    (hDA : ∀ i j, HasFDerivAt (A i j) (DA i j) (lovelockPolyJet q 0 0))
    (hDiv : ∀ t : ι → ι → ι → ι → ι → ℝ, (∀ a b c d j, t a b c d j = t b a c d j) →
      ∀ i, lovelockPolyDivergence A q t i = 0) :
    LovelockPairCyclic (lovelockJetPair DA) 0 (lovelockBlockSlot (0 : Fin 1) 1) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Coelestis.GeneralRelativity
