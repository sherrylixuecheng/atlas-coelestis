import CoelestisStatements.GeneralRelativity.LovelockPairCyclicVanishing

/-!
# GR-15 · Pair-interchange symmetry of Lovelock coefficients from the divergence identity

**Theory.** Let `T_ij(g, ∂g, ∂²g)` be a natural symmetric (0,2)-tensor. At a
point, in normal coordinates, its `m`-th derivative with respect to the second
metric derivatives `g_{ab,cd}` is a coefficient array
`T^{ij a₁b₁c₁d₁ … a_mb_mc_md_m}` with `2m+1` index pairs: the free pair `ij`
(position `0`) and, for each derivative variable `h`, the pairs `a_hb_h` and
`c_hd_h` (positions `lovelockBlockSlot h 0` and `lovelockBlockSlot h 1`).
Navarro–Navarro, *Lovelock's theorem revisited* (arXiv:1005.2386), show that
these arrays lie in `Div^m ⊂ S² ⊗ S^m N*` (their Definition 1.10) and that
`Div^m` is exactly the space of arrays with the pair symmetries of their
Lemma 2.1.

**Inputs (definitional or encoding).**
* `hSwap`: symmetry inside every pair (`T_ij` symmetric; each `g_{ab,cd}`
  symmetric in `ab` and in `cd`, their Definition 1.2).
* `hBlock`: invariance under interchanging two derivative variables, i.e. two
  blocks `(a_hb_h c_hd_h) ↔ (a_lb_l c_ld_l)` (mixed partial derivatives commute:
  the factor `S^m`).
* `hNormal`: the normal-tensor cyclic identity in one block,
  `T(..ab|cd..) + T(..ac|db..) + T(..ad|bc..) = 0` (Definition 1.2; in normal
  coordinates the second derivatives form a normal tensor).
* `hDiv`: the divergence identity of their Lemma 1.9, eq. (4), and
  Definition 1.10, eq. (5): the cyclic sum over `(j c₁ d₁)` vanishes,
  `T(ij|..|cd) + T(ic|..|dj) + T(id|..|jc) = 0`, i.e. `LovelockPairCyclic`
  across the free pair and the pair `c₁d₁`. This identity is the encoding of
  `∇_j T^{ij} = 0`. The theorems `lovelockBlock_div_of_thirdJet` and
  `lovelockBlock_dimension_cutoff_of_thirdJet` replace it by `hThird`: the
  coefficients of the third derivatives `g_{ab,cdj}` in `∇_j T^{ij}` pair to
  zero with every third jet symmetric in `ab` and in `cdj` (the step "valid
  for any metric" of the proof of Lemma 1.9).

**Derived here.**
* `lovelockPair_exchange`: inside-pair symmetry and one cyclic identity across
  two positions give the interchange of those two pairs (the normal-tensor
  identity `T_{ijkl} = T_{klij}` in the proof of N–N Lemma 2.1).
* `lovelockBlock_perm`: invariance under every permutation of the `2m+1` pairs
  (N–N Lemma 2.1 item 2), in particular the interchange of the free pair with a
  derivative pair.
* `lovelockBlock_cyclic`: the cyclic identity across every two pair positions
  (Lemma 2.1 item 3).
* `lovelockBlock_dimension_cutoff`: the coefficient vanishes when `n < 2m+1`
  (round-1 `lovelockPair_dimension_cutoff` with its `hPerm` removed).
* `lovelock_normal_fiber_affine_of_divergence`: GR-54.1 in four dimensions with
  the pair symmetries replaced by the inputs above.

* `lovelock_cyclic_of_thirdJet`: the symmetrisation step of the proof of
  Lemma 1.9, from `hThird` to eq. (4).

**Not covered.** The chain-rule computation identifying the third-derivative
coefficient of `∇_j T^{ij}` with the derivative coefficients, the fact that the
third jets of metrics in normal coordinates range over all arrays symmetric in
`ab` and in `cdj` (asserted, not proved, by N–N), the repetition of this for the
higher derivatives in Definition 1.10, the Hessian representation
`hCoordinates` of an actual natural tensor, and the invariant theory of N–N
Lemma 2.2.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- Position of pair `e` (`0`: `ab`, `1`: `cd`) of the `h`-th derivative
variable `g_{ab,cd}`; position `0` is the free pair. -/
def lovelockBlockSlot {m : ℕ} (h : Fin m) (e : Fin 2) : Fin (m * 2 + 1) :=
  (finProdFinEquiv (h, e)).succ

/-- Interchange of the derivative variables `h` and `l` (both of their pairs). -/
def lovelockBlockSwap {m : ℕ} (h l : Fin m) : Equiv.Perm (Fin (m * 2 + 1)) :=
  Equiv.swap (lovelockBlockSlot h 0) (lovelockBlockSlot l 0) *
    Equiv.swap (lovelockBlockSlot h 1) (lovelockBlockSlot l 1)

/-- Symmetry inside each pair and the cyclic identity across positions `r`, `s`
give invariance under interchanging the pairs at `r` and `s`. -/
theorem lovelockPair_exchange {m : ℕ} {ι : Type*} (C : (Fin m → ι × ι) → ℝ)
    (hSwap : ∀ (x : Fin m → ι × ι) (r : Fin m), C (Function.update x r (x r).swap) = C x)
    (r s : Fin m) (hrs : r ≠ s) (hCyc : LovelockPairCyclic C r s)
    (x : Fin m → ι × ι) : C (x ∘ Equiv.swap r s) = C x := by
  sorry

/-- The block structure and the two cyclic identities give invariance under
every permutation of the `2m+1` pairs (Navarro–Navarro Lemma 2.1 item 2). -/
theorem lovelockBlock_perm {m : ℕ} {ι : Type*} (C : (Fin (m * 2 + 1) → ι × ι) → ℝ)
    (hSwap : ∀ (x : Fin (m * 2 + 1) → ι × ι) (r : Fin (m * 2 + 1)),
      C (Function.update x r (x r).swap) = C x)
    (hBlock : ∀ (h l : Fin m) (x : Fin (m * 2 + 1) → ι × ι),
      C (x ∘ lovelockBlockSwap h l) = C x)
    (h0 : Fin m) (hNormal : LovelockPairCyclic C (lovelockBlockSlot h0 0) (lovelockBlockSlot h0 1))
    (hDiv : LovelockPairCyclic C 0 (lovelockBlockSlot h0 1))
    (x : Fin (m * 2 + 1) → ι × ι) (σ : Equiv.Perm (Fin (m * 2 + 1))) : C (x ∘ σ) = C x := by
  sorry

/-- The cyclic identity across every two pair positions (Lemma 2.1 item 3). -/
theorem lovelockBlock_cyclic {m : ℕ} {ι : Type*} (C : (Fin (m * 2 + 1) → ι × ι) → ℝ)
    (hSwap : ∀ (x : Fin (m * 2 + 1) → ι × ι) (r : Fin (m * 2 + 1)),
      C (Function.update x r (x r).swap) = C x)
    (hBlock : ∀ (h l : Fin m) (x : Fin (m * 2 + 1) → ι × ι),
      C (x ∘ lovelockBlockSwap h l) = C x)
    (h0 : Fin m) (hNormal : LovelockPairCyclic C (lovelockBlockSlot h0 0) (lovelockBlockSlot h0 1))
    (hDiv : LovelockPairCyclic C 0 (lovelockBlockSlot h0 1))
    (r s : Fin (m * 2 + 1)) (hrs : r ≠ s) : LovelockPairCyclic C r s := by
  sorry

/-- Dimension cutoff from definitional symmetries, the normal-tensor cyclic
identity and the divergence identity: an `m`-th derivative coefficient in `n`
coordinates vanishes when `n < 2m+1`. -/
theorem lovelockBlock_dimension_cutoff {m n : ℕ} (hDim : n < m * 2 + 1)
    (C : (Fin (m * 2 + 1) → Fin n × Fin n) → ℝ)
    (hSwap : ∀ (x : Fin (m * 2 + 1) → Fin n × Fin n) (r : Fin (m * 2 + 1)),
      C (Function.update x r (x r).swap) = C x)
    (hBlock : ∀ (h l : Fin m) (x : Fin (m * 2 + 1) → Fin n × Fin n),
      C (x ∘ lovelockBlockSwap h l) = C x)
    (h0 : Fin m) (hNormal : LovelockPairCyclic C (lovelockBlockSlot h0 0) (lovelockBlockSlot h0 1))
    (hDiv : LovelockPairCyclic C 0 (lovelockBlockSlot h0 1))
    (x : Fin (m * 2 + 1) → Fin n × Fin n) : C x = 0 := by
  sorry

/-- GR-54.1 in four dimensions with the pair symmetries replaced by the
definitional block symmetries, the normal-tensor cyclic identity and the
divergence identity, for second-order coefficients (`m = 2`, five pairs). -/
theorem lovelock_normal_fiber_affine_of_divergence {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (H : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hD : ∀ x, HasFDerivAt f (D x) x)
    (hH : ∀ x, HasFDerivAt D (H x) x)
    (C : E → (Fin (2 * 2 + 1) → Fin 4 × Fin 4) → ℝ)
    (hSwap : ∀ x (a : Fin (2 * 2 + 1) → Fin 4 × Fin 4) (r : Fin (2 * 2 + 1)),
      C x (Function.update a r (a r).swap) = C x a)
    (hBlock : ∀ x (h l : Fin 2) (a : Fin (2 * 2 + 1) → Fin 4 × Fin 4),
      C x (a ∘ lovelockBlockSwap h l) = C x a)
    (hNormal : ∀ x, LovelockPairCyclic (C x) (lovelockBlockSlot 0 0) (lovelockBlockSlot 0 1))
    (hDiv : ∀ x, LovelockPairCyclic (C x) 0 (lovelockBlockSlot 0 1))
    (hCoordinates : ∀ x u v, ∃ w : (Fin (2 * 2 + 1) → Fin 4 × Fin 4) → ℝ,
      H x u v = ∑ a, w a * C x a) :
    ∀ x, f x = f 0 + D 0 x := by
  sorry

/-- Kronecker delta with real values. -/
noncomputable def lovelockKd {ι : Type*} [DecidableEq ι] (x y : ι) : ℝ := if x = y then 1 else 0

/-- The step of Navarro–Navarro Lemma 1.9: if the coefficient `A a b j c d` of the
third derivative `g_{ab,cdj}` in the divergence pairs to zero with every third jet
`t` symmetric in `ab` and in `cdj`, and `A` is symmetric in `ab` and in `cd`, then
the cyclic sum over `(j c d)` vanishes (their eq. (4)). -/
theorem lovelock_cyclic_of_thirdJet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ι → ι → ι → ℝ)
    (hA1 : ∀ a b j c d, A a b j c d = A b a j c d)
    (hA2 : ∀ a b j c d, A a b j c d = A a b j d c)
    (hThird : ∀ t : ι → ι → ι → ι → ι → ℝ,
      (∀ a b j c d, t a b j c d = t b a j c d) →
      (∀ a b j c d, t a b j c d = t a b c j d) →
      (∀ a b j c d, t a b j c d = t a b j d c) →
      ∑ a, ∑ b, ∑ j, ∑ c, ∑ d, A a b j c d * t a b j c d = 0)
    (a b j c d : ι) : A a b j c d + A a b d j c + A a b c d j = 0 := by
  sorry

/-- The divergence identity `hDiv` from its third-jet form: for every array `x`
(fixing the free index `i = (x 0).1` and the other derivative variables), the
coefficients of `g_{ab,cdj}` in `∇_j T^{ij}`, i.e. the values with the pairs
`ij`, `ab`, `cd` of block `h0` replaced, pair to zero with every third jet
symmetric in `ab` and in `cdj`. -/
theorem lovelockBlock_div_of_thirdJet {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : (Fin (m * 2 + 1) → ι × ι) → ℝ)
    (hSwap : ∀ (x : Fin (m * 2 + 1) → ι × ι) (r : Fin (m * 2 + 1)),
      C (Function.update x r (x r).swap) = C x)
    (h0 : Fin m)
    (hThird : ∀ (x : Fin (m * 2 + 1) → ι × ι) (t : ι → ι → ι → ι → ι → ℝ),
      (∀ a b j c d, t a b j c d = t b a j c d) →
      (∀ a b j c d, t a b j c d = t a b c j d) →
      (∀ a b j c d, t a b j c d = t a b j d c) →
      ∑ a, ∑ b, ∑ j, ∑ c, ∑ d,
        C (Function.update (Function.update (Function.update x 0 ((x 0).1, j))
          (lovelockBlockSlot h0 0) (a, b)) (lovelockBlockSlot h0 1) (c, d)) * t a b j c d = 0) :
    LovelockPairCyclic C 0 (lovelockBlockSlot h0 1) := by
  sorry

/-- Dimension cutoff with the divergence identity in its third-jet form. -/
theorem lovelockBlock_dimension_cutoff_of_thirdJet {m n : ℕ} (hDim : n < m * 2 + 1)
    (C : (Fin (m * 2 + 1) → Fin n × Fin n) → ℝ)
    (hSwap : ∀ (x : Fin (m * 2 + 1) → Fin n × Fin n) (r : Fin (m * 2 + 1)),
      C (Function.update x r (x r).swap) = C x)
    (hBlock : ∀ (h l : Fin m) (x : Fin (m * 2 + 1) → Fin n × Fin n),
      C (x ∘ lovelockBlockSwap h l) = C x)
    (h0 : Fin m) (hNormal : LovelockPairCyclic C (lovelockBlockSlot h0 0) (lovelockBlockSlot h0 1))
    (hThird : ∀ (x : Fin (m * 2 + 1) → Fin n × Fin n) (t : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ),
      (∀ a b j c d, t a b j c d = t b a j c d) →
      (∀ a b j c d, t a b j c d = t a b c j d) →
      (∀ a b j c d, t a b j c d = t a b j d c) →
      ∑ a, ∑ b, ∑ j, ∑ c, ∑ d,
        C (Function.update (Function.update (Function.update x 0 ((x 0).1, j))
          (lovelockBlockSlot h0 0) (a, b)) (lovelockBlockSlot h0 1) (c, d)) * t a b j c d = 0)
    (x : Fin (m * 2 + 1) → Fin n × Fin n) : C x = 0 := by
  sorry

end Coelestis.GeneralRelativity
