import Coelestis.GeneralRelativity.LovelockPairCyclicVanishing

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

theorem lovelockBlockSlot_ne_zero {m : ℕ} (h : Fin m) (e : Fin 2) :
    lovelockBlockSlot h e ≠ 0 :=
  Fin.succ_ne_zero _

theorem lovelockBlockSlot_ne {m : ℕ} (h l : Fin m) (e e' : Fin 2) (he : e ≠ e') :
    lovelockBlockSlot h e ≠ lovelockBlockSlot l e' := by
  intro H
  have := finProdFinEquiv.injective (Fin.succ_injective _ H)
  exact he (Prod.ext_iff.mp this).2

theorem lovelockBlockSlot_surj {m : ℕ} (p : Fin (m * 2 + 1)) (hp : p ≠ 0) :
    ∃ h e, p = lovelockBlockSlot h e := by
  obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.mpr hp
  refine ⟨(finProdFinEquiv.symm q).1, (finProdFinEquiv.symm q).2, ?_⟩
  rw [lovelockBlockSlot, Prod.mk.eta, Equiv.apply_symm_apply]

theorem lovelockBlockSwap_zero {m : ℕ} (h l : Fin m) : lovelockBlockSwap h l 0 = 0 := by
  rw [lovelockBlockSwap, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (lovelockBlockSlot_ne_zero h 1).symm
      (lovelockBlockSlot_ne_zero l 1).symm,
    Equiv.swap_apply_of_ne_of_ne (lovelockBlockSlot_ne_zero h 0).symm
      (lovelockBlockSlot_ne_zero l 0).symm]

theorem lovelockBlockSwap_slot {m : ℕ} (h l : Fin m) (e : Fin 2) :
    lovelockBlockSwap h l (lovelockBlockSlot h e) = lovelockBlockSlot l e := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have he : e = 0 ∨ e = 1 := by fin_cases e <;> simp
  rcases he with rfl | rfl
  · rw [lovelockBlockSwap, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (lovelockBlockSlot_ne h h 0 1 h01)
        (lovelockBlockSlot_ne h l 0 1 h01),
      Equiv.swap_apply_left]
  · rw [lovelockBlockSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (lovelockBlockSlot_ne l h 1 0 h01.symm)
        (lovelockBlockSlot_ne l l 1 0 h01.symm)]

/-- Four-index form: symmetry inside two pairs and the cyclic identity
`F(ab|cd) + F(ac|db) + F(ad|bc) = 0` force pair interchange. -/
theorem lovelock_four_exchange {ι : Type*} (F : ι × ι → ι × ι → ℝ)
    (hS1 : ∀ a b q, F (a, b) q = F (b, a) q) (hS2 : ∀ p c d, F p (c, d) = F p (d, c))
    (hR : ∀ a b c d, F (a, b) (c, d) + F (a, c) (d, b) + F (a, d) (b, c) = 0)
    (a b c d : ι) : F (c, d) (a, b) = F (a, b) (c, d) := by
  have e1 := hR a b c d
  have e2 := hR c a b d
  have e3 := hR d a b c
  have e4 := hR b a c d
  have s1 := hS2 (a, c) d b
  have s2 := hS1 c a (b, d)
  have s3 := hS1 d a (b, c)
  have s4 := hS1 c b (d, a)
  have s5 := hS2 (b, c) d a
  have s6 := hS1 d b (c, a)
  have s7 := hS2 (b, d) c a
  have s8 := hS1 d c (a, b)
  have s9 := hS1 b a (c, d)
  linarith

theorem lovelockPair_update_update {m : ℕ} {ι : Type*} (x : Fin m → ι × ι) (r s : Fin m)
    (hrs : r ≠ s) (p q p' q' : ι × ι) :
    Function.update (Function.update (Function.update (Function.update x r p) s q) r p') s q' =
      Function.update (Function.update x r p') s q' := by
  rw [Function.update_comm (Ne.symm hrs), Function.update_idem, Function.update_idem]

/-- Symmetry inside each pair and the cyclic identity across positions `r`, `s`
give invariance under interchanging the pairs at `r` and `s`. -/
theorem lovelockPair_exchange {m : ℕ} {ι : Type*} (C : (Fin m → ι × ι) → ℝ)
    (hSwap : ∀ (x : Fin m → ι × ι) (r : Fin m), C (Function.update x r (x r).swap) = C x)
    (r s : Fin m) (hrs : r ≠ s) (hCyc : LovelockPairCyclic C r s)
    (x : Fin m → ι × ι) : C (x ∘ Equiv.swap r s) = C x := by
  let F : ι × ι → ι × ι → ℝ := fun p q =>
    C (Function.update (Function.update x r p) s q)
  have hS1 : ∀ a b q, F (a, b) q = F (b, a) q := by
    intro a b q
    have hw := hSwap (Function.update (Function.update x r (b, a)) s q) r
    rw [Function.update_of_ne hrs, Function.update_self, Function.update_comm (Ne.symm hrs),
      Function.update_idem] at hw
    exact hw
  have hS2 : ∀ p c d, F p (c, d) = F p (d, c) := by
    intro p c d
    have hw := hSwap (Function.update (Function.update x r p) s (d, c)) s
    rw [Function.update_self, Function.update_idem] at hw
    exact hw
  have hR : ∀ a b c d, F (a, b) (c, d) + F (a, c) (d, b) + F (a, d) (b, c) = 0 := by
    intro a b c d
    have hw := hCyc (Function.update (Function.update x r (a, b)) s (c, d))
    simp only [Function.update_self, Function.update_of_ne hrs,
      lovelockPair_update_update x r s hrs] at hw
    exact hw
  have hx : Function.update (Function.update x r (x r)) s (x s) = x := by
    rw [Function.update_eq_self, Function.update_eq_self]
  have hxσ : x ∘ Equiv.swap r s = Function.update (Function.update x r (x s)) s (x r) := by
    funext i
    simp only [Function.comp_apply, Function.update_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have key := lovelock_four_exchange F hS1 hS2 hR (x r).1 (x r).2 (x s).1 (x s).2
  simp only [F, Prod.mk.eta] at key
  rw [hxσ, key, hx]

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
  have hMul : ∀ σ τ : Equiv.Perm (Fin (m * 2 + 1)), (∀ x, C (x ∘ σ) = C x) →
      (∀ x, C (x ∘ τ) = C x) → ∀ x, C (x ∘ ⇑(σ * τ)) = C x := by
    intro σ τ hσ hτ x
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hτ, hσ]
  have hInv : ∀ σ : Equiv.Perm (Fin (m * 2 + 1)), (∀ x, C (x ∘ σ) = C x) →
      ∀ x, C (x ∘ ⇑σ⁻¹) = C x := by
    intro σ hσ x
    have hx : (x ∘ ⇑σ⁻¹) ∘ ⇑σ = x := by
      funext i
      simp
    conv_rhs => rw [← hx]
    exact (hσ _).symm
  have hConj : ∀ (ρ : Equiv.Perm (Fin (m * 2 + 1))) (a b : Fin (m * 2 + 1)),
      (∀ x, C (x ∘ ρ) = C x) → (∀ x, C (x ∘ Equiv.swap a b) = C x) →
      ∀ x, C (x ∘ Equiv.swap (ρ a) (ρ b)) = C x := by
    intro ρ a b hρ hab
    rw [Equiv.swap_apply_apply]
    exact hMul _ _ (hMul _ _ hρ hab) (hInv _ hρ)
  set s0 := lovelockBlockSlot h0 0
  set s1 := lovelockBlockSlot h0 1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hA : ∀ x, C (x ∘ Equiv.swap 0 s1) = C x :=
    lovelockPair_exchange C hSwap 0 s1 (lovelockBlockSlot_ne_zero h0 1).symm hDiv
  have hB : ∀ x, C (x ∘ Equiv.swap s0 s1) = C x :=
    lovelockPair_exchange C hSwap s0 s1 (lovelockBlockSlot_ne h0 h0 0 1 h01) hNormal
  have hC : ∀ x, C (x ∘ Equiv.swap 0 s0) = C x := by
    have := hConj (Equiv.swap s0 s1) 0 s1 hB hA
    rwa [Equiv.swap_apply_of_ne_of_ne (lovelockBlockSlot_ne_zero h0 0).symm
      (lovelockBlockSlot_ne_zero h0 1).symm, Equiv.swap_apply_right] at this
  have hZero : ∀ p : Fin (m * 2 + 1), p ≠ 0 → ∀ x, C (x ∘ Equiv.swap 0 p) = C x := by
    intro p hp
    obtain ⟨l, e, rfl⟩ := lovelockBlockSlot_surj p hp
    have hE : ∀ x, C (x ∘ Equiv.swap 0 (lovelockBlockSlot h0 e)) = C x := by
      have he : e = 0 ∨ e = 1 := by fin_cases e <;> simp
      rcases he with rfl | rfl
      · exact hC
      · exact hA
    have := hConj (lovelockBlockSwap h0 l) 0 (lovelockBlockSlot h0 e) (hBlock h0 l) hE
    rwa [lovelockBlockSwap_zero, lovelockBlockSwap_slot] at this
  have hAll : ∀ p q : Fin (m * 2 + 1), p ≠ q → ∀ x, C (x ∘ Equiv.swap p q) = C x := by
    intro p q hpq
    by_cases hp : p = 0
    · subst hp
      exact hZero q (Ne.symm hpq)
    by_cases hq : q = 0
    · subst hq
      rw [Equiv.swap_comm]
      exact hZero p hp
    have := hConj (Equiv.swap 0 p) 0 q (hZero p hp) (hZero q hq)
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hq (Ne.symm hpq)] at this
  revert x
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro x; rfl
  | swap_mul f p q hpq hf => exact hMul _ _ (hAll p q hpq) hf

/-- The cyclic identity across every two pair positions (Lemma 2.1 item 3). -/
theorem lovelockBlock_cyclic {m : ℕ} {ι : Type*} (C : (Fin (m * 2 + 1) → ι × ι) → ℝ)
    (hSwap : ∀ (x : Fin (m * 2 + 1) → ι × ι) (r : Fin (m * 2 + 1)),
      C (Function.update x r (x r).swap) = C x)
    (hBlock : ∀ (h l : Fin m) (x : Fin (m * 2 + 1) → ι × ι),
      C (x ∘ lovelockBlockSwap h l) = C x)
    (h0 : Fin m) (hNormal : LovelockPairCyclic C (lovelockBlockSlot h0 0) (lovelockBlockSlot h0 1))
    (hDiv : LovelockPairCyclic C 0 (lovelockBlockSlot h0 1))
    (r s : Fin (m * 2 + 1)) (hrs : r ≠ s) : LovelockPairCyclic C r s :=
  lovelockPair_cyclic_of_perm C (lovelockBlock_perm C hSwap hBlock h0 hNormal hDiv) 0
    (lovelockBlockSlot h0 1) (lovelockBlockSlot_ne_zero h0 1).symm hDiv r s hrs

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
    (x : Fin (m * 2 + 1) → Fin n × Fin n) : C x = 0 :=
  lovelockPair_dimension_cutoff hDim C hSwap (lovelockBlock_perm C hSwap hBlock h0 hNormal hDiv)
    0 (lovelockBlockSlot h0 1) (lovelockBlockSlot_ne_zero h0 1).symm hDiv x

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
  have hHzero : ∀ x u v, H x u v = 0 := by
    intro x u v
    obtain ⟨w, hw⟩ := hCoordinates x u v
    have hC (a : Fin (2 * 2 + 1) → Fin 4 × Fin 4) : C x a = 0 :=
      lovelockBlock_dimension_cutoff (by decide) (C x) (hSwap x) (hBlock x) 0 (hNormal x)
        (hDiv x) a
    simpa only [hC, mul_zero, Finset.sum_const_zero] using hw
  exact lovelock_normal_fiber_affine f D H hD hH (fun _ _ => 0)
    (fun _ _ _ _ _ _ _ _ _ _ => rfl) (fun x u v => ⟨fun _ => 0, by simp [hHzero x u v]⟩)

/-- Kronecker delta with real values. -/
noncomputable def lovelockKd {ι : Type*} [DecidableEq ι] (x y : ι) : ℝ := if x = y then 1 else 0

theorem lovelock_sum5_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ι → ι → ι → ℝ) (a' b' j' c' d' : ι) :
    ∑ a, ∑ b, ∑ j, ∑ c, ∑ d, A a b j c d *
      (lovelockKd a a' * lovelockKd b b' *
        (lovelockKd j j' * lovelockKd c c' * lovelockKd d d')) = A a' b' j' c' d' := by
  rw [Fintype.sum_eq_single a' (fun a ha => by simp [lovelockKd, ha])]
  rw [Fintype.sum_eq_single b' (fun b hb => by simp [lovelockKd, hb])]
  rw [Fintype.sum_eq_single j' (fun j hj => by simp [lovelockKd, hj])]
  rw [Fintype.sum_eq_single c' (fun c hc => by simp [lovelockKd, hc])]
  rw [Fintype.sum_eq_single d' (fun d hd => by simp [lovelockKd, hd])]
  simp [lovelockKd]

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
  let δ := @lovelockKd ι _
  let t : ι → ι → ι → ι → ι → ℝ := fun a' b' j' c' d' =>
    (δ a' a * δ b' b + δ a' b * δ b' a) *
      (δ j' j * δ c' c * δ d' d + δ j' j * δ c' d * δ d' c +
        δ j' c * δ c' j * δ d' d + δ j' c * δ c' d * δ d' j +
        δ j' d * δ c' j * δ d' c + δ j' d * δ c' c * δ d' j)
  have h := hThird t (fun _ _ _ _ _ => by simp only [t]; ring)
    (fun _ _ _ _ _ => by simp only [t]; ring) (fun _ _ _ _ _ => by simp only [t]; ring)
  simp only [t, δ, mul_add, add_mul, Finset.sum_add_distrib] at h
  simp only [lovelock_sum5_single] at h
  have e1 := hA1 a b j c d
  have e2 := hA1 a b j d c
  have e3 := hA1 a b c j d
  have e4 := hA1 a b c d j
  have e5 := hA1 a b d j c
  have e6 := hA1 a b d c j
  have f1 := hA2 a b j c d
  have f2 := hA2 a b c j d
  have f3 := hA2 a b d j c
  linarith

/-- Position form of the divergence identity from its third-jet form, for pair
positions `p` (free pair), `s0`, `s1` (the pairs `ab`, `cd`). -/
theorem lovelockPair_div_of_thirdJet {M : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : (Fin M → ι × ι) → ℝ)
    (hSwap : ∀ (x : Fin M → ι × ι) (r : Fin M), C (Function.update x r (x r).swap) = C x)
    (p s0 s1 : Fin M) (n0 : p ≠ s0) (n01 : s0 ≠ s1)
    (hThird : ∀ (x : Fin M → ι × ι) (t : ι → ι → ι → ι → ι → ℝ),
      (∀ a b j c d, t a b j c d = t b a j c d) →
      (∀ a b j c d, t a b j c d = t a b c j d) →
      (∀ a b j c d, t a b j c d = t a b j d c) →
      ∑ a, ∑ b, ∑ j, ∑ c, ∑ d,
        C (Function.update (Function.update (Function.update x p ((x p).1, j)) s0 (a, b))
          s1 (c, d)) * t a b j c d = 0) :
    LovelockPairCyclic C p s1 := by
  intro x
  have hA1 : ∀ a b j c d,
      C (Function.update (Function.update (Function.update x p ((x p).1, j)) s0 (a, b))
        s1 (c, d)) =
      C (Function.update (Function.update (Function.update x p ((x p).1, j)) s0 (b, a))
        s1 (c, d)) := by
    intro a b j c d
    have hw := hSwap (Function.update (Function.update (Function.update x p ((x p).1, j))
      s0 (b, a)) s1 (c, d)) s0
    rw [Function.update_of_ne n01, Function.update_self, Function.update_comm (Ne.symm n01),
      Function.update_idem] at hw
    exact hw
  have hA2 : ∀ a b j c d,
      C (Function.update (Function.update (Function.update x p ((x p).1, j)) s0 (a, b))
        s1 (c, d)) =
      C (Function.update (Function.update (Function.update x p ((x p).1, j)) s0 (a, b))
        s1 (d, c)) := by
    intro a b j c d
    have hw := hSwap (Function.update (Function.update (Function.update x p ((x p).1, j))
      s0 (a, b)) s1 (d, c)) s1
    rw [Function.update_self, Function.update_idem] at hw
    exact hw
  have key := lovelock_cyclic_of_thirdJet _ hA1 hA2 (hThird x)
    (x s0).1 (x s0).2 (x p).2 (x s1).1 (x s1).2
  have hmid : ∀ v : ι × ι,
      Function.update (Function.update x p v) s0 (x s0) = Function.update x p v := by
    intro v
    rw [Function.update_comm n0, Function.update_eq_self]
  simp only [hmid, Prod.mk.eta, Function.update_eq_self] at key
  linarith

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
    LovelockPairCyclic C 0 (lovelockBlockSlot h0 1) :=
  lovelockPair_div_of_thirdJet C hSwap 0 (lovelockBlockSlot h0 0) (lovelockBlockSlot h0 1)
    (lovelockBlockSlot_ne_zero h0 0).symm (lovelockBlockSlot_ne h0 h0 0 1 (by decide)) hThird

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
    (x : Fin (m * 2 + 1) → Fin n × Fin n) : C x = 0 :=
  lovelockBlock_dimension_cutoff hDim C hSwap hBlock h0 hNormal
    (lovelockBlock_div_of_thirdJet C hSwap h0 hThird) x

end Coelestis.GeneralRelativity
