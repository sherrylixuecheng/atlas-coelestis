import Coelestis.GeneralRelativity.LovelockNormalFiberAffine

/-!
# GR-15 · Repeated-index vanishing from pair symmetries and the cyclic identity

**Theory.** In Lovelock's classification of symmetric divergence-free natural
(0,2)-tensors, the derivative of order `m` of such a tensor with respect to the
second metric derivatives is a tensor with `2m+1` index pairs: the free pair
`ij` and one pair `ab` per derivative variable `g_{ab,cd}`. Navarro–Navarro,
*Lovelock's theorem revisited* (arXiv:1005.2386, Lemma 2.1), list its algebraic
symmetries: (1) symmetry in each pair, (2) symmetry under interchanging any two
pairs, (3) the cyclic sum over three consecutive indices vanishes. The proof of
their Lemma 2.2 then notes that a component with an index repeated three times
is zero, so the tensor vanishes once it has more than `2n` indices.

**This module.** Coefficients are functions `C : (Fin m → ι × ι) → ℝ` of an
array of `m` index pairs. From

* `hSwap`: symmetry within each pair (item 1),
* `hPerm`: invariance under every permutation of the pairs (item 2),
* `hCycle`: the cyclic identity `C(a b|c d) + C(a c|d b) + C(a d|b c) = 0`
  across one chosen pair of distinct pair positions (item 3),

we derive the cyclic identity across every pair of positions, the vanishing of
every component with an index occurring three times, and the dimension cutoff
`C = 0` whenever `n < m` for indices in `Fin n`. This removes the explicit
repeated-index hypothesis `hRepeat` from the coefficient cutoff (GR-43 style)
and from the four-dimensional normal-fiber affineness theorem (GR-54.1).

**Not covered.** The derivation of items (1)–(3) from naturality and the
divergence condition (Navarro–Navarro Lemma 1.9 and Lemma 2.1), the
representation of the Hessian by these coefficients, and the classification of
the surviving affine part.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- The index in slot `p = (r, e)` of an array of index pairs. -/
def lovelockPairSlot {m : ℕ} {ι : Type*} (x : Fin m → ι × ι) (p : Fin m × Fin 2) : ι :=
  if p.2 = 0 then (x p.1).1 else (x p.1).2

/-- The cyclic identity `C(a b|c d) + C(a c|d b) + C(a d|b c) = 0` across the
pair positions `r` and `s`, cycling the last index of pair `r` with pair `s`. -/
def LovelockPairCyclic {m : ℕ} {ι : Type*} (C : (Fin m → ι × ι) → ℝ) (r s : Fin m) : Prop :=
  ∀ x : Fin m → ι × ι,
    C x + C (Function.update (Function.update x r ((x r).1, (x s).1)) s ((x s).2, (x r).2)) +
      C (Function.update (Function.update x r ((x r).1, (x s).2)) s ((x r).2, (x s).1)) = 0

/-- Pair-permutation invariance transports one cyclic identity to every pair
of distinct positions. -/
theorem lovelockPair_cyclic_of_perm {m : ℕ} {ι : Type*} (C : (Fin m → ι × ι) → ℝ)
    (hPerm : ∀ (x : Fin m → ι × ι) (σ : Equiv.Perm (Fin m)), C (x ∘ σ) = C x)
    (i0 i1 : Fin m) (h01 : i0 ≠ i1) (hCycle : LovelockPairCyclic C i0 i1)
    (r s : Fin m) (hrs : r ≠ s) : LovelockPairCyclic C r s := by
  unfold LovelockPairCyclic at hCycle ⊢
  intro x
  let τ : Equiv.Perm (Fin m) := Equiv.swap r i0
  let ρ : Equiv.Perm (Fin m) := Equiv.swap (τ s) i1
  let π : Equiv.Perm (Fin m) := τ.trans ρ
  have hτr : τ r = i0 := Equiv.swap_apply_left r i0
  have hτs : i0 ≠ τ s := by
    intro h
    rw [← hτr] at h
    exact hrs (τ.injective h)
  have hr : π r = i0 := by
    change ρ (τ r) = i0
    rw [hτr]
    exact Equiv.swap_apply_of_ne_of_ne hτs h01
  have hs : π s = i1 := by
    change ρ (τ s) = i1
    exact Equiv.swap_apply_left _ _
  have e0 : (x ∘ π.symm) i0 = x r := by
    simp only [Function.comp_apply, ← hr, Equiv.symm_apply_apply]
  have e1 : (x ∘ π.symm) i1 = x s := by
    simp only [Function.comp_apply, ← hs, Equiv.symm_apply_apply]
  have c1 : ∀ p q : ι × ι,
      Function.update (Function.update x r p) s q ∘ π.symm =
        Function.update (Function.update (x ∘ π.symm) i0 p) i1 q := by
    intro p q
    rw [Function.update_comp_equiv, Function.update_comp_equiv, Equiv.symm_symm, hr, hs]
  have key := hCycle (x ∘ π.symm)
  rw [e0, e1, ← c1, ← c1, hPerm, hPerm, hPerm] at key
  exact key

/-- Within-pair symmetry moves a prescribed index into the second slot of a pair. -/
theorem lovelockPair_orient {m : ℕ} {ι : Type*} (C : (Fin m → ι × ι) → ℝ)
    (hSwap : ∀ (x : Fin m → ι × ι) (r : Fin m), C (Function.update x r (x r).swap) = C x)
    (x : Fin m → ι × ι) (r : Fin m) (v : ι) (hv : (x r).1 = v ∨ (x r).2 = v) :
    ∃ y : ι, C (Function.update x r (y, v)) = C x := by
  rcases hv with hv | hv
  · refine ⟨(x r).2, ?_⟩
    rw [← hv]
    exact hSwap x r
  · refine ⟨(x r).1, ?_⟩
    rw [← hv, Prod.mk.eta, Function.update_eq_self]

/-- A doubled pair `(v v)` and a second pair containing `v`: the three cyclic
terms coincide, so the component vanishes. -/
theorem lovelockPair_double_zero {m : ℕ} {ι : Type*} (C : (Fin m → ι × ι) → ℝ)
    (hCycle : ∀ r s : Fin m, r ≠ s → LovelockPairCyclic C r s)
    (x : Fin m → ι × ι) (r s : Fin m) (hrs : r ≠ s) (v y : ι)
    (hr : x r = (v, v)) (hs : x s = (y, v)) : C x = 0 := by
  have h := hCycle s r (Ne.symm hrs) x
  have hx : Function.update (Function.update x s (y, v)) r (v, v) = x := by
    rw [← hs, Function.update_eq_self, ← hr, Function.update_eq_self]
  rw [hs, hr] at h
  dsimp only at h
  rw [hx] at h
  linarith

/-- Three distinct pairs each containing `v` in their second slot. -/
theorem lovelockPair_three_zero {m : ℕ} {ι : Type*} (C : (Fin m → ι × ι) → ℝ)
    (hSwap : ∀ (x : Fin m → ι × ι) (r : Fin m), C (Function.update x r (x r).swap) = C x)
    (hCycle : ∀ r s : Fin m, r ≠ s → LovelockPairCyclic C r s)
    (x : Fin m → ι × ι) (r s t : Fin m) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (v a b c : ι) (hr : x r = (a, v)) (hs : x s = (b, v)) (ht : x t = (c, v)) :
    C x = 0 := by
  have h := hCycle r s hrs x
  rw [hr, hs] at h
  dsimp only at h
  have h2 : C (Function.update (Function.update x r (a, b)) s (v, v)) = 0 := by
    apply lovelockPair_double_zero C hCycle _ s t hst v c
    · simp
    · rw [Function.update_of_ne (Ne.symm hst), Function.update_of_ne (Ne.symm hrt), ht]
  have e1 : Function.update x r (a, v) = x := by
    rw [← hr, Function.update_eq_self]
  have h3 : C (Function.update (Function.update x r (a, v)) s (v, b)) = C x := by
    rw [e1]
    have hw := hSwap (Function.update x s (v, b)) s
    rw [Function.update_self, Function.update_idem] at hw
    change C (Function.update x s (b, v)) = _ at hw
    rw [← hs, Function.update_eq_self] at hw
    exact hw.symm
  rw [h2, h3] at h
  linarith

/-- The index carried by a slot lies in its pair. -/
theorem lovelockPairSlot_mem {m : ℕ} {ι : Type*} (x : Fin m → ι × ι) (p : Fin m × Fin 2)
    (v : ι) (hp : lovelockPairSlot x p = v) : (x p.1).1 = v ∨ (x p.1).2 = v := by
  unfold lovelockPairSlot at hp
  split_ifs at hp
  · exact Or.inl hp
  · exact Or.inr hp

/-- Repeated-index vanishing (the step in Navarro–Navarro, proof of Lemma 2.2):
from within-pair symmetry and the cyclic identity across every two pair
positions, any component in which an index occupies three distinct slots
vanishes. -/
theorem lovelockPair_repeat_zero {m : ℕ} {ι : Type*} (C : (Fin m → ι × ι) → ℝ)
    (hSwap : ∀ (x : Fin m → ι × ι) (r : Fin m), C (Function.update x r (x r).swap) = C x)
    (hCycle : ∀ r s : Fin m, r ≠ s → LovelockPairCyclic C r s)
    (x : Fin m → ι × ι) (p q t : Fin m × Fin 2) (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    (v : ι) (hp : lovelockPairSlot x p = v) (hq : lovelockPairSlot x q = v)
    (ht : lovelockPairSlot x t = v) : C x = 0 := by
  -- Two slots in one pair: that pair is `(v, v)`.
  have hDouble : ∀ p q : Fin m × Fin 2, p ≠ q → p.1 = q.1 →
      lovelockPairSlot x p = v → lovelockPairSlot x q = v → x p.1 = (v, v) := by
    rintro ⟨r, e⟩ ⟨r', e'⟩ hne hEq hp hq
    dsimp only at hEq
    subst hEq
    have he : e ≠ e' := fun h => hne (by rw [h])
    unfold lovelockPairSlot at hp hq
    dsimp only at hp hq ⊢
    fin_cases e <;> fin_cases e' <;> simp_all [Prod.ext_iff]
  -- A third distinct slot lies in another pair.
  have hThird : ∀ p q t : Fin m × Fin 2, p ≠ q → p.1 = q.1 → p ≠ t → q ≠ t → t.1 ≠ p.1 := by
    rintro ⟨r, e⟩ ⟨r', e'⟩ ⟨r'', e''⟩ hne hEq hpt hqt h
    dsimp only at hEq h
    subst hEq h
    fin_cases e <;> fin_cases e' <;> fin_cases e'' <;> simp_all
  have hPair : ∀ r s : Fin m, r ≠ s → x r = (v, v) → ((x s).1 = v ∨ (x s).2 = v) → C x = 0 := by
    intro r s hrs hr hs
    obtain ⟨y, hy⟩ := lovelockPair_orient C hSwap x s v hs
    rw [← hy]
    apply lovelockPair_double_zero C hCycle _ r s hrs v y
    · rw [Function.update_of_ne hrs, hr]
    · exact Function.update_self s (y, v) x
  by_cases hpq1 : p.1 = q.1
  · exact hPair p.1 t.1 (Ne.symm (hThird p q t hpq hpq1 hpt hqt)) (hDouble p q hpq hpq1 hp hq)
      (lovelockPairSlot_mem x t v ht)
  by_cases hpt1 : p.1 = t.1
  · exact hPair p.1 q.1 hpq1 (hDouble p t hpt hpt1 hp ht) (lovelockPairSlot_mem x q v hq)
  by_cases hqt1 : q.1 = t.1
  · exact hPair q.1 p.1 (Ne.symm hpq1) (hDouble q t hqt hqt1 hq ht)
      (lovelockPairSlot_mem x p v hp)
  set r := p.1
  set s := q.1
  set u := t.1
  obtain ⟨a, ha⟩ := lovelockPair_orient C hSwap x r v (lovelockPairSlot_mem x p v hp)
  obtain ⟨b, hb⟩ := lovelockPair_orient C hSwap (Function.update x r (a, v)) s v (by
    rw [Function.update_of_ne (Ne.symm hpq1)]
    exact lovelockPairSlot_mem x q v hq)
  obtain ⟨c, hc⟩ := lovelockPair_orient C hSwap
    (Function.update (Function.update x r (a, v)) s (b, v)) u v (by
    rw [Function.update_of_ne (Ne.symm hqt1), Function.update_of_ne (Ne.symm hpt1)]
    exact lovelockPairSlot_mem x t v ht)
  rw [← ha, ← hb, ← hc]
  apply lovelockPair_three_zero C hSwap hCycle _ r s u hpq1 hpt1 hqt1 v a b c
  · rw [Function.update_of_ne hpt1, Function.update_of_ne hpq1, Function.update_self]
  · rw [Function.update_of_ne hqt1, Function.update_self]
  · rw [Function.update_self]

/-- Dimension cutoff: with within-pair symmetry, pair-permutation invariance and
one cyclic identity, a coefficient with more pairs than coordinates vanishes.
For the order-`k` Lovelock coefficient, `m = 2k+1`. -/
theorem lovelockPair_dimension_cutoff {m n : ℕ} (hDim : n < m)
    (C : (Fin m → Fin n × Fin n) → ℝ)
    (hSwap : ∀ (x : Fin m → Fin n × Fin n) (r : Fin m),
      C (Function.update x r (x r).swap) = C x)
    (hPerm : ∀ (x : Fin m → Fin n × Fin n) (σ : Equiv.Perm (Fin m)), C (x ∘ σ) = C x)
    (i0 i1 : Fin m) (h01 : i0 ≠ i1) (hCycle : LovelockPairCyclic C i0 i1)
    (x : Fin m → Fin n × Fin n) : C x = 0 := by
  let e : Fin m × Fin 2 ≃ Fin (m * 2) := finProdFinEquiv
  obtain ⟨i, j, k, hij, hik, hjk, h1, h2⟩ :=
    lovelock_three_slots_of_dimension (m := m * 2) (n := n) (by omega)
      (fun i => lovelockPairSlot x (e.symm i))
  exact lovelockPair_repeat_zero C hSwap
    (lovelockPair_cyclic_of_perm C hPerm i0 i1 h01 hCycle) x (e.symm i) (e.symm j) (e.symm k)
    (e.symm.injective.ne hij) (e.symm.injective.ne hik) (e.symm.injective.ne hjk)
    (lovelockPairSlot x (e.symm i)) rfl h1.symm h2.symm

/-- GR-54.1 without its repeated-index hypothesis: if the Hessian of `f` is
assembled from five-pair coefficients in four coordinates that satisfy the
pair symmetries and one cyclic identity, `f` is affine. -/
theorem lovelock_normal_fiber_affine_of_pair_symmetries {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (H : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hD : ∀ x, HasFDerivAt f (D x) x)
    (hH : ∀ x, HasFDerivAt D (H x) x)
    (C : E → (Fin 5 → Fin 4 × Fin 4) → ℝ)
    (hSwap : ∀ x (a : Fin 5 → Fin 4 × Fin 4) (r : Fin 5),
      C x (Function.update a r (a r).swap) = C x a)
    (hPerm : ∀ x (a : Fin 5 → Fin 4 × Fin 4) (σ : Equiv.Perm (Fin 5)), C x (a ∘ σ) = C x a)
    (hCycle : ∀ x, LovelockPairCyclic (C x) 0 1)
    (hCoordinates : ∀ x u v, ∃ w : (Fin 5 → Fin 4 × Fin 4) → ℝ,
      H x u v = ∑ a, w a * C x a) :
    ∀ x, f x = f 0 + D 0 x := by
  have hHzero : ∀ x u v, H x u v = 0 := by
    intro x u v
    obtain ⟨w, hw⟩ := hCoordinates x u v
    have hC (a : Fin 5 → Fin 4 × Fin 4) : C x a = 0 :=
      lovelockPair_dimension_cutoff (by decide) (C x) (hSwap x) (hPerm x) 0 1 (by decide)
        (hCycle x) a
    simpa only [hC, mul_zero, Finset.sum_const_zero] using hw
  -- The integration step is GR-54.1 with the identically zero coefficient array.
  exact lovelock_normal_fiber_affine f D H hD hH (fun _ _ => 0)
    (fun _ _ _ _ _ _ _ _ _ _ => rfl) (fun x u v => ⟨fun _ => 0, by simp [hHzero x u v]⟩)

end Coelestis.GeneralRelativity
