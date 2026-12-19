import Mathlib
import Coelestis.CriticalPhenomena.SimonLiebDecay

/-!
# CP-21 · Restricted-volume Simon–Lieb bound at a vertex separator

Zero field, finite Ising spins, nonnegative bond strengths including β.
I consists of internal bonds of S. O contains the remaining bonds, which
can meet S only at B. The restricted copy has the same vertex set, so
its free exterior spins cancel from its normalized correlation.

Write τ = σ η in the duplicate ensemble. An internal pair contributes
1 + [ηᵢ = ηⱼ] (exp(2Jᵢⱼ σᵢσⱼ) − 1). For a fixed set of activated
pairs, the σ sum with the two sources is nonnegative by character
expansion. It vanishes by a component flip unless the source component
meets B. In that case at least one boundary η correlation is one,
and the other unnormalized η correlations are nonnegative.
-/

set_option autoImplicit false
noncomputable section
namespace Coelestis.CriticalPhenomena.SimonCut
open scoped BigOperators
variable {n : ℕ}
private abbrev Spin (n : ℕ) := Fin n → Bool
private abbrev Bond (n : ℕ) := Fin n × Fin n

private def twist (u : Spin n) : Spin n ≃ Spin n where
  toFun s i := xor (u i) (!s i)
  invFun s i := xor (u i) (!s i)
  left_inv s := by funext i; dsimp; cases u i <;> cases s i <;> rfl
  right_inv s := by funext i; dsimp; cases u i <;> cases s i <;> rfl

/-- Product of two ±1 spins. -/
def pair (e : Fin n × Fin n) (s : Fin n → Bool) : ℝ :=
  if s e.1 = s e.2 then 1 else -1

/-- Zero-field Boltzmann weight on a set of bonds. -/
def weight (J : Fin n × Fin n → ℝ) (E : Finset (Fin n × Fin n)) (s : Fin n → Bool) : ℝ :=
  ∏ e ∈ E, Real.exp (J e * pair e s)

/-- Free-boundary two-point function. -/
def corr (J : Fin n × Fin n → ℝ) (E : Finset (Fin n × Fin n)) (x y : Fin n) : ℝ :=
  (∑ s, pair (x,y) s * weight J E s) / ∑ s, weight J E s

private theorem pair_twist (e : Bond n) (u s : Spin n) :
    pair e (twist u s) = pair e u * pair e s := by
  unfold pair
  change (if xor (u e.1) (!s e.1) = xor (u e.2) (!s e.2) then (1:ℝ) else -1) = _
  cases u e.1 <;> cases u e.2 <;> cases s e.1 <;> cases s e.2 <;> norm_num

private theorem cancel (f : Spin n → ℝ) (u : Spin n)
    (h : ∀ s, f (twist u s) = -f s) : ∑ s, f s = 0 := by
  have he := (twist u).sum_comp f
  simp only [h, Finset.sum_neg_distrib] at he
  linarith

private def character (f : Spin n → ℝ) : Prop :=
  (∀ u s, f (twist u s) = f u * f s) ∧ ∀ s, f s = 1 ∨ f s = -1

private theorem pair_char (e : Bond n) : character (pair e) := by
  refine ⟨pair_twist e, fun s => ?_⟩
  unfold pair
  split <;> simp

private theorem char_mul {f g : Spin n → ℝ} (hf : character f) (hg : character g) :
    character (fun s => f s * g s) := by
  constructor
  · intro u s
    change f (twist u s) * g (twist u s) = (f u * g u) * (f s * g s)
    rw [hf.1, hg.1]
    ring
  · intro s
    rcases hf.2 s with h|h <;> rcases hg.2 s with k|k <;> simp [h,k]

private def positive (w : Spin n → ℝ) : Prop :=
  ∀ f, character f → 0 ≤ ∑ s, f s * w s

private theorem base_pos : positive (fun _ : Spin n => 1) := by
  intro f hf
  simp only [mul_one]
  by_cases h : ∃ u, f u = -1
  · obtain ⟨u,hu⟩ := h
    exact (cancel f u (fun s => by rw [hf.1,hu,neg_one_mul])).ge
  · refine Finset.sum_nonneg fun s _ => ?_
    rw [(hf.2 s).resolve_right (fun he => h ⟨s,he⟩)]
    exact zero_le_one

private theorem add_bond {w : Spin n → ℝ} (hw : positive w) (e : Bond n)
    (k c : ℝ) (hk : 0 ≤ k) (hc : c ≤ 1) :
    positive (fun s => (Real.exp (k * pair e s) - c) * w s) := by
  intro f hf
  have h : ∀ s, f s * ((Real.exp (k * pair e s) - c) * w s) =
      (Real.cosh k - c) * (f s * w s) + Real.sinh k * (f s * pair e s * w s) := by
    intro s
    rcases (pair_char e).2 s with hs|hs <;>
      rw [hs, Real.cosh_eq, Real.sinh_eq] <;> simp only [mul_one, mul_neg_one] <;> ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hc.trans (Real.one_le_cosh k))) (hw f hf))
    (mul_nonneg (Real.sinh_nonneg_iff.mpr hk) (hw _ (char_mul hf (pair_char e))))

private def active (J : Bond n → ℝ) (A : Finset (Bond n)) (s : Spin n) : ℝ :=
  ∏ e ∈ A, (Real.exp (2 * J e * pair e s) - 1)

private theorem source_pos (J : Bond n → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (O A : Finset (Bond n)) (x y : Fin n) :
    0 ≤ ∑ s, pair (x,y) s * (active J A s * weight J O s) := by
  have hw : positive (fun s => weight J O s) := by
    induction O using Finset.induction_on with
    | empty => simpa [weight] using (base_pos (n := n))
    | @insert e E he ih =>
      simpa [weight, Finset.prod_insert he] using add_bond ih e (J e) 0 (hJ e) zero_le_one
  suffices positive (fun s => active J A s * weight J O s) from this _ (pair_char _)
  induction A using Finset.induction_on with
  | empty => simpa [active] using hw
  | @insert e E he ih =>
    simpa [active, Finset.prod_insert he, mul_assoc] using
      add_bond ih e (2 * J e) 1 (mul_nonneg (by norm_num) (hJ e)) le_rfl

private def tied (A : Finset (Bond n)) (u : Spin n) : Prop :=
  ∀ e ∈ A, u e.1 = u e.2

open scoped Classical in
private def mask (A : Finset (Bond n)) (u : Spin n) : ℝ := if tied A u then 1 else 0

private theorem mask_twist (A : Finset (Bond n)) {u : Spin n} (hu : tied A u)
    (v : Spin n) : mask A (twist u v) = mask A v := by
  have hi : tied A (twist u v) ↔ tied A v := by
    unfold tied
    refine forall_congr' fun e => forall_congr' fun he => ?_
    change xor (u e.1) (!v e.1) = xor (u e.2) (!v e.2) ↔ _
    rw [hu e he]
    cases u e.2 <;> cases v e.1 <;> cases v e.2 <;> decide
  by_cases hv : tied A v
  · simp only [mask, if_pos (hi.mpr hv), if_pos hv]
  · simp only [mask, if_neg (fun h => hv (hi.mp h)), if_neg hv]

private def linked (A : Finset (Bond n)) (x z : Fin n) : Prop :=
  ∀ u, tied A u → u x = u z

open scoped Classical

private theorem masked_pair (A : Finset (Bond n)) (x z : Fin n) :
    (∑ u, pair (x,z) u * mask A u) =
      if linked A x z then ∑ u, mask A u else 0 := by
  classical
  split
  next h =>
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : tied A u
    · simp [pair, h u hu]
    · simp [mask, hu]
  next h =>
    unfold linked at h
    push Not at h
    obtain ⟨u,hu,hxz⟩ := h
    apply cancel _ u
    intro v
    rw [pair_twist, mask_twist A hu, show pair (x,z) u = -1 by simp [pair,hxz]]
    ring

private theorem cut_term (J : Bond n → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (O A : Finset (Bond n)) (x y : Fin n) (S B : Finset (Fin n))
    (hx : x ∈ S) (hy : y ∉ S)
    (hi : ∀ e ∈ A, e.1 ∈ S ∧ e.2 ∈ S)
    (ho : ∀ e ∈ O, (e.1 ∈ S → e.1 ∈ B) ∧ (e.2 ∈ S → e.2 ∈ B)) :
    0 ≤ (∑ s, pair (x,y) s * (active J A s * weight J O s)) *
      (∑ u, ((∑ z ∈ B, pair (x,z) u) - 1) * mask A u) := by
  by_cases hit : ∃ z ∈ B, linked A x z
  · apply mul_nonneg (source_pos J hJ O A x y)
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm, sub_nonneg]
    obtain ⟨z,hz,hlink⟩ := hit
    have hm : 0 ≤ ∑ u, mask A u := Finset.sum_nonneg fun u _ => by
      unfold mask
      split <;> norm_num
    calc
      _ = ∑ u, pair (x,z) u * mask A u := by rw [masked_pair, if_pos hlink]
      _ ≤ _ := Finset.single_le_sum (f := fun b => ∑ u, pair (x,b) u * mask A u)
        (fun b _ => by rw [masked_pair]; split <;> first | exact hm | exact le_rfl) hz
  · let v : Spin n := fun i => decide (linked A x i)
    have out : ∀ i, linked A x i → i ∈ S := by
      intro i hi'
      have h := hi' (fun j => decide (j ∈ S)) (fun e he => by
        simp [(hi e he).1, (hi e he).2])
      simpa [hx] using h.symm
    have ho' : ∀ e ∈ O, pair e v = 1 := by
      intro e he
      have hl : ¬ linked A x e.1 := fun h => hit ⟨_,(ho e he).1 (out _ h),h⟩
      have hr : ¬ linked A x e.2 := fun h => hit ⟨_,(ho e he).2 (out _ h),h⟩
      simp [pair,v,hl,hr]
    have ha' : ∀ e ∈ A, pair e v = 1 := by
      intro e he
      have heq : linked A x e.1 ↔ linked A x e.2 :=
        ⟨fun h u hu => (h u hu).trans (hu e he),
         fun h u hu => (h u hu).trans (hu e he).symm⟩
      simp [pair,v,heq]
    have hxy : pair (x,y) v = -1 := by
      have hxx : linked A x x := fun _ _ => rfl
      have hny : ¬ linked A x y := fun h => hy (out _ h)
      simp [pair,v,hxx,hny]
    have hz : (∑ s, pair (x,y) s * (active J A s * weight J O s)) = 0 := by
      apply cancel _ v
      intro s
      have ha : active J A (twist v s) = active J A s := by
        refine Finset.prod_congr rfl fun e he => ?_
        rw [pair_twist,ha' e he,one_mul]
      have hw : weight J O (twist v s) = weight J O s := by
        refine Finset.prod_congr rfl fun e he => ?_
        rw [pair_twist,ho' e he,one_mul]
      rw [ha,hw,pair_twist,hxy,neg_one_mul,neg_mul]
    rw [hz,zero_mul]

private theorem expand (J : Bond n → ℝ) (I : Finset (Bond n)) (s u : Spin n) :
    weight J I s * weight J I (twist s u) =
      ∑ A ∈ I.powerset, active J A s * mask A u := by
  let f := fun e : Bond n => if u e.1 = u e.2 then
    Real.exp (2 * J e * pair e s) - 1 else 0
  have he : ∀ e : Bond n, Real.exp (J e * pair e s) *
      Real.exp (J e * pair e (twist s u)) = 1 + f e := by
    intro e
    rw [pair_twist, ← Real.exp_add]
    by_cases h : u e.1 = u e.2
    · rw [show pair e u = 1 by simp [pair,h], mul_one,
          show J e * pair e s + J e * pair e s = 2 * J e * pair e s by ring]
      simp [f,h]
    · rw [show pair e u = -1 by simp [pair,h], mul_neg_one, mul_neg,
          add_neg_cancel, Real.exp_zero]
      simp [f,h]
  unfold weight
  rw [← Finset.prod_mul_distrib]
  simp_rw [he]
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : tied A u
  · rw [mask,if_pos h,mul_one]
    exact Finset.prod_congr rfl fun e he' => if_pos (h e he')
  · rw [mask,if_neg h,mul_zero]
    unfold tied at h
    push Not at h
    obtain ⟨e,he',hne⟩ := h
    exact Finset.prod_eq_zero he' (if_neg hne)

private theorem replicate (J : Bond n → ℝ) (I O : Finset (Bond n))
    (hd : Disjoint I O) (x y : Fin n) (B : Finset (Fin n)) :
    (∑ z ∈ B, (∑ t, pair (x,z) t * weight J I t) *
      ∑ s, pair (z,y) s * weight J (I ∪ O) s) -
      (∑ t, weight J I t) * (∑ s, pair (x,y) s * weight J (I ∪ O) s) =
    ∑ s, ∑ u, pair (x,y) s * ((∑ z ∈ B, pair (x,z) u) - 1) *
      (weight J I s * weight J I (twist s u)) * weight J O s := by
  have hc : ∀ (s u : Spin n) z, pair (x,z) (twist s u) * pair (z,y) s =
      pair (x,y) s * pair (x,z) u := by
    intro s u z
    rw [pair_twist]
    dsimp only [pair]
    cases s x <;> cases s y <;> cases s z <;> by_cases h : u x = u z <;> simp [h]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := B), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := B), ← Finset.sum_sub_distrib, ← (twist s).sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hw : weight J (I ∪ O) s = weight J I s * weight J O s :=
    Finset.prod_union hd
  rw [hw]
  have hz : ∀ z, pair (x,z) (twist s u) * weight J I (twist s u) *
      (pair (z,y) s * (weight J I s * weight J O s)) =
      pair (x,z) u * (pair (x,y) s * weight J I (twist s u) * weight J I s * weight J O s) := by
    intro z
    linear_combination (weight J I (twist s u) * weight J I s * weight J O s) * hc s u z
  simp_rw [hz]
  rw [← Finset.sum_mul]
  ring

/-- Simon–Lieb inequality with restricted boundary weights. Any finite internal
bond set is allowed. Each exterior bond touching S must do so in B. -/
theorem simon_lieb_vertex_cut (J : Fin n × Fin n → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (I O : Finset (Fin n × Fin n)) (hd : Disjoint I O)
    (x y : Fin n) (S B : Finset (Fin n)) (hx : x ∈ S) (hy : y ∉ S)
    (hi : ∀ e ∈ I, e.1 ∈ S ∧ e.2 ∈ S)
    (ho : ∀ e ∈ O, (e.1 ∈ S → e.1 ∈ B) ∧ (e.2 ∈ S → e.2 ∈ B)) :
    corr J (I ∪ O) x y ≤ ∑ z ∈ B, corr J I x z * corr J (I ∪ O) z y := by
  have hp : ∀ E, 0 < ∑ s, weight J E s := by
    intro E
    exact Finset.sum_pos (fun s _ => Finset.prod_pos fun e _ => Real.exp_pos _) Finset.univ_nonempty
  unfold corr
  simp only [div_mul_div_comm, ← Finset.sum_div]
  rw [div_le_div_iff₀ (hp _) (mul_pos (hp _) (hp _)), ← mul_assoc,
      mul_comm (∑ s, pair (x,y) s * weight J (I ∪ O) s) (∑ s, weight J I s),
      mul_le_mul_iff_left₀ (hp _), ← sub_nonneg, replicate J I O hd]
  let F := fun (s u : Spin n) (A : Finset (Bond n)) =>
    (pair (x,y) s * (active J A s * weight J O s)) *
      (((∑ z ∈ B, pair (x,z) u) - 1) * mask A u)
  have ht : ∀ s u, pair (x,y) s * ((∑ z ∈ B, pair (x,z) u) - 1) *
      (weight J I s * weight J I (twist s u)) * weight J O s =
      ∑ A ∈ I.powerset, F s u A := by
    intro s u
    rw [expand, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp [F]
    ring
  simp_rw [ht]
  have hs : ∀ s, (∑ u, ∑ A ∈ I.powerset, F s u A) =
      ∑ A ∈ I.powerset, ∑ u, F s u A := fun _ => Finset.sum_comm
  simp_rw [hs]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun A hA => ?_
  dsimp [F]
  simp only [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  exact cut_term J hJ O A x y S B hx hy
    (fun e he => hi e (Finset.mem_powerset.mp hA he)) ho

/-- The geometric and mass hypotheses suffice. The cut and both correlation
bounds are derived here, rather than imposed as assumptions on a kernel. -/
theorem simon_lieb_gibbs_decay (J : Fin n × Fin n → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (E : Finset (Fin n × Fin n)) (I : Fin n → Finset (Fin n × Fin n))
    (S B : Fin n → Finset (Fin n)) (d : Fin n → Fin n → ℕ)
    (R : ℕ) (q : ℝ) (hR : 0 < R) (hq : 0 < q) (hq1 : q < 1)
    (htri : ∀ x z y, d x y ≤ d x z + d z y)
    (hsub : ∀ x, I x ⊆ E) (hx : ∀ x, x ∈ S x)
    (hball : ∀ x y, y ∈ S x → d x y < R)
    (hrange : ∀ x z, z ∈ B x → d x z ≤ R)
    (hi : ∀ x, ∀ e ∈ I x, e.1 ∈ S x ∧ e.2 ∈ S x)
    (ho : ∀ x, ∀ e ∈ E \ I x, (e.1 ∈ S x → e.1 ∈ B x) ∧ (e.2 ∈ S x → e.2 ∈ B x))
    (hmass : ∀ x, (∑ z ∈ B x, corr J (I x) x z) ≤ q) (x y : Fin n) :
    corr J E x y ≤ Real.exp (((d x y : ℝ) / (R : ℝ) - 1) * Real.log q) := by
  have hp : ∀ F : Finset (Fin n × Fin n), 0 < ∑ s, weight J F s := fun F =>
    Finset.sum_pos (fun s _ => Finset.prod_pos fun e _ => Real.exp_pos _) Finset.univ_nonempty
  refine simonLieb_le_exp d (corr J E) B (fun a b => corr J (I a) a b) R q
    hR hq hq1 htri hrange ?_ hmass ?_ ?_ x y
  · intro a b _
    apply div_nonneg _ (hp _).le
    simpa [active] using source_pos J hJ (I a) ∅ a b
  · intro a b
    unfold corr
    rw [div_le_iff₀ (hp _), one_mul]
    refine Finset.sum_le_sum fun s _ => mul_le_of_le_one_left
      (Finset.prod_nonneg fun e _ => (Real.exp_pos _).le) ?_
    unfold pair
    split <;> norm_num
  · intro a b hab
    have hc := simon_lieb_vertex_cut J hJ (I a) (E \ I a)
      (Finset.disjoint_left.mpr fun _ he h => (Finset.mem_sdiff.mp h).2 he) a b (S a) (B a) (hx a)
      (fun hb => (hball a b hb).not_ge hab) (hi a) (ho a)
    rwa [Finset.union_sdiff_of_subset (hsub a)] at hc

end Coelestis.CriticalPhenomena.SimonCut
