import Coelestis.CondensedMatter.LiebMattisSpinSModel

/-!
# CD-22 · Connectivity of a spin-S magnetization sector under exchange moves

Theory: the irreducibility step of the Marshall–Perron–Frobenius argument behind the
general-spin Lieb–Mattis theorem (Lieb and Mattis, 1962).

Setting: finite connected graph `G` on `V`, local dimensions `d x ≥ 2` (every site has spin at
least one half), configurations `c : (x : V) → Fin (d x)` recording lowering counts. An
exchange move (`LMStep G`) transfers one unit of lowering from a site `x` to an adjacent site
`y`; it is the configuration change produced by the exchange term `S⁺_x S⁻_y` of the bond
`x ~ y`, and it preserves the total lowering count (the magnetization).

Proved (`lm_reach`): any two configurations with the same total lowering count are joined by
a finite sequence of exchange moves.

Proof sketch: moving one unit from `x` to any site `y` with room is done along a walk from `x`
to `y`, by induction on the walk. At the next site `z` either there is room (move the unit to
`z`, then continue), or `z` is full and hence holds a unit (first move a unit of `z` along the
rest of the walk, then refill `z` from `x`). Between two configurations with equal totals some
site has an excess and some site a deficit; moving one unit from the first to the second
decreases the `ℓ¹` distance by two.

Not covered: the Hamiltonian entries and the Perron–Frobenius conclusion (next module).

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Finset

namespace Coelestis.CondensedMatter

section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}

/-- An exchange move along an edge: one unit of lowering passes from `x` to `y`. -/
def LMStep (G : SimpleGraph V) (c c' : LMCfg d) : Prop :=
  ∃ x y, G.Adj x y ∧ (c' x : ℕ) + 1 = c x ∧ (c' y : ℕ) = c y + 1 ∧
    ∀ z, z ≠ x → z ≠ y → c' z = c z

/-- One unit moves from `x` to `y`, all other sites unchanged. -/
private def Mv (c c' : LMCfg d) (x y : V) : Prop :=
  x ≠ y ∧ (c' x : ℕ) + 1 = c x ∧ (c' y : ℕ) = c y + 1 ∧ ∀ z, z ≠ x → z ≠ y → c' z = c z

private lemma reach_of_walk (G : SimpleGraph V) (hd : ∀ x, 2 ≤ d x) {x y : V}
    (p : G.Walk x y) : ∀ c c' : LMCfg d, Mv c c' x y →
      Relation.ReflTransGen (LMStep G) c c' := by
  induction p with
  | nil => intro c c' h; exact absurd rfl h.1
  | @cons x z y hxz q ih =>
    intro c c' ⟨hxy, hcx, hcy, hrest⟩
    by_cases hzy : z = y
    · subst hzy
      exact Relation.ReflTransGen.single ⟨x, z, hxz, hcx, hcy, hrest⟩
    have hzx : z ≠ x := hxz.ne.symm
    have hz_eq : c' z = c z := hrest z hzx hzy
    by_cases hroom : (c z : ℕ) + 1 < d z
    · let c1 : LMCfg d := Function.update (Function.update c x (c' x)) z ⟨c z + 1, hroom⟩
      have h1x : c1 x = c' x := by
        simp only [c1, Function.update_of_ne hzx.symm, Function.update_self]
      have h1z : (c1 z : ℕ) = c z + 1 := by simp only [c1, Function.update_self]
      have h1w : ∀ w, w ≠ x → w ≠ z → c1 w = c w := fun w hwx hwz => by
        simp only [c1, Function.update_of_ne hwz, Function.update_of_ne hwx]
      have hstep : LMStep G c c1 := ⟨x, z, hxz, by rw [h1x]; exact hcx, h1z, h1w⟩
      have hmv : Mv c1 c' z y := by
        refine ⟨hzy, by rw [hz_eq, h1z], ?_, fun w hwz hwy => ?_⟩
        · rw [h1w y (Ne.symm hxy) (Ne.symm hzy)]; exact hcy
        · by_cases hwx : w = x
          · subst hwx; rw [h1x]
          · rw [h1w w hwx hwz]; exact hrest w hwx hwy
      exact Relation.ReflTransGen.head hstep (ih c1 c' hmv)
    · have hfull : (c z : ℕ) + 1 = d z := by have := (c z).2; omega
      have hpos : 1 ≤ (c z : ℕ) := by have := hd z; omega
      let c2 : LMCfg d :=
        Function.update (Function.update c z ⟨c z - 1, by have := (c z).2; omega⟩) y (c' y)
      have h2y : c2 y = c' y := by simp only [c2, Function.update_self]
      have h2z : (c2 z : ℕ) = c z - 1 := by
        simp only [c2, Function.update_of_ne hzy, Function.update_self]
      have h2w : ∀ w, w ≠ z → w ≠ y → c2 w = c w := fun w hwz hwy => by
        simp only [c2, Function.update_of_ne hwy, Function.update_of_ne hwz]
      have hmv : Mv c c2 z y := ⟨hzy, by rw [h2z]; omega, by rw [h2y]; exact hcy, h2w⟩
      have hstep : LMStep G c2 c' := by
        refine ⟨x, z, hxz, ?_, ?_, fun w hwx hwz => ?_⟩
        · rw [h2w x (Ne.symm hzx) hxy]; exact hcx
        · rw [hz_eq, h2z]; omega
        · by_cases hwy : w = y
          · subst hwy; rw [h2y]
          · rw [h2w w hwz hwy]; exact hrest w hwx hwy
      exact Relation.ReflTransGen.tail (ih c c2 hmv) hstep

private lemma eq_of_le_of_sum {c t : LMCfg d}
    (hsum : ∑ x, (c x : ℕ) = ∑ x, (t x : ℕ)) (hle : ∀ x, (c x : ℕ) ≤ t x) : c = t := by
  have h := (Finset.sum_eq_sum_iff_of_le (fun x _ => hle x)).mp hsum
  funext x
  exact Fin.ext (h x (mem_univ x))

/-- **Exchange moves connect every magnetization sector.** On a connected graph with all local
dimensions at least two, any two configurations with the same total lowering count are joined
by exchange moves. -/
theorem lm_reach (G : SimpleGraph V) (hG : G.Connected) (hd : ∀ x, 2 ≤ d x) (c t : LMCfg d)
    (hsum : ∑ x, (c x : ℕ) = ∑ x, (t x : ℕ)) : Relation.ReflTransGen (LMStep G) c t := by
  let D : LMCfg d → ℕ := fun c => ∑ x, (((c x : ℕ) - t x) + ((t x : ℕ) - c x))
  suffices h : ∀ n, ∀ c : LMCfg d, D c = n → ∑ x, (c x : ℕ) = ∑ x, (t x : ℕ) →
      Relation.ReflTransGen (LMStep G) c t from h _ c rfl hsum
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hD hsum
  by_cases hct : c = t
  · subst hct; exact Relation.ReflTransGen.refl
  obtain ⟨x, hx⟩ : ∃ x, (t x : ℕ) < c x := by
    by_contra hcon
    push_neg at hcon
    exact hct (eq_of_le_of_sum hsum hcon)
  obtain ⟨y, hy⟩ : ∃ y, (c y : ℕ) < t y := by
    by_contra hcon
    push_neg at hcon
    exact hct (eq_of_le_of_sum hsum.symm hcon).symm
  have hxy : x ≠ y := fun h => by subst h; omega
  let c' : LMCfg d := Function.update
    (Function.update c x ⟨c x - 1, by have := (c x).2; omega⟩) y
    ⟨c y + 1, by have := (t y).2; omega⟩
  have hcx' : (c' x : ℕ) = c x - 1 := by
    simp only [c', Function.update_of_ne hxy, Function.update_self]
  have hcy' : (c' y : ℕ) = c y + 1 := by simp only [c', Function.update_self]
  have hcw' : ∀ w, w ≠ x → w ≠ y → c' w = c w := fun w hwx hwy => by
    simp only [c', Function.update_of_ne hwy, Function.update_of_ne hwx]
  have hmv : Mv c c' x y := ⟨hxy, by rw [hcx']; omega, hcy', hcw'⟩
  have hreach := reach_of_walk G hd (hG.preconnected x y).some c c' hmv
  have hpt : ∀ w, (c' w : ℕ) + (if w = x then 1 else 0) = c w + (if w = y then 1 else 0) := by
    intro w
    by_cases hwx : w = x
    · subst hwx; rw [if_pos rfl, if_neg hxy, hcx']; omega
    · by_cases hwy : w = y
      · subst hwy; rw [if_neg hwx, if_pos rfl, hcy']
      · rw [if_neg hwx, if_neg hwy, hcw' w hwx hwy]
  have hsum' : ∑ w, (c' w : ℕ) = ∑ w, (t w : ℕ) := by
    have h := Finset.sum_congr rfl (fun w (_ : w ∈ univ) => hpt w)
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _),
      if_pos (mem_univ _)] at h
    omega
  have hdist : ∀ w, ((c' w : ℕ) - t w + ((t w : ℕ) - c' w)) + (if w = x then 1 else 0) +
      (if w = y then 1 else 0) = (c w : ℕ) - t w + ((t w : ℕ) - c w) := by
    intro w
    by_cases hwx : w = x
    · subst hwx; rw [if_pos rfl, if_neg hxy, hcx']; omega
    · by_cases hwy : w = y
      · subst hwy; rw [if_neg hwx, if_pos rfl, hcy']; omega
      · rw [if_neg hwx, if_neg hwy, hcw' w hwx hwy, add_zero, add_zero]
  have hD' : D c' + 2 = D c := by
    have h := Finset.sum_congr rfl (fun w (_ : w ∈ univ) => hdist w)
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _),
      if_pos (mem_univ _)] at h
    simp only [D]
    omega
  exact hreach.trans (ih (D c') (by omega) c' rfl hsum')

end

end Coelestis.CondensedMatter
