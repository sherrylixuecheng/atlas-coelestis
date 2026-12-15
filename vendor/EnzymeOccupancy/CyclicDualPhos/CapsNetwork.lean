module

public import CyclicDualPhos.CapsEnergy
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Energy
open CyclicDualPhos.Caps
open scoped BigOperators

abbrev Site (n : ℕ) := Fin n × Fin 3
abbrev Signal := ℝ × ℝ

def slot {n : ℕ} (f : Fin n → Group) (e : Site n) : Slot :=
  if e.2 = 0 then (f e.1).i else if e.2 = 1 then (f e.1).j else (f e.1).k

def output {n : ℕ} (f : Fin n → Group) (e : Site n) : Signal :=
  ((slot f e).X, (slot f e).Y)

/-- Perturbation of substrate plus bound complex, in real and imaginary parts. -/
def stored (g : Group) (i : Slot) (s ω : ℝ) : Signal :=
  let U := g.i.x + g.j.x + g.k.x
  let V := g.i.y + g.j.y + g.k.y
  ((1 + s * i.β * i.L) * i.x - ω * i.β * i.L * i.y + g.h * i.L * U,
    ω * i.β * i.L * i.x + (1 + s * i.β * i.L) * i.y + g.h * i.L * V)

def input {n : ℕ} (f : Fin n → Group) (s ω : ℝ) (e : Site n) : Signal :=
  let z := stored (f e.1) (slot f e) s ω
  ((slot f e).X + s * z.1 - ω * z.2, (slot f e).Y + ω * z.1 + s * z.2)

/-- Only live sites need to form one orbit. Padding carries zero signal. -/
def singleCycle {n : ℕ} (f : Fin n → Group) (P : Equiv.Perm (Site n)) : Prop :=
  ∀ z : Site n → Signal, (∀ e, z e = z (P e)) →
    ∃ c : Signal, ∀ e, (slot f e).L ≠ 0 → z e = c

def restrictedMode {n : ℕ} (f : Fin n → Group) (P : Equiv.Perm (Site n))
    (s ω : ℝ) : Prop :=
  (∀ e, input f s ω e = output f (P e)) ∧
  (∑ e : Site n, (stored (f e.1) (slot f e) s ω).1) = 0 ∧
  (∑ e : Site n, (stored (f e.1) (slot f e) s ω).2) = 0 ∧
  (∃ e, output f e ≠ (0, 0))


private def pow2 (z : Signal) := z.1^2 + z.2^2

private def dot (z w : Signal) := z.1 * w.1 + z.2 * w.2

private theorem dot_slot {g : Group} {b : ℝ} {i : Slot} (_hi : i.good b)
    {c : Signal} (hc : i.L ≠ 0 → (i.X, i.Y) = c) :
    dot c (stored g i 0 0) =
    i.L * (i.X^2 + i.Y^2) +
      g.h * ((g.i.x + g.j.x + g.k.x) * i.x + (g.i.y + g.j.y + g.k.y) * i.y) := by
  by_cases h : i.L = 0
  · simp [dot, stored, Slot.x, Slot.y, h]
  rw [← hc h]
  simp only [dot, stored, Slot.x, Slot.y]
  ring

private theorem live {b : ℝ} {i : Slot} (hi : i.good b) :
    0 ≤ i.L * (i.X^2 + i.Y^2) ∧ (0 < i.X^2 + i.Y^2 → 0 < i.L * (i.X^2 + i.Y^2)) := by
  refine ⟨mul_nonneg hi.1 (by positivity), fun h => mul_pos ?_ h⟩
  rcases hi.1.eq_or_lt with e | e
  · obtain ⟨he, hf⟩ := hi.2.2.2 e.symm
    simp [he, hf] at h
  · exact e

private def perGroup (g : Group) (c : Signal) : ℝ :=
  dot c (stored g g.i 0 0) + dot c (stored g g.j 0 0) + dot c (stored g g.k 0 0)

private theorem dot_power {g : Group} {r R : ℝ} (hg : g.admissible r R)
    (c : Signal) (ci : g.i.L ≠ 0 → (g.i.X, g.i.Y) = c)
    (cj : g.j.L ≠ 0 → (g.j.X, g.j.Y) = c) (ck : g.k.L ≠ 0 → (g.k.X, g.k.Y) = c) :
    0 ≤ perGroup g c ∧ (0 < g.outputPower → 0 < perGroup g c) := by
  rcases hg with ⟨_, _, _, _, hh, _, hi, hj, hk, _⟩
  unfold perGroup
  rw [dot_slot hi ci, dot_slot hj cj, dot_slot hk ck]
  obtain ⟨ai, bi⟩ := live hi
  obtain ⟨aj, bj⟩ := live hj
  obtain ⟨ak, bk⟩ := live hk
  have hd : 0 ≤ g.h * ((g.i.x + g.j.x + g.k.x)^2 + (g.i.y + g.j.y + g.k.y)^2) := by positivity
  refine ⟨by linarith only [ai, aj, ak, hd], ?_⟩
  intro he
  unfold Group.outputPower at he
  by_cases hi' : 0 < g.i.X^2 + g.i.Y^2
  · linarith only [bi hi', aj, ak, hd]
  by_cases hj' : 0 < g.j.X^2 + g.j.Y^2
  · linarith only [ai, bj hj', ak, hd]
  have hk' : 0 < g.k.X^2 + g.k.Y^2 := by linarith only [he, hi', hj']
  linarith only [ai, aj, bk hk', hd]

private theorem active {n : ℕ} (f : Fin n → Group) (e : Site n)
    (he : output f e ≠ (0, 0)) : 0 < (f e.1).outputPower := by
  rcases e with ⟨a, j⟩
  have hp : 0 < (slot f (a, j)).X^2 + (slot f (a, j)).Y^2 := by
    by_contra! h
    have hx : (slot f (a, j)).X = 0 := by nlinarith [sq_nonneg (slot f (a, j)).Y]
    have hy : (slot f (a, j)).Y = 0 := by nlinarith [sq_nonneg (slot f (a, j)).X]
    exact he (by simp [output, hx, hy])
  unfold slot at hp
  dsimp only at hp
  simp only [Group.outputPower]
  split_ifs at hp <;> nlinarith [sq_nonneg (f a).i.X, sq_nonneg (f a).i.Y,
    sq_nonneg (f a).j.X, sq_nonneg (f a).j.Y, sq_nonneg (f a).k.X, sq_nonneg (f a).k.Y]

private theorem sum_sites {n : ℕ} (F : Site n → ℝ) :
    ∑ e : Site n, F e = ∑ i : Fin n, (F (i, 0) + F (i, 1) + F (i, 2)) := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ, add_assoc]

theorem no_zero_mode {n : ℕ} (f : Fin n → Group) (P : Equiv.Perm (Site n))
    {r R : ℝ} (hg : ∀ i, (f i).admissible r R) (hp : singleCycle f P) :
    ¬ restrictedMode f P 0 0 := by
  rintro ⟨hr, hx, hy, e, he⟩
  have hv : ∀ i, output f i = output f (P i) := by
    intro i
    simpa [input, output] using hr i
  obtain ⟨c, hc⟩ := hp _ hv
  have hz : ∑ i : Fin n, perGroup (f i) c = 0 := by
    have h : ∑ a : Site n, dot c (stored (f a.1) (slot f a) 0 0) = 0 := by
      unfold dot
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy]
      ring
    rw [sum_sites] at h
    simpa [slot, perGroup] using h
  have hn (a : Fin n) : 0 ≤ perGroup (f a) c ∧
      (0 < (f a).outputPower → 0 < perGroup (f a) c) := by
    apply dot_power (hg a)
    · simpa [output, slot] using hc (a, 0)
    · simpa [output, slot] using hc (a, 1)
    · simpa [output, slot] using hc (a, 2)
  have hle : perGroup (f e.1) c ≤ ∑ i : Fin n, perGroup (f i) c :=
    Finset.single_le_sum (f := fun i => perGroup (f i) c) (fun i _ => (hn i).1)
      (Finset.mem_univ _)
  rw [hz] at hle
  exact hle.not_gt ((hn _).2 (active f e he))

private theorem balance {n : ℕ} (f : Fin n → Group) (P : Equiv.Perm (Site n))
    (s ω : ℝ) (hc : ∀ e, input f s ω e = output f (P e)) :
    ∑ i, (f i).delta s ω = 0 := by
  have h : ∑ e : Site n, (pow2 (input f s ω e) - pow2 (output f e)) = 0 := by
    simp_rw [hc]
    rw [Finset.sum_sub_distrib, show (∑ e, pow2 (output f (P e))) = ∑ e, pow2 (output f e) from
      Equiv.sum_comp P (fun e => pow2 (output f e)), sub_self]
  rw [sum_sites] at h
  simpa [input, pow2, output, stored, slot, Group.delta, Slot.delta] using h

theorem no_closed_mode {r R x s ω : ℝ} (hr : 0 < r) (hR : 1 ≤ R)
    (hx : 0 < x) (hx' : x < 1) (hs : stationary r x = 0) (hc : passes r R x)
    (hσ : 0 ≤ s) (hω : 0 ≤ ω)
    {n : ℕ} (f : Fin n → Group) (P : Equiv.Perm (Site n))
    (hg : ∀ i, (f i).admissible r R) (hp : singleCycle f P) :
    ¬ restrictedMode f P s ω := by
  rcases (add_nonneg (sq_nonneg s) (sq_nonneg ω)).eq_or_lt with h | h
  · have hs0 : s = 0 := by nlinarith [sq_nonneg ω]
    have hw0 : ω = 0 := by nlinarith [sq_nonneg s]
    rw [hs0, hw0]
    exact no_zero_mode f P hg hp
  rintro ⟨hl, _, _, e, he⟩
  exact (active f e he).ne' (finite_exclusion hr hR hx hx' hs hc hσ hω h f hg
    (balance f P s ω hl) e.1)

end CyclicDualPhos.Energy
end

