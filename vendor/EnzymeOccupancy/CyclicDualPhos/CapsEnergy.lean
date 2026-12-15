module

public import CyclicDualPhos.CapsFrequency
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Energy
open CyclicDualPhos.Modal CyclicDualPhos.Caps

/-- L is d times the catalytic time; X+iY is the outgoing flux.
A zero L denotes a missing port. -/
structure Slot where
  L : ℝ
  β : ℝ
  X : ℝ
  Y : ℝ

def Slot.x (i : Slot) := i.L * i.X
def Slot.y (i : Slot) := i.L * i.Y

def Slot.good (i : Slot) (b : ℝ) : Prop :=
  0 ≤ i.L ∧ 0 ≤ i.β ∧ i.β < b ∧ (i.L = 0 → i.X = 0 ∧ i.Y = 0)

def Slot.delta (i : Slot) (s ω h U V : ℝ) : ℝ :=
  let A := (1 + s * i.β * i.L) * i.x - ω * i.β * i.L * i.y + h * i.L * U
  let B := ω * i.β * i.L * i.x + (1 + s * i.β * i.L) * i.y + h * i.L * V
  (i.X + s * A - ω * B)^2 + (i.Y + ω * A + s * B)^2 - (i.X^2 + i.Y^2)

structure Group where
  i : Slot
  j : Slot
  k : Slot
  h : ℝ
  u : ℝ
  ρ : ℝ

def Group.admissible (g : Group) (r R : ℝ) : Prop :=
  0 < g.u ∧ g.u < 1 ∧ 0 < g.ρ ∧ g.ρ ≤ r ∧ 0 < g.h ∧
  g.h * (g.i.L + g.j.L + g.k.L) = g.u * g.ρ ∧
  g.i.good (g.u * (1 - g.u)) ∧ g.j.good (g.u * (1 - g.u)) ∧
  g.k.good (g.u * (1 - g.u)) ∧
  (g.k.L = 0 ∨ ∃ m : ℝ, 0 < m ∧
    m ≤ g.i.L ∧ g.i.L ≤ R * m ∧ m ≤ g.j.L ∧ g.j.L ≤ R * m ∧
    m ≤ g.k.L ∧ g.k.L ≤ R * m)

def Group.delta (g : Group) (s ω : ℝ) : ℝ :=
  let U := g.i.x + g.j.x + g.k.x
  let V := g.i.y + g.j.y + g.k.y
  g.i.delta s ω g.h U V + g.j.delta s ω g.h U V + g.k.delta s ω g.h U V

def Group.outputPower (g : Group) : ℝ :=
  g.i.X^2 + g.i.Y^2 + g.j.X^2 + g.j.Y^2 + g.k.X^2 + g.k.Y^2


private theorem corner {r R : ℝ} (H : allVertices r R) {g : Group}
    (hg : g.admissible r R) :
    0 ≤ full (g.u * (1 - g.u)) (g.h * g.i.L) (g.h * g.j.L) (g.h * g.k.L) ∨
    g.k.L = 0 := by
  rcases hg with ⟨hu,hu',hρ,hr,hh,he,_,_,_,hk⟩
  rcases hk with hk | ⟨m,hm,ha,ha',hb,hb',hc,hc'⟩
  · exact Or.inr hk
  left
  have hf := H g.ρ g.u (g.i.L / m) (g.j.L / m) (g.k.L / m) hρ hr hu hu'
    ((one_le_div hm).mpr ha) ((div_le_iff₀ hm).mpr ha')
    ((one_le_div hm).mpr hb) ((div_le_iff₀ hm).mpr hb')
    ((one_le_div hm).mpr hc) ((div_le_iff₀ hm).mpr hc')
  apply (mul_nonneg_iff_of_pos_left
    (sq_pos_of_pos (show 0 < g.i.L + g.j.L + g.k.L by linarith))).mp
  have ident : (g.i.L + g.j.L + g.k.L)^2 *
      full (g.u * (1 - g.u)) (g.h * g.i.L) (g.h * g.j.L) (g.h * g.k.L) =
      m^2 * vertex g.ρ g.u (g.i.L / m) (g.j.L / m) (g.k.L / m) := by
    unfold vertex full
    rw [← he]
    field_simp
    ring
  rw [ident]
  exact mul_nonneg (sq_nonneg _) hf

private def mid (i : Slot) (s ω h U V b : ℝ) : ℝ :=
  ((1 + s * i.β * i.L) * i.x - ω * i.β * i.L * i.y + h * i.L * U)^2 +
  (ω * i.β * i.L * i.x + (1 + s * i.β * i.L) * i.y + h * i.L * V)^2 -
  2 * b * (i.x^2 + i.y^2)

private def unitPort (i : Slot) (s ω h U V : ℝ) : Port :=
  ⟨h * i.L, 1 + s * i.β * i.L, ω * i.β * i.L,
    (i.x * U + i.y * V) / (U^2 + V^2), (i.y * U - i.x * V) / (U^2 + V^2)⟩

private theorem port_valid {i : Slot} {s ω h U V b : ℝ}
    (hi : i.good b) (hσ : 0 ≤ s) (hω : 0 ≤ ω) (hh : 0 < h) :
    (unitPort i s ω h U V).valid := by
  rcases hi with ⟨hl,hb,_⟩
  unfold Port.valid unitPort
  dsimp only
  exact ⟨by positivity, le_add_of_nonneg_right (by positivity), by positivity⟩

private theorem norm_id (a g p X Y U V b : ℝ) (h : 0 < U ^ 2 + V ^ 2) :
    (a * X - g * Y + p * U)^2 + (g * X + a * Y + p * V)^2 - 2 * b * (X^2 + Y^2) =
    (U^2 + V^2) * (Port.mk p a g ((X * U + Y * V) / (U^2 + V^2))
      ((Y * U - X * V) / (U^2 + V^2))).loss b := by
  simp only [Port.loss]
  field_simp
  ring

private theorem no_sum {i : Slot} {b s ω h : ℝ}
    (hi : i.good b) (hb : 4 * b ≤ 1) (hσ : 0 ≤ s) :
    0 ≤ mid i s ω h 0 0 b := by
  have hl := hi.1
  have ht := hi.2.1
  have hs : 1 ≤ 1 + s * i.β * i.L := le_add_of_nonneg_right (by positivity)
  have he : 0 ≤ (1 + s * i.β * i.L)^2 + (ω * i.β * i.L)^2 - 2 * b := by
    nlinarith [sq_nonneg (ω * i.β * i.L)]
  unfold mid
  linarith only [mul_nonneg he (add_nonneg (sq_nonneg i.x) (sq_nonneg i.y))]

private theorem mid_sum {i j k : Slot} {s ω h b : ℝ}
    (hi : i.good b) (hj : j.good b) (hk : k.good b)
    (hσ : 0 ≤ s) (hω : 0 ≤ ω) (hh : 0 < h) (hb : 0 ≤ b) (hb' : 4 * b ≤ 1)
    (hc : 0 ≤ full b (h * i.L) (h * j.L) (h * k.L) ∨ k.L = 0) :
    let U := i.x + j.x + k.x
    let V := i.y + j.y + k.y
    0 ≤ mid i s ω h U V b + mid j s ω h U V b + mid k s ω h U V b := by
  intro U V
  rcases (add_nonneg (sq_nonneg U) (sq_nonneg V)).eq_or_lt with h0 | h0
  · have hu : U = 0 := by nlinarith [sq_nonneg V]
    have hv : V = 0 := by nlinarith [sq_nonneg U]
    rw [hu,hv]
    exact add_nonneg (add_nonneg (no_sum hi hb' hσ) (no_sum hj hb' hσ)) (no_sum hk hb' hσ)
  let P := fun t => unitPort t s ω h U V
  have hx : (P i).x + (P j).x + (P k).x = 1 := by
    dsimp only [P,unitPort]
    rw [← add_div, ← add_div, div_eq_iff h0.ne']
    unfold U V
    ring
  have hy : (P i).y + (P j).y + (P k).y = 0 := by
    dsimp only [P,unitPort]
    rw [← add_div, ← add_div, div_eq_iff h0.ne']
    unfold U V
    ring
  have hv : 0 ≤ full b (P i).p (P j).p (P k).p ∨
      ((P k).p = 0 ∧ (P k).x = 0 ∧ (P k).y = 0) := by
    rcases hc with h1 | h1
    · exact Or.inl h1
    · right; simp [P,unitPort,Slot.x,Slot.y,h1]
  have hl := normalized_bound hb hb' (P i) (P j) (P k)
    (port_valid hi hσ hω hh) (port_valid hj hσ hω hh) (port_valid hk hσ hω hh) hx hy hv
  have hid (t : Slot) : mid t s ω h U V b = (U^2 + V^2) * (P t).loss b :=
    norm_id _ _ _ _ _ _ _ _ h0
  rw [hid,hid,hid,← mul_add,← mul_add]
  exact mul_nonneg h0.le hl

private def extra (i : Slot) (s ω b : ℝ) : ℝ :=
  (2 * s * i.L + (2 * (s^2 + ω^2) * (b - i.β) + 4 * s^2 * i.β) * i.L^2) * (i.X^2 + i.Y^2)

private theorem extra_sign {i : Slot} {s ω b : ℝ} (hi : i.good b)
    (hσ : 0 ≤ s) (hf : 0 < s ^ 2 + ω ^ 2) :
    0 ≤ extra i s ω b ∧ (0 < i.X^2 + i.Y^2 → 0 < extra i s ω b) := by
  rcases hi with ⟨hl,ht,he,hn⟩
  have hd := sub_pos.mpr he
  unfold extra
  constructor
  · positivity
  intro hp
  have hl' : 0 < i.L := by
    rcases hl.eq_or_lt with hz | hz
    · obtain ⟨hx, hy⟩ := hn hz.symm
      simp [hx, hy] at hp
    · exact hz
  positivity

private theorem energy (i : Slot) (s ω h U V b : ℝ) :
    i.delta s ω h U V =
      (s^2 + ω^2) * mid i s ω h U V b + extra i s ω b +
      2 * h * (s * (i.x * U + i.y * V) + ω * (i.y * U - i.x * V)) := by
  unfold Slot.delta mid extra Slot.x Slot.y
  ring

private theorem sum_energy (i j k : Slot) (s ω h b : ℝ) :
    let U := i.x + j.x + k.x
    let V := i.y + j.y + k.y
    i.delta s ω h U V + j.delta s ω h U V + k.delta s ω h U V =
      (s^2 + ω^2) * (mid i s ω h U V b + mid j s ω h U V b + mid k s ω h U V b) +
        (extra i s ω b + extra j s ω b + extra k s ω b) +
        2 * h * s * (U^2 + V^2) := by
  intro U V
  rw [energy i s ω h U V b, energy j s ω h U V b, energy k s ω h U V b]
  have hid :
      2 * h * (s * (i.x * U + i.y * V) + ω * (i.y * U - i.x * V)) +
      2 * h * (s * (j.x * U + j.y * V) + ω * (j.y * U - j.x * V)) +
      2 * h * (s * (k.x * U + k.y * V) + ω * (k.y * U - k.x * V)) = 2 * h * s * (U^2 + V^2) := by
    unfold U V
    ring
  linear_combination hid

theorem group_energy {r R x s ω : ℝ} (hr : 0 < r) (hR : 1 ≤ R)
    (hx : 0 < x) (hx' : x < 1) (hs : stationary r x = 0) (hc : passes r R x)
    (hσ : 0 ≤ s) (hω : 0 ≤ ω) (hf : 0 < s ^ 2 + ω ^ 2)
    (g : Group) (hg : g.admissible r R) :
    0 ≤ g.delta s ω ∧ (0 < g.outputPower → 0 < g.delta s ω) := by
  have hcorner := corner (((caps_decision hr hR).2 x hx hx' hs).mp hc) hg
  rcases hg with ⟨hu,hu',_,_,hh,_,hi,hj,hk,_⟩
  have hm := mid_sum hi hj hk hσ hω hh (mul_pos hu (sub_pos.mpr hu')).le
    (by nlinarith [sq_nonneg (2 * g.u - 1)]) hcorner
  obtain ⟨li,si⟩ := extra_sign hi hσ hf
  obtain ⟨lj,sj⟩ := extra_sign hj hσ hf
  obtain ⟨lk,sk⟩ := extra_sign hk hσ hf
  unfold Group.delta
  dsimp only
  have he := sum_energy g.i g.j g.k s ω g.h (g.u * (1 - g.u))
  dsimp only at he hm
  rw [he]
  refine ⟨by positivity, ?_⟩
  intro h
  unfold Group.outputPower at h
  have ha : 0 < extra g.i s ω (g.u * (1 - g.u)) + extra g.j s ω (g.u * (1 - g.u)) +
      extra g.k s ω (g.u * (1 - g.u)) := by
    by_cases a : 0 < g.i.X^2 + g.i.Y^2
    · linarith only [si a,lj,lk]
    by_cases b : 0 < g.j.X^2 + g.j.Y^2
    · linarith only [li,sj b,lk]
    have c : 0 < g.k.X^2 + g.k.Y^2 := by linarith only [h,a,b]
    linarith only [li,lj,sk c]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (mul_nonneg hf.le hm) ha) (by positivity)

theorem finite_exclusion {r R x s ω : ℝ} (hr : 0 < r) (hR : 1 ≤ R)
    (hx : 0 < x) (hx' : x < 1) (hs : stationary r x = 0) (hc : passes r R x)
    (hσ : 0 ≤ s) (hω : 0 ≤ ω) (hf : 0 < s ^ 2 + ω ^ 2)
    {n : ℕ} (f : Fin n → Group) (hg : ∀ i, (f i).admissible r R)
    (balance : ∑ i, (f i).delta s ω = 0) :
    ∀ i, (f i).outputPower = 0 := by
  intro i
  have hn (j : Fin n) := (group_energy hr hR hx hx' hs hc hσ hω hf (f j) (hg j)).1
  have hi : (f i).delta s ω ≤ ∑ j, (f j).delta s ω :=
    Finset.single_le_sum (f := fun j => (f j).delta s ω) (fun j _ => hn j)
      (Finset.mem_univ i)
  rw [balance] at hi
  apply le_antisymm _ (by unfold Group.outputPower; positivity)
  by_contra! h
  exact hi.not_gt ((group_energy hr hR hx hx' hs hc hσ hω hf (f i) (hg i)).2 h)

end CyclicDualPhos.Energy
end

