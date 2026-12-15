module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Order.IntermediateValue

set_option linter.style.header false

@[expose] public section

namespace CyclicDualPhos.Caps

noncomputable section

def stationary (r x : ℝ) : ℝ := (2*r-2)*x^2+(6-r)*x-3

def passes (r R x : ℝ) : Prop :=
  6*x*(1-x)*(x*r)^2*(R^2+2) ≤ (1-2*x*(1-x)+x*r)^2*(R+2)^2

/-- Numerator of the full three-use vertex, after clearing the total time. -/
def vertex (ρ y a b c : ℝ) : ℝ :=
  (1-2*y*(1-y)+y*ρ)^2*(a+b+c)^2 - 6*y*(1-y)*(y*ρ)^2*(a^2+b^2+c^2)

/-- All normalized catalytic times, all loadings within the cap. -/
def allVertices (r R : ℝ) : Prop :=
  ∀ ρ y a b c : ℝ, 0 < ρ → ρ ≤ r → 0 < y → y < 1 →
    1 ≤ a → a ≤ R → 1 ≤ b → b ≤ R → 1 ≤ c → c ≤ R →
    0 ≤ vertex ρ y a b c


private theorem root_unique (r : ℝ) (hr : 0 < r) :
    ∃! x : ℝ, 0 < x ∧ x < 1 ∧ stationary r x = 0 := by
  have hc : Continuous (stationary r) := by unfold stationary; fun_prop
  have h0 : stationary r 0 < 0 := by norm_num [stationary]
  have h1 : 0 < stationary r 1 := by unfold stationary; linarith
  obtain ⟨x, h, hx⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (stationary r 0) (stationary r 1) from
      ⟨h0.le,h1.le⟩)
  have x0 := lt_of_le_of_ne h.1 (by intro he; rw [← he] at hx; exact (ne_of_lt h0) hx)
  have x1 := lt_of_le_of_ne h.2 (by intro he; rw [← he] at h1; exact (ne_of_gt h1) hx)
  refine ⟨x, ⟨x0,x1,hx⟩, ?_⟩
  rintro y ⟨y0,y1,hy⟩
  unfold stationary at hx hy
  have hp : 0 < (2*r-2)*(x+y)+6-r := by
    rcases le_total 1 r with hR | hR
    · have ha : 0 < (2*r-2)*x+6-r := by
        by_contra! hn
        linarith only [hx, mul_nonpos_of_nonneg_of_nonpos x0.le hn]
      linarith only [ha, mul_nonneg (show 0 ≤ 2*r-2 by linarith) y0.le]
    · linarith only [hr,x1,y1,hR,mul_pos hr (add_pos x0 y0)]
  have eq : (y-x)*((2*r-2)*(x+y)+6-r) = 0 := by linear_combination hy - hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hp.ne')

private theorem factor (d a u v : ℝ) :
    (d*v^2+a*u*v+(3*d+a)*u^2)^2 - (4*d+2*a)^2*u^3*v =
    (u-v)^2 * (((a+3*d)*u)^2 + 2*d*(a+d)*u*v + (d*v)^2) := by ring

private theorem minimum {r x y : ℝ} (hr : 0 < r)
    (x0 : 0 < x) (x1 : x < 1) (hx : stationary r x = 0)
    (y0 : 0 < y) (y1 : y < 1) :
    (1-2*x*(1-x)+x*r)^2 * (y^3*(1-y)) ≤
    (1-2*y*(1-y)+y*r)^2 * (x^3*(1-x)) := by
  have hd : 0 < 1-x := sub_pos.mpr x1
  have he : 0 < 1-y := sub_pos.mpr y1
  unfold stationary at hx
  have hX : 1-2*x*(1-x)+x*r = (1-x)*(4*(1-x)+2*(x*r)) := by
    linear_combination hx
  have hY : (1-2*y*(1-y)+y*r)*x^2*(1-x) =
      (1-x)*(x*(1-y))^2+(x*r)*(y*(1-x))*(x*(1-y))+
      (3*(1-x)+x*r)*(y*(1-x))^2 := by
    linear_combination (1-x)*y^2 * hx
  apply sub_nonneg.mp
  apply (mul_nonneg_iff_of_pos_left (mul_pos x0 hd)).mp
  rw [hX]
  convert_to 0 ≤ ((1-2*y*(1-y)+y*r)*x^2*(1-x))^2 -
      (4*(1-x)+2*(x*r))^2*(y*(1-x))^3*(x*(1-y)) using 1
  · ring_nf
  rw [hY, factor]
  positivity

private def spread (R a b c : ℝ) : ℝ :=
  (R^2+2)*(a+b+c)^2-(R+2)^2*(a^2+b^2+c^2)

private theorem segment {R a b c : ℝ} (ha : 1 ≤ a) (ha' : a ≤ R)
    (l : 0 ≤ spread R 1 b c) (u : 0 ≤ spread R R b c) : 0 ≤ spread R a b c := by
  rcases (ha.trans ha').eq_or_lt with e | h
  · rwa [le_antisymm (ha'.trans e.ge) ha]
  have hR : 0 < R := by linarith
  apply (mul_nonneg_iff_of_pos_left (sub_pos.mpr h)).mp
  have id : (R-1)*spread R a b c = (R-a)*spread R 1 b c + (a-1)*spread R R b c +
      (4*R+2)*(R-1)*(R-a)*(a-1) := by unfold spread; ring
  rw [id]
  have := sub_nonneg.mpr ha
  have h' := sub_nonneg.mpr ha'
  have h'' := sub_pos.mpr h
  positivity

private theorem extreme {R a b c : ℝ} (hR : 1 ≤ R) (ha : 1 ≤ a) (ha' : a ≤ R)
    (hb : 1 ≤ b) (hb' : b ≤ R) (hc : 1 ≤ c) (hc' : c ≤ R) :
    0 ≤ spread R a b c := by
  have rp : 0 < R := by linarith
  have l : 0 ≤ R-1 := by linarith
  have corner : 0 ≤ spread R R R 1 := by
    rw [show spread R R R 1 = 2*(R-1)^3*(R+1) by unfold spread; ring]
    positivity
  have flat (t : ℝ) : 0 ≤ spread R t t t := by
    rw [show spread R t t t = 6*t^2*(R-1)^2 by unfold spread; ring]
    positivity
  have one : 0 ≤ spread R R 1 1 := by unfold spread; ring_nf; exact le_rfl
  have rot (i j k : ℝ) : spread R i j k = spread R j k i := by unfold spread; ring
  apply segment ha ha' <;> rw [rot] <;> apply segment hb hb' <;> rw [rot] <;>
    apply segment hc hc'
  · exact flat 1
  · exact one
  · rw [rot, rot]; exact one
  · rw [rot, rot]; exact corner
  · rw [rot]; exact one
  · exact corner
  · rw [rot]; exact corner
  · exact flat R

private theorem at_loading {r R y ρ : ℝ} (hp : passes r R y) (hρ : 0 < ρ)
    (h : ρ ≤ r) (y0 : 0 < y) (y1 : y < 1) : passes ρ R y := by
  have hr := hρ.trans_le h
  have hy : 0 < 1-2*y*(1-y) := by nlinarith [sq_nonneg (2*y-1)]
  have hl : ρ*(1-2*y*(1-y)+y*r) ≤ r*(1-2*y*(1-y)+y*ρ) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h) hy.le]
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  unfold passes at hp ⊢
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (R+2)),
    mul_le_mul_of_nonneg_left hp (sq_nonneg ρ)]

private theorem of_minimum {r R x y : ℝ} (hr : 0 < r)
    (x0 : 0 < x) (x1 : x < 1) (hx : stationary r x = 0)
    (hp : passes r R x) (y0 : 0 < y) (y1 : y < 1) : passes r R y := by
  have hm := minimum hr x0 x1 hx y0 y1
  have hdx := sub_pos.mpr x1
  have hdy := sub_pos.mpr y1
  unfold passes at hp ⊢
  apply (mul_le_mul_iff_right₀ (show 0 < x^3*(1-x) by positivity)).mp
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (R+2)),
    mul_le_mul_of_nonneg_right hp (show 0 ≤ y^3*(1-y) by positivity)]

private theorem reduce_to_caps {r R : ℝ} (hr : 0 < r) (hR : 1 ≤ R) :
    allVertices r R ↔ ∀ y : ℝ, 0 < y → y < 1 → passes r R y := by
  constructor
  · intro h y hy hy'
    have hh := h r y R 1 1 hr le_rfl hy hy' hR le_rfl le_rfl hR le_rfl hR
    unfold vertex at hh
    unfold passes
    linarith only [hh]
  · intro h ρ y a b c hρ hρ' hy hy' ha ha' hb hb' hc hc'
    have hsp := extreme hR ha ha' hb hb' hc hc'
    have hp := at_loading (h y hy hy') hρ hρ' hy hy'
    have hd := sub_pos.mpr hy'
    unfold spread at hsp
    unfold passes at hp
    unfold vertex
    have rp : 0 < R := by linarith
    apply (mul_nonneg_iff_of_pos_left (show 0 < (R+2)^2 by positivity)).mp
    linear_combination (a+b+c)^2 * hp + (6*y*(1-y)*(y*ρ)^2) * hsp

theorem caps_decision {r R : ℝ} (hr : 0 < r) (hR : 1 ≤ R) :
    (∃! x : ℝ, 0 < x ∧ x < 1 ∧ stationary r x = 0) ∧
    (∀ x : ℝ, 0 < x → x < 1 → stationary r x = 0 →
      (passes r R x ↔ allVertices r R)) := by
  refine ⟨root_unique r hr, ?_⟩
  intro x hx hx' h
  rw [reduce_to_caps hr hR]
  exact ⟨fun hp y hy hy' => of_minimum hr hx hx' h hp hy hy', fun hall => hall x hx hx'⟩

theorem caps_examples : allVertices 5 60 ∧ ¬ allVertices 5 80 := by
  constructor
  · rw [reduce_to_caps (by norm_num : (0:ℝ) < 5) (by norm_num : (1:ℝ) ≤ 60)]
    intro x hx _
    unfold passes
    apply sub_nonneg.mp
    have h : 0 ≤ (555676*x^2 + 117071.6*x + 658.77)*(x-0.55)^2 := by positivity
    linarith only [h, sq_nonneg (100*(x-0.55)-3.12756)]
  · intro h
    have hh := h 5 (9/16) 80 1 1 (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by norm_num) le_rfl le_rfl (by norm_num) le_rfl (by norm_num)
    norm_num [vertex] at hh

end
end CyclicDualPhos.Caps

