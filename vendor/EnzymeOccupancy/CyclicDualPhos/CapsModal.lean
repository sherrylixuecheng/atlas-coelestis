module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

@[expose] public section

noncomputable section
namespace CyclicDualPhos.Modal

/-- Normalized coordinate z=x+iy, real loading p and diagonal a+ig. -/
structure Port where
  p : ℝ
  a : ℝ
  g : ℝ
  x : ℝ
  y : ℝ

def Port.valid (i : Port) : Prop := 0 ≤ i.p ∧ 1 ≤ i.a ∧ 0 ≤ i.g

def Port.loss (i : Port) (b : ℝ) : ℝ :=
  (i.a * i.x - i.g * i.y + i.p)^2 + (i.g * i.x + i.a * i.y)^2 - 2 * b * (i.x^2 + i.y^2)

def full (b p q r : ℝ) : ℝ := (1 - 2 * b + p + q + r)^2 - 6 * b * (p^2 + q^2 + r^2)


private def one (b p : ℝ) := (1 - 2 * b + p)^2 - 2 * b * p^2
private def two (b p q : ℝ) := (1 - 2 * b + p + q)^2 - 4 * b * (p^2 + q^2)

private theorem one_pos {b p : ℝ} (hb : 4 * b ≤ 1) (hp : 0 ≤ p) :
    0 ≤ one b p := by
  unfold one
  have hh : 0 ≤ 1 - 2 * b := by linarith
  linarith only [sq_nonneg (1 - 2 * b), mul_nonneg hh hp, mul_nonneg hh (sq_nonneg p)]

private theorem two_pos {b p q : ℝ} (hb : 4 * b ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ two b p q := by
  unfold two
  have hh : 0 ≤ 1 - 2 * b := by linarith
  linarith only [sq_nonneg (1 - 2 * b), mul_nonneg hh (add_nonneg hp hq), mul_nonneg hp hq,
      mul_nonneg (sub_nonneg.mpr hb) (add_nonneg (sq_nonneg p) (sq_nonneg q))]

private def term (p w : ℝ) := (2 * p + p^2) * w
private def mix (b p q u v : ℝ) := 2 * (p * q - b * (p^2 + q^2)) * u * v
private def box (b p q r u v w : ℝ) :=
  1 + term p u + term q v + term r w + mix b p q u v + mix b p r u w + mix b q r v w

private theorem box_nonneg {b p q r u v w : ℝ} (hb : 4 * b ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hu' : (1 - 2 * b) * u ≤ 1) (hv' : (1 - 2 * b) * v ≤ 1) (hw' : (1 - 2 * b) * w ≤ 1)
    (hc : 0 ≤ full b p q r ∨ w = 0) : 0 ≤ box b p q r u v w := by
  let A := 1 - 2 * b
  have hA : 0 < A := by unfold A; linarith
  have hu0 : 0 ≤ 1 - A * u := sub_nonneg.mpr hu'
  have hv0 : 0 ≤ 1 - A * v := sub_nonneg.mpr hv'
  have hw0 : 0 ≤ 1 - A * w := sub_nonneg.mpr hw'
  have hi : A^2 * box b p q r u v w =
      (1 - A * u) * (1 - A * v) * (1 - A * w) * A^2 +
      A * u * (1 - A * v) * (1 - A * w) * one b p +
      (1 - A * u) * (A * v) * (1 - A * w) * one b q +
      (1 - A * u) * (1 - A * v) * (A * w) * one b r +
      A * u * (A * v) * (1 - A * w) * two b p q +
      A * u * (1 - A * v) * (A * w) * two b p r +
      (1 - A * u) * (A * v) * (A * w) * two b q r +
      A * u * (A * v) * (A * w) * full b p q r := by
    unfold A box term mix one two full
    ring
  have l1 := one_pos hb hp
  have l2 := one_pos hb hq
  have l3 := one_pos hb hr
  have l4 := two_pos hb hp hq
  have l5 := two_pos hb hp hr
  have l6 := two_pos hb hq hr
  have last : 0 ≤ A * u * (A * v) * (A * w) * full b p q r := by
    rcases hc with hl | hl
    · positivity
    · simp [hl]
  apply (mul_nonneg_iff_of_pos_left (sq_pos_of_pos hA)).mp
  rw [hi]
  exact add_nonneg (by positivity) last

private theorem variance (u v w a b c : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (u * a + v * b + w * c)^2 ≤ (u + v + w) * (u * a^2 + v * b^2 + w * c^2) := by
  linarith only [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (a - b)),
    mul_nonneg (mul_nonneg hu hw) (sq_nonneg (a - c)),
    mul_nonneg (mul_nonneg hv hw) (sq_nonneg (b - c))]

private def Port.D (i : Port) (b : ℝ) := i.a^2 + i.g^2 - 2 * b
private def Port.U (i : Port) (b : ℝ) := i.D b * i.x + i.a * i.p
private def Port.V (i : Port) (b : ℝ) := i.D b * i.y - i.g * i.p

private theorem denom (i : Port) {b : ℝ} (hb : 4 * b ≤ 1) (hi : i.valid) :
    0 < i.D b ∧ (1 - 2 * b) * (i.D b)⁻¹ ≤ 1 := by
  have h := hi.2.1
  have he : 1 - 2 * b ≤ i.D b := by unfold Port.D; nlinarith [sq_nonneg i.g]
  have hd : 0 < i.D b := by linarith
  exact ⟨hd, by rw [← div_eq_mul_inv, div_le_iff₀ hd, one_mul]; exact he⟩

private structure Weight (i : Port) (b w : ℝ) : Prop where
  pos : 0 ≤ w
  bound : (1 - 2 * b) * w ≤ 1
  re : w * i.U b = i.x + w * i.a * i.p
  im : w * i.V b = i.y - w * i.g * i.p
  loss : i.loss b = w * ((i.U b)^2 + (i.V b)^2 - 2 * b * i.p^2)
  diag : (w * i.a * i.p)^2 + (w * i.g * i.p)^2 - 2 * b * w^2 * i.p^2 = w * i.p^2

private theorem weight (i : Port) {b : ℝ} (hb : 4 * b ≤ 1) (hi : i.valid) :
    Weight i b (i.D b)⁻¹ := by
  obtain ⟨hd,hl⟩ := denom i hb hi
  have h := inv_mul_cancel₀ hd.ne'
  refine ⟨(inv_pos.mpr hd).le, hl, ?_, ?_, ?_, ?_⟩
  · unfold Port.U
    linear_combination i.x * h
  · unfold Port.V
    linear_combination i.y * h
  · have he : (i.U b)^2 + (i.V b)^2 - 2 * b * i.p^2 = i.D b * i.loss b := by
      unfold Port.U Port.V Port.D Port.loss
      ring
    rw [he, ← mul_assoc, h, one_mul]
  · calc
      _ = (i.D b)⁻¹ * i.D b * ((i.D b)⁻¹ * i.p^2) := by unfold Port.D; ring
      _ = _ := by rw [h, one_mul]

private theorem cross {i j : Port} (hi : i.valid) (hj : j.valid)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * i.p * (v * j.p) ≤ u * i.a * i.p * (v * j.a * j.p) + u * i.g * i.p * (v * j.g * j.p) := by
  rcases hi with ⟨hp,ha,hg⟩
  rcases hj with ⟨hq,hc,hd⟩
  have h : 1 ≤ i.a * j.a := one_le_mul_of_one_le_of_one_le ha hc
  linarith only [mul_nonneg (show 0 ≤ u * i.p * (v * j.p) by positivity)
    (sub_nonneg.mpr h), show 0 ≤ u * i.g * i.p * (v * j.g * j.p) by positivity]

private theorem lin {i : Port} (hi : i.valid) {u : ℝ} (hu : 0 ≤ u) :
    u * i.p ≤ u * i.a * i.p := by
  linarith only [mul_nonneg (mul_nonneg hu hi.1) (sub_nonneg.mpr hi.2.1)]

set_option maxHeartbeats 1600000 in
-- The final linear combination expands three weighted squares simultaneously.
private theorem projection {i j k : Port} {b u v w : ℝ}
    (hi : i.valid) (hj : j.valid) (hk : k.valid)
    (hx : i.x + j.x + k.x = 1) (hy : i.y + j.y + k.y = 0)
    (l : Weight i b u) (m : Weight j b v) (n : Weight k b w) :
    box b i.p j.p k.p u v w ≤ (u + v + w) * (i.loss b + j.loss b + k.loss b) := by
  have r := variance u v w (i.U b) (j.U b) (k.U b) l.pos m.pos n.pos
  have t := variance u v w (i.V b) (j.V b) (k.V b) l.pos m.pos n.pos
  have u1 : u * i.U b + v * j.U b + w * k.U b =
      1 + u * i.a * i.p + v * j.a * j.p + w * k.a * k.p := by
    linarith only [l.re,m.re,n.re,hx]
  have u2 : u * i.V b + v * j.V b + w * k.V b = -u * i.g * i.p - v * j.g * j.p - w * k.g * k.p := by
    linarith only [l.im,m.im,n.im,hy]
  rw [u1] at r
  rw [u2] at t
  rw [l.loss, m.loss, n.loss]
  unfold box term mix
  linarith only [r,t,l.diag,m.diag,n.diag,lin hi l.pos,lin hj m.pos,lin hk n.pos,
    cross hi hj l.pos m.pos,cross hi hk l.pos n.pos,cross hj hk m.pos n.pos]

theorem normalized_bound {b : ℝ} (_hb : 0 ≤ b) (hb' : 4 * b ≤ 1)
    (i j k : Port) (hi : i.valid) (hj : j.valid) (hk : k.valid)
    (hx : i.x + j.x + k.x = 1) (hy : i.y + j.y + k.y = 0)
    (hv : 0 ≤ full b i.p j.p k.p ∨ (k.p = 0 ∧ k.x = 0 ∧ k.y = 0)) :
    0 ≤ i.loss b + j.loss b + k.loss b := by
  have l := weight i hb' hi
  have m := weight j hb' hj
  obtain ⟨w, n, he⟩ : ∃ w : ℝ, Weight k b w ∧ (0 ≤ full b i.p j.p k.p ∨ w = 0) := by
    rcases hv with h | ⟨hp,hx',hy'⟩
    · exact ⟨_, weight k hb' hk, Or.inl h⟩
    · refine ⟨0, ?_, Or.inr rfl⟩
      constructor <;> simp [Port.loss,hp,hx',hy']
  have lhs := box_nonneg hb' hi.1 hj.1 hk.1 l.pos m.pos n.pos l.bound m.bound n.bound he
  have hi0 := inv_pos.mpr (denom i hb' hi).1
  have hs := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hi0 m.pos) n.pos
  exact (mul_nonneg_iff_of_pos_left hs).mp (lhs.trans (projection hi hj hk hx hy l m n))

theorem negative_witness {b p q r : ℝ} (hb : 4 * b ≤ 1)
    (hv : full b p q r < 0) :
    ∃ x y z : ℝ, x + y + z = 1 ∧
      (Port.mk p 1 0 x 0).loss b + (Port.mk q 1 0 y 0).loss b +
      (Port.mk r 1 0 z 0).loss b < 0 := by
  let A := 1 - 2 * b
  have hA : 0 < A := by unfold A; linarith
  let t := (A + p + q + r) / 3
  have hsum : (t - p) / A + (t - q) / A + (t - r) / A = 1 := by
    rw [← add_div, ← add_div, div_eq_iff hA.ne']
    unfold t
    ring
  refine ⟨(t - p) / A, (t - q) / A, (t - r) / A, hsum, ?_⟩
  have hpos : 0 < 3 * A := by positivity
  apply (mul_lt_mul_iff_right₀ hpos).mp
  rw [mul_zero]
  convert hv using 1
  simp only [Port.loss, full]
  unfold t
  field_simp
  unfold A
  ring

end CyclicDualPhos.Modal
end

