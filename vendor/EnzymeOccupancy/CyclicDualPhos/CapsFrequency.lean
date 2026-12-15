module

public import CyclicDualPhos.CapsDecision
public import CyclicDualPhos.CapsModal

set_option linter.style.header false

@[expose] public section
noncomputable section

namespace CyclicDualPhos.Caps
open CyclicDualPhos.Modal
open Filter Topology

/-- A single normalized port at frequency ω. B is scaled by the
common time unit of its enzyme. t is dissociation divided by catalysis. -/
def loss (b p B t ω X Y : ℝ) : ℝ :=
  let β := b / (1 + t)
  (Port.mk p 1 (ω * β * B) X Y).loss β

/-- Normalized three-port inequality at every positive frequency.
The physical input and output norms differ by a positive scale factor. -/
def threePassive (r R : ℝ) : Prop :=
  ∀ ρ y a b c : ℝ, 0 < ρ → ρ ≤ r → 0 < y → y < 1 →
  1 ≤ a → a ≤ R → 1 ≤ b → b ≤ R → 1 ≤ c → c ≤ R →
  ∀ ω t u v : ℝ, 0 < ω → 0 < t → 0 < u → 0 < v →
  ∀ x₁ x₂ x₃ y₁ y₂ y₃ : ℝ, x₁ + x₂ + x₃ = 1 → y₁ + y₂ + y₃ = 0 →
  let d := y * (1 - y)
  let h := y * ρ / (a + b + c)
  0 < loss d (h * a) a t ω x₁ y₁ + loss d (h * b) b u ω x₂ y₂ +
      loss d (h * c) c v ω x₃ y₃


private theorem scale {a b c : ℝ} (ρ y : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let h := y * ρ / (a + b + c)
    full (y * (1 - y)) (h * a) (h * b) (h * c) = vertex ρ y a b c / (a + b + c)^2 := by
  dsimp only [full, vertex]
  have hs : 0 < a + b + c := by positivity
  field_simp
  ring

private theorem realize {b p B : ℝ} (hb : 0 < b) (hp : 0 ≤ p) (hB : 0 < B)
    {t ω : ℝ} (ht : 0 < t) (hω : 0 < ω) (X Y : ℝ) :
    let i := Port.mk p 1 (ω * (b / (1 + t)) * B) X Y
    i.valid ∧ i.loss b ≤ loss b p B t ω X Y ∧
      (X ≠ 0 → i.loss b < loss b p B t ω X Y) := by
  have ht' : 0 < 1 + t := by positivity
  have hd : 0 < 2 * (b - b / (1 + t)) := by
    have h : b / (1 + t) < b := (div_lt_iff₀ ht').mpr (by nlinarith)
    linarith
  refine ⟨⟨hp, le_rfl, by dsimp; positivity⟩, ?_, ?_⟩
  · simp only [Port.loss, loss]
    linarith only [mul_nonneg hd.le (add_nonneg (sq_nonneg X) (sq_nonneg Y))]
  · intro h
    simp only [Port.loss, loss]
    linarith only [mul_pos hd (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg Y))]

private theorem sufficient {r R : ℝ} (H : allVertices r R) : threePassive r R := by
  intro ρ y a b c hρ hρ' hy hy' ha ha' hb hb' hc hc' ω t u v hω ht hu hv
    x₁ x₂ x₃ y₁ y₂ y₃ hx hy0
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hh : 0 < y * ρ / (a + b + c) := by positivity
  have hd : 0 < y * (1 - y) := mul_pos hy (sub_pos.mpr hy')
  have hf := div_nonneg (H ρ y a b c hρ hρ' hy hy' ha ha' hb hb' hc hc') (sq_nonneg (a + b + c))
  rw [← scale ρ y ha0 hb0 hc0] at hf
  obtain ⟨i, li, si⟩ := realize hd (mul_pos hh ha0).le ha0 ht hω x₁ y₁
  obtain ⟨j, lj, sj⟩ := realize hd (mul_pos hh hb0).le hb0 hu hω x₂ y₂
  obtain ⟨k, lk, sk⟩ := realize hd (mul_pos hh hc0).le hc0 hv hω x₃ y₃
  have hm := normalized_bound hd.le (by nlinarith [sq_nonneg (2 * y - 1)]) _ _ _ i j k
    hx hy0 (Or.inl hf)
  dsimp only
  by_cases h1 : x₁ = 0
  · by_cases h2 : x₂ = 0
    · have h3 : x₃ ≠ 0 := by linarith
      exact lt_of_le_of_lt hm (add_lt_add_of_le_of_lt (add_le_add li lj) (sk h3))
    · exact lt_of_le_of_lt hm (add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt li (sj h2)) lk)
  · exact lt_of_le_of_lt hm (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (si h1) lj) lk)

private theorem cont (d p B x : ℝ) :
    ContinuousAt (fun t : ℝ => loss d p B t t x 0) 0 := by
  simp only [loss, Port.loss]
  fun_prop (disch := norm_num)

theorem caps_strict_gain {r R x : ℝ} (_hr : 0 < r) (hR : 1 ≤ R)
    (hx : 0 < x) (hx' : x < 1) (hf : ¬ passes r R x) :
    ∃ ω t X Y Z : ℝ, 0 < ω ∧ 0 < t ∧ X + Y + Z = 1 ∧
      let d := x * (1 - x)
      let h := x * r / (R + 1 + 1)
      loss d (h * R) R t ω X 0 + loss d (h * 1) 1 t ω Y 0 +
        loss d (h * 1) 1 t ω Z 0 < 0 := by
  have hR0 : 0 < R := by linarith
  have he : vertex r x R 1 1 < 0 := by
    unfold passes at hf
    unfold vertex
    linarith
  have hd := div_neg_of_neg_of_pos he (show 0 < (R + 1 + 1)^2 by positivity)
  rw [← scale r x hR0 one_pos one_pos] at hd
  obtain ⟨X,Y,Z,hs,hn⟩ := negative_witness (by nlinarith [sq_nonneg (2 * x - 1)]) hd
  let d := x * (1 - x)
  let h := x * r / (R + 1 + 1)
  let F := fun t : ℝ => loss d (h * R) R t t X 0 + loss d (h * 1) 1 t t Y 0 +
    loss d (h * 1) 1 t t Z 0
  have hc : ContinuousAt F 0 :=
    ((cont d (h * R) R X).add (cont d (h * 1) 1 Y)).add (cont d (h * 1) 1 Z)
  have h0 : F 0 < 0 := by simpa [F,loss,d,h] using hn
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), F t < 0 :=
    (hc.continuousWithinAt (s := Set.Ioi 0)).eventually (gt_mem_nhds h0)
  have hright : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hneg⟩ := (hright.and hev).exists
  exact ⟨t,t,X,Y,Z,ht,ht,hs,hneg⟩

theorem caps_frequency {r R x : ℝ} (hr : 0 < r) (hR : 1 ≤ R)
    (hx : 0 < x) (hx' : x < 1) (hs : stationary r x = 0) :
    passes r R x ↔ threePassive r R := by
  constructor
  · intro hp
    exact sufficient (((caps_decision hr hR).2 x hx hx' hs).mp hp)
  · intro H
    by_contra hf
    obtain ⟨ω,t,X,Y,Z,hω,ht,hxyz,hn⟩ := caps_strict_gain hr hR hx hx' hf
    have hp := H r x R 1 1 hr le_rfl hx hx' hR le_rfl le_rfl hR le_rfl hR ω t t t
      hω ht ht ht X Y Z 0 0 0 hxyz (by norm_num)
    exact (not_lt_of_ge hp.le) hn

end CyclicDualPhos.Caps
end

