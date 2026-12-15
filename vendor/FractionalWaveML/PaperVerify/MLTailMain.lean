import PaperVerify.MLTailMono
import PaperVerify.MLZeroMain

/-! # ML zeros paper, thm:main with prop:tail proved

The coordinates `(α, x) ↦ (ε, Q) = (1-α, x^{1/α} cos γ)`, the strip index
`s(α,x) = ⌈(Q - π/2)/(2π)⌉`, the zeros `(α_k, x_k)` for `k ≥ 401` given by `prop_tail_coord`,
and thm:main in which only the computer-assisted part (prop:cap, `k ≤ 400`, and `x ≤ 3`) and
[CEMY] (`α ≤ 3/5`) remain as hypotheses. -/

open Complex Real Set

namespace PaperVerify.MLTail

open PaperVerify.MLZeros

/-- the zero set `E_α(-ix) = 0`. -/
def Zml (α x : ℝ) : Prop := PaperVerify.Fractional.mittagLeffler α 1 (zc x) = 0

/-- `Q = x^{1/α} cos γ`. -/
noncomputable def Qof (α x : ℝ) : ℝ := x ^ (1 / α) * Real.cos (gam (1 - α))

lemma X_Qof {α x : ℝ} (hα : 3 / 5 ≤ α) (hα1 : α < 1) (hx : 0 < x) : X (1 - α) (Qof α x) = x := by
  have hc := cos_gam_pos (e := 1 - α) (by linarith) (by linarith)
  unfold X Qof
  rw [mul_div_assoc, div_self hc.ne', mul_one, show 1 - (1 - α) = α by ring,
    ← Real.rpow_mul hx.le, one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]

lemma Qof_pos {α x : ℝ} (hα : 3 / 5 ≤ α) (hα1 : α < 1) (hx : 0 < x) : 0 < Qof α x := by
  have hc := cos_gam_pos (e := 1 - α) (by linarith) (by linarith)
  unfold Qof; positivity

lemma Zml_iff {α x : ℝ} (hα : 3 / 5 ≤ α) (hα1 : α < 1) (hx : 0 < x) :
    Zml α x ↔ Zc (1 - α) (Qof α x) := by
  unfold Zml Zc
  rw [X_Qof hα hα1 hx, show 1 - (1 - α) = α by ring]

/-- the strip index. -/
noncomputable def sIdx (α x : ℝ) : ℕ := ⌈(Qof α x - π / 2) / (2 * π)⌉₊

lemma inStrip_ceil {Q : ℝ} (hQ : 0 < Q) : InStrip ⌈(Q - π / 2) / (2 * π)⌉₊ Q := by
  set t := (Q - π / 2) / (2 * π) with ht
  have hπ := Real.pi_pos
  have hQt : Q = 2 * π * t + π / 2 := by rw [ht]; field_simp; ring
  have h1 : t ≤ ⌈t⌉₊ := Nat.le_ceil t
  unfold InStrip
  rcases le_or_gt t 0 with h | h
  · have h0 : ⌈t⌉₊ = 0 := Nat.ceil_eq_zero.2 h
    rw [h0]; push_cast
    constructor <;> nlinarith
  · have h2 : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one h.le
    constructor <;> nlinarith

/-- the tail zeros `(ε_k, Q̂_k)`, `k ≥ 401`. -/
lemma tail_exists {k : ℕ} (hk : 401 ≤ k) :
    ∃ p : ℝ × ℝ, 0 < p.1 ∧ p.1 ≤ 2 / 5 ∧ InStrip k p.2 ∧ Zc p.1 p.2 := by
  obtain ⟨e, Q, h⟩ := (prop_tail_coord hk).1
  exact ⟨(e, Q), h⟩

open Classical in
noncomputable def tz (k : ℕ) : ℝ × ℝ :=
  if h : 401 ≤ k then Classical.choose (tail_exists h) else (1 / 2, 1)

lemma tz_spec {k : ℕ} (hk : 401 ≤ k) :
    0 < (tz k).1 ∧ (tz k).1 ≤ 2 / 5 ∧ InStrip k (tz k).2 ∧ Zc (tz k).1 (tz k).2 := by
  unfold tz; rw [dif_pos hk]; exact Classical.choose_spec (tail_exists hk)

/-- `α_k`, `x_k` for `k ≥ 401`. -/
noncomputable def αT (k : ℕ) : ℝ := 1 - (tz k).1
noncomputable def xT (k : ℕ) : ℝ := X (tz k).1 (tz k).2

/-- **prop:tail in the original coordinates**: for `k ≥ 401` every zero in `S_k` is `(α_k, x_k)`. -/
theorem tail_unique_ax {α x : ℝ} (hα : 3 / 5 ≤ α) (hα1 : α < 1) (hx : 0 < x) (hz : Zml α x)
    (hk : 401 ≤ sIdx α x) : α = αT (sIdx α x) ∧ x = xT (sIdx α x) := by
  set k := sIdx α x
  have hS : InStrip k (Qof α x) := inStrip_ceil (Qof_pos hα hα1 hx)
  have hz' := (Zml_iff hα hα1 hx).1 hz
  obtain ⟨h0, h1, h2, h3⟩ := tz_spec hk
  obtain ⟨he, hQ⟩ := (prop_tail_coord hk).2.1 _ _ _ _ (by linarith) (by linarith) hS hz'
    h0 h1 h2 h3
  refine ⟨?_, ?_⟩
  · unfold αT; linarith
  · unfold xT; rw [← he, ← hQ, X_Qof hα hα1 hx]

theorem tail_zero (k : ℕ) (hk : 401 ≤ k) : Zml (αT k) (xT k) := by
  obtain ⟨-, -, -, h⟩ := tz_spec hk
  unfold Zml αT xT; exact h

theorem tail_mono_ax (k : ℕ) (hk : 401 ≤ k) : αT k < αT (k + 1) := by
  obtain ⟨a0, a1, a2, a3⟩ := tz_spec hk
  obtain ⟨b0, b1, b2, b3⟩ := tz_spec (by omega : 401 ≤ k + 1)
  have := tail_mono hk a0 a1 a2 a3 b0 b1 b2 b3
  unfold αT; linarith

/-- **thm:main** with prop:tail proved. Remaining hypotheses: [CEMY] (`α ≤ 3/5`) and the
computer-assisted prop:cap (`x ≤ 3`, strips `k ≤ 400`, `α_1 < ⋯ < α_400 < α_401`). -/
theorem thm_main {capα capx : ℕ → ℝ}
    (hcemy : ∀ α x, 0 < α → α ≤ 3 / 5 → 0 < x → ¬ Zml α x)
    (hcapa : ∀ α x, 3 / 5 ≤ α → α < 1 → 0 < x → x ≤ 3 → ¬ Zml α x)
    (hcapb : ∀ α x, 3 / 5 ≤ α → α < 1 → 3 ≤ x → Zml α x → sIdx α x ≤ 400 →
      1 ≤ sIdx α x ∧ α = capα (sIdx α x) ∧ x = capx (sIdx α x))
    (hzcap : ∀ k, 1 ≤ k → k ≤ 400 → Zml (capα k) (capx k))
    (hmcap : ∀ k, 1 ≤ k → k < 400 → capα k < capα (k + 1))
    (hjoin : capα 400 < αT 401) :
    let αs := fun k => if k ≤ 400 then capα k else αT k
    let xs := fun k => if k ≤ 400 then capx k else xT k
    (∀ α x, 0 < α → α < 1 → 0 < x → (Zml α x ↔ ∃ k, 1 ≤ k ∧ α = αs k ∧ x = xs k)) ∧
      ∀ k, 1 ≤ k → αs k < αs (k + 1) := by
  intro αs xs
  refine PaperVerify.MLZero.thm_main_assembly (Z := Zml) (s := sIdx) hcemy hcapa ?_ ?_ ?_ ?_ ?_
  · -- strips `k ≤ 401`
    intro α x hα hα1 hx hz hs
    rcases Nat.lt_or_ge (sIdx α x) 401 with h | h
    · obtain ⟨a, b, c⟩ := hcapb α x hα hα1 hx hz (by omega)
      simp only [αs, xs, if_pos (by omega : sIdx α x ≤ 400)]
      exact ⟨a, b, c⟩
    · have he : sIdx α x = 401 := by omega
      obtain ⟨a, b⟩ := tail_unique_ax hα hα1 (by linarith) hz h
      simp only [αs, xs, if_neg (by omega : ¬ sIdx α x ≤ 400)]
      exact ⟨by omega, a, b⟩
  · -- strips `k ≥ 402`
    intro α x hα hα1 hx hz hs
    obtain ⟨a, b⟩ := tail_unique_ax hα hα1 hx hz (by omega)
    simp only [αs, xs, if_neg (by omega : ¬ sIdx α x ≤ 400)]
    exact ⟨a, b⟩
  · intro k hk
    by_cases h : k ≤ 400
    · simp only [αs, xs, if_pos h]; exact hzcap k hk h
    · simp only [αs, xs, if_neg h]; exact tail_zero k (by omega)
  · intro k hk hk4
    rcases Nat.lt_or_ge k 400 with h | h
    · simp only [αs, if_pos (by omega : k ≤ 400), if_pos (by omega : k + 1 ≤ 400)]
      exact hmcap k hk h
    · have : k = 400 := by omega
      subst this
      simp only [αs, if_pos (le_refl 400), if_neg (by norm_num : ¬ 400 + 1 ≤ 400)]
      exact hjoin
  · intro k hk
    simp only [αs, if_neg (by omega : ¬ k ≤ 400), if_neg (by omega : ¬ k + 1 ≤ 400)]
    exact tail_mono_ax k hk

end PaperVerify.MLTail
