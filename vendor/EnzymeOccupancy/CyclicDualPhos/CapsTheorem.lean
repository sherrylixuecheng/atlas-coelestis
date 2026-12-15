module

public import CyclicDualPhos.CapsClosure
public import CyclicDualPhos.CapsNetwork

set_option linter.style.header false
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Build
open Complex CyclicDualPhos.Energy CyclicDualPhos.Caps

/-- Fresh singletons in order from input to output, loading r and u = 1. -/
inductive PrivatePath (r : ℝ) (s : ℂ) : ℂ → ℂ → Prop where
  | nil (z : ℂ) : PrivatePath r s z z
  | step {z y : ℂ} {B t : ℝ} (hB : 0 < B) (ht : 0 < t)
      (p : PrivatePath r s z y) :
      PrivatePath r s
        (feed s (2*B) (1/(4*(1+t))) (r/2) z ((((2*B : ℝ) : ℂ) : ℂ)*z)) y

/-- Each step is one fresh enzyme with one use on each of two lanes.
Both occurrences have the same time B, u = 1 and t = 1. -/
inductive PairPath (r : ℝ) (s : ℂ) : ℂ → ℂ → ℂ → ℂ → Prop where
  | nil (z y : ℂ) : PairPath r s z y z y
  | step {a b z y : ℂ} {B : ℝ} (hB : 0 < B) (p : PairPath r s a b z y) :
      PairPath r s
        (feed s (2*B) (1/8) (r/4) a ((((2*B : ℝ) : ℂ) : ℂ)*(a+b)))
        (feed s (2*B) (1/8) (r/4) b ((((2*B : ℝ) : ℂ) : ℂ)*(a+b))) z y

/-- One triple, followed by three nonempty paths returning to the next
occurrence. Each terminal is a fresh singleton. -/
def returnPath (r : ℝ) (s a q : ℂ) : Prop :=
  ∃ B t : ℝ, 0 < B ∧ 0 < t ∧ PrivatePath r s a
    (feed s (2*B) (1/(4*(1+t))) (r/2) q ((((2*B : ℝ) : ℂ) : ℂ)*q))

def physicalWitness (r R : ℝ) : Prop :=
  ∃ x l t σ : ℝ, ∃ v w a c : ℂ,
    0 < x ∧ x < 1 ∧ 0 < l ∧ 0 < t ∧ 0 < σ ∧
    let s := shift σ
    let q := triple x r R l t v w s
    (v ≠ 0 ∨ w ≠ 0) ∧ PairPath r s v w a c ∧
    returnPath r s a q.2 ∧ returnPath r s w q.2 ∧ returnPath r s c q.1


private theorem single (r B t : ℝ) (s z : ℂ) :
    feed s (2 * B) (1 / (4 * (1 + t))) (r / 2) z (((2 * B:ℝ):ℂ) * z) =
      lag (2 + r) B t s * z := by
  unfold feed lag
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem singles {r B : ℝ} (s z : ℂ) (hB : 0 < B) (n : ℕ) :
    PrivatePath r s (lag (2 + r) B 1 s ^ n * z) z := by
  induction n with
  | zero => simpa using PrivatePath.nil (r := r) (s := s) z
  | succ n ih =>
    rw [pow_succ', mul_assoc, ← single]
    exact PrivatePath.step hB one_pos ih

private theorem tail {r : ℝ} {s a q : ℂ} (hq : q ≠ 0) (h : tailFits r s (a / q)) :
    returnPath r s a q := by
  obtain ⟨n, B, C, t, _, hb, hc, ht, he⟩ := h
  refine ⟨C, t, hc, ht, ?_⟩
  rw [single, (div_eq_iff hq).mp he, mul_assoc]
  exact singles s _ hb n

private theorem pairs {r B : ℝ} (s a c : ℂ) (hB : 0 < B) (n : ℕ) :
    ∃ v w : ℂ, PairPath r s v w a c ∧
      v + w = lag (2 + r) B 1 s ^ n * (a + c) ∧ v - w = lag 2 B 1 s ^ n * (a - c) := by
  induction n with
  | zero => exact ⟨a, c, PairPath.nil a c, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨v, w, path, hp, hm⟩ := ih
    refine ⟨_, _, PairPath.step hB path, ?_, ?_⟩
    · rw [pow_succ', mul_assoc, ← hp]
      unfold feed lag
      push_cast
      ring
    · rw [pow_succ', mul_assoc, ← hm]
      unfold feed lag
      push_cast
      ring

private theorem expand {r R : ℝ} (h : unstableCycle r R) : physicalWitness r R := by
  obtain ⟨x, l, t, σ, v, w, n, B, a, c, hx, hx', hl, ht, hσ, _, hB, h1, h2, hp, hm, ha, hw, hc⟩ := h
  obtain ⟨V, W, pp, eq1, eq2⟩ := pairs (r := r) (shift σ) a c hB n
  rw [hp] at eq1
  rw [hm] at eq2
  have he : V = v := by linear_combination eq1 / 2 + eq2 / 2
  have hf : W = w := by linear_combination eq1 / 2 - eq2 / 2
  rw [he, hf] at pp
  refine ⟨x, l, t, σ, v, w, a, c, hx, hx', hl, ht, hσ, ?_, pp, tail h2 ha, tail h2 hw, tail h1 hc⟩
  by_contra! h0
  simp [h0.1, h0.2, triple, feed] at h1

theorem cap_alternative {r R : ℝ} (hr : 0 < r) (hR : 1 ≤ R) :
    ∃! x : ℝ, 0 < x ∧ x < 1 ∧ stationary r x = 0 ∧
      (passes r R x → ∀ (n : ℕ) (f : Fin n → Group) (P : Equiv.Perm (Site n)),
        (∀ i, (f i).admissible r R) → singleCycle f P →
        ∀ s ω : ℝ, 0 ≤ s → 0 ≤ ω → ¬ restrictedMode f P s ω) ∧
      (¬ passes r R x → physicalWitness r R) := by
  obtain ⟨x, ⟨hx, hx', hs⟩, hu⟩ := (caps_decision hr hR).1
  refine ⟨x, ⟨hx, hx', hs, ?_, ?_⟩, ?_⟩
  · intro hc n f P hg hp s ω hs0 hw0
    exact no_closed_mode hr hR hx hx' hs hc hs0 hw0 f P hg hp
  · exact fun hf => expand (close_gain hr hR hx hx' hf)
  · rintro y ⟨hy, hy', he, _⟩
    exact hu y ⟨hy, hy', he⟩

theorem mass_action_port {u B t E J : ℝ} (hu : 0 < u) (hB : 0 < B)
    (ht : 0 < t) (hE : 0 < E) (_hJ : 0 < J) (s y z q : ℂ) :
    let a := (1 + t) / (B * u * E)
    let d := 1 + u
    let β := u / (d^2 * (1 + t))
    let p := u * J * B / (E * d)
    (∃ X : ℂ, s * (B * y) = a * E * X - a * (u * J * B) * z -
      ((1 + t) / B) * (B * y) ∧ q - y = s * (X + B * y)) ↔
      q = feed s (d * B) β p y (d * z) := by
  intro a d β p
  let X₀ := (u:ℂ) * B * y + s * (u:ℂ) * B^2 * y / (1 + (t:ℂ)) + (u:ℂ) * J * B * z / E
  have hU : (u:ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  have hB' : (B:ℂ) ≠ 0 := ofReal_ne_zero.mpr hB.ne'
  have hE' : (E:ℂ) ≠ 0 := ofReal_ne_zero.mpr hE.ne'
  have hT : 1 + (t:ℂ) ≠ 0 := by exact_mod_cast (show (1:ℝ) + t ≠ 0 by positivity)
  have hD : 1 + (u:ℂ) ≠ 0 := by exact_mod_cast (show (1:ℝ) + u ≠ 0 by positivity)
  have hX : s * (B * y) = a * E * X₀ - a * (u * J * B) * z - ((1 + t) / B) * (B * y) := by
    unfold a X₀
    push_cast
    field_simp
    ring
  have hq : feed s (d * B) β p y (d * z) = y + s * (X₀ + B * y) := by
    unfold feed β p d X₀
    push_cast
    field_simp
    ring
  rw [hq]
  constructor
  · rintro ⟨X, he, he'⟩
    have ha : 0 < a := by unfold a; positivity
    have hx : X = X₀ := by
      apply mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.mpr ha.ne') hE')
      linear_combination hX - he
    rw [hx] at he'
    linear_combination he'
  · intro he
    exact ⟨X₀, hX, by rw [he]; ring⟩

end CyclicDualPhos.Build
end

