module

public import CyclicDualPhos.CapsFrequency
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

set_option linter.style.header false
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Build
open Complex Filter Topology
open CyclicDualPhos.Caps

/-- Input flux for one occurrence. Z is the sum of scaled output fluxes. -/
def feed (s : ℂ) (L β p : ℝ) (v Z : ℂ) : ℂ :=
  v + s * ((1 + (β:ℂ) * L * s) * L * v + p * Z)

def triple (x r R l t : ℝ) (v w s : ℂ) : ℂ × ℂ :=
  let β := x * (1 - x) / (1 + t)
  let p := x * r / (R + 2)
  let Z := ((R*l:ℝ):ℂ)*v + l*w + l*w
  (feed s (R*l) β (R*p) v Z, feed s l β p w Z)

def strict (z w : ℂ) : Prop := z ≠ 0 ∧ ‖z‖ < ‖w‖


private def first (A B p R e l b : ℝ) :=
  let m := R * ((1 + R * p) * e + R * b * A)
  (-2) * A * m + l^2 * m^2 + (e + R * (A + R * p * (A + 2 * B)) - l^2 * R^2 * b * e)^2 - e^2

private def second (A B p R e l b : ℝ) :=
  let m := R * (e * p + b * B)
  (-2) * (R * B) * m + l^2 * m^2 + (R * (B + p * (A + 2 * B)))^2

private def out (A e l : ℝ) := (A : ℂ) + ↑(e * l) * I

private theorem expansion (A B p R e l b : ℝ) :
    let v := out A e l
    let w := ((R * B:ℝ):ℂ)
    let Z := ((R * l:ℝ):ℂ) * v + l * w + l * w
    normSq (feed I (R * l) b (R * p) v Z) - normSq v = l^2 * first A B p R e l b ∧
      normSq (feed I l b p w Z) - normSq w = l^2 * second A B p R e l b := by
  simp only [Complex.normSq_apply, feed, first, second, out, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, ofReal_re, ofReal_im, I_re, I_im,
    one_re, one_im, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero]
  constructor <;> ring

private theorem base {x r R : ℝ} (hr : 0 < r) (hR : 1 ≤ R) (hx : 0 < x)
    (hx' : x < 1) (hf : ¬ passes r R x) :
    let b := x * (1 - x)
    let p := x * r / (R + 2)
    ∃ A B : ℝ, A + 2 * B = 1 ∧ A ≠ 0 ∧ 0 < B ∧
      ((A + R * p)^2 - 2 * b * A^2) + 2 * ((B + p)^2 - 2 * b * B^2) < 0 := by
  intro b p
  have hb : 4 * b ≤ 1 := by unfold b; nlinarith [sq_nonneg (2 * x - 1)]
  let K := 1 - 2 * b
  have hk : 0 < K := by unfold K; linarith
  have hR0 : 0 < R := by linarith
  have hp : 0 < p := by unfold p; positivity
  let D := (K + (R + 2) * p) / 3
  let A := (D - R * p) / K
  let B := (D - p) / K
  have hs : A + 2 * B = 1 := by
    unfold A B D
    field_simp
    ring
  have hB : 0 < B := by
    apply div_pos _ hk
    unfold D
    linarith only [hk, mul_nonneg (sub_nonneg.mpr hR) hp.le]
  have hn : (K + (R + 2) * p)^2 - 6 * b * ((R * p)^2 + 2 * p^2) < 0 := by
    have hc : (R + 2) * p = x * r := by unfold p; field_simp
    rw [hc]
    apply (mul_lt_mul_iff_right₀ (show 0 < (R + 2)^2 by positivity)).mp
    rw [mul_zero]
    have hf' : (K + x * r)^2 * (R + 2)^2 < 6 * b * (x * r)^2 * (R^2 + 2) := by
      unfold passes at hf
      unfold K b
      linarith only [hf]
    rw [← hc] at hf' ⊢
    linarith only [hf']
  have hd : ((A + R * p)^2 - 2 * b * A^2) + 2 * ((B + p)^2 - 2 * b * B^2) < 0 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 3 * K by positivity)).mp
    rw [mul_zero]
    convert hn using 1
    unfold A B D
    field_simp
    unfold K
    ring
  refine ⟨A, B, hs, ?_, hB, hd⟩
  intro h0
  rw [h0] at hd
  linarith only [hd, sq_nonneg (R * p), sq_nonneg p, mul_pos hB hp,
    mul_pos hk (sq_pos_of_pos hB), show K = 1 - 2 * b from rfl,
    congrArg (fun v : ℝ => v * B^2) (show K = 1 - 2 * b from rfl)]

private theorem split_loss {A B p R b : ℝ} (hp : 0 < p) (hr : 0 < R) (hb : 0 < B)
    (hs : A + 2 * B = 1)
    (hn : ((A + R * p) ^ 2 - 2 * b * A ^ 2) + 2 * ((B + p) ^ 2 - 2 * b * B ^ 2) < 0) :
    ∃ e : ℝ, first A B p R e 0 b < 0 ∧ second A B p R e 0 b < 0 := by
  let F := ((A + R * p) ^ 2 - 2 * b * A ^ 2)
  let G := ((B + p) ^ 2 - 2 * b * B ^ 2)
  let e := (G - F) / (6 * p * B)
  have he : 6 * p * B * e = G - F := by unfold e; field_simp
  have hf : first A B p R e 0 b = R ^ 2 * (F + 4 * e * p * B) := by
    unfold first F
    rw [hs]
    linear_combination -2 * e * R ^ 2 * p * hs
  have hg : second A B p R e 0 b = R ^ 2 * (G - 2 * e * p * B) := by
    unfold second G
    rw [hs]
    ring
  refine ⟨e, ?_, ?_⟩
  · rw [hf]; exact mul_neg_of_pos_of_neg (by positivity) (by change F + 2 * G < 0 at hn; linarith)
  · rw [hg]; exact mul_neg_of_pos_of_neg (by positivity) (by change F + 2 * G < 0 at hn; linarith)

private theorem smaller {z w : ℂ} {l a : ℝ} (hl : 0 < l) (ha : a < 0)
    (hn : z ≠ 0) (he : normSq z - normSq w = l ^ 2 * a) : strict z w := by
  refine ⟨hn, ?_⟩
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at he
  nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hl) ha, norm_nonneg w, norm_nonneg z]

theorem triple_gain {r R x : ℝ} (hr : 0 < r) (hR : 1 ≤ R)
    (hx : 0 < x) (hx' : x < 1) (hf : ¬ passes r R x) :
    ∃ l t : ℝ, ∃ v w : ℂ, 0 < l ∧ 0 < t ∧
      strict (triple x r R l t v w I).1 v ∧ strict (triple x r R l t v w I).2 w := by
  have hR0 : 0 < R := by linarith
  let p := x * r / (R + 2)
  let b := x * (1 - x)
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨A, B, hs, ha, hb, hn⟩ := base hr hR hx hx' hf
  obtain ⟨e, hu, hv⟩ := split_loss hp hR0 hb hs hn
  let f := fun l : ℝ => first A B p R e l (b / (1 + l))
  let g := fun l : ℝ => second A B p R e l (b / (1 + l))
  let q := fun l : ℝ => triple x r R l l (out A e l) ↑(R * B) I
  have cf : ContinuousAt f 0 := by unfold f first; fun_prop (disch := norm_num)
  have cg : ContinuousAt g 0 := by unfold g second; fun_prop (disch := norm_num)
  have cq : ContinuousAt q 0 := by unfold q triple feed out; fun_prop (disch := norm_num)
  have h1 : f 0 < 0 := by simpa [f] using hu
  have h2 : g 0 < 0 := by simpa [g] using hv
  have h3 : (q 0).1 ≠ 0 := by simp [q, triple, feed, out, ha]
  have h4 : (q 0).2 ≠ 0 := by simp [q, triple, feed, hR0.ne', hb.ne']
  have hright : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have he : ∀ᶠ t in 𝓝 (0:ℝ), f t < 0 ∧ g t < 0 ∧ (q t).1 ≠ 0 ∧ (q t).2 ≠ 0 := by
    filter_upwards [cf.eventually (gt_mem_nhds h1), cg.eventually (gt_mem_nhds h2),
      cq.fst.eventually_ne h3, cq.snd.eventually_ne h4] with t h k j m
    exact ⟨h, k, j, m⟩
  obtain ⟨l, hl, hm, hg, hq, ht⟩ := (hright.and (he.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨ea, eb⟩ := expansion A B p R e l (b / (1 + l))
  exact ⟨l, l, out A e l, ↑(R * B), hl, hl, smaller hl hm hq ea, smaller hl hg ht eb⟩

end CyclicDualPhos.Build
end

