module

public import CyclicDualPhos.CapsTail

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Build
open Complex Filter Topology
open CyclicDualPhos.Caps

/-- Compressed certificate for a finite cycle. A triple feeds three paths,
a chain of fresh matched pairs joins paths one and three, and singletons
return every path to the next input. All helpers have u=1 and loading r. -/
def unstableCycle (r R : ℝ) : Prop :=
  ∃ x l t σ : ℝ, ∃ v w : ℂ, ∃ n : ℕ, ∃ B : ℝ, ∃ a c : ℂ,
    0 < x ∧ x < 1 ∧ 0 < l ∧ 0 < t ∧ 0 < σ ∧ 0 < n ∧ 0 < B ∧
    let s := shift σ
    let q := triple x r R l t v w s
    q.1 ≠ 0 ∧ q.2 ≠ 0 ∧
    lag (2 + r) B 1 s ^ n * (a + c) = v + w ∧
    lag 2 B 1 s ^ n * (a - c) = v - w ∧
    tailFits r s (a / q.2) ∧ tailFits r s (w / q.2) ∧ tailFits r s (c / q.1)


private def pair (v w P M : ℂ) : ℂ × ℂ :=
  (((v + w) / P + (v - w) / M) / 2, ((v + w) / P - (v - w) / M) / 2)

private theorem swap {r : ℝ} (hr : 0 < r) (v w : ℂ) (U V : ℝ)
    (hu : U < ‖w‖) (hv : V < ‖v‖) :
    ∃ n : ℕ, ∃ B : ℝ, 0 < n ∧ 0 < B ∧
      let P := lag (2 + r) B 1 I ^ n
      let M := lag 2 B 1 I ^ n
      P ≠ 0 ∧ M ≠ 0 ∧ U < ‖(pair v w P M).1‖ ∧ V < ‖(pair v w P M).2‖ := by
  let b := Real.pi / r
  have hb : 0 < b := div_pos Real.pi_pos hr
  let E := Complex.exp (↑(2 * b) * I)
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hE' : ‖E‖ = 1 := norm_exp_ofReal_mul_I _
  have h : Complex.exp (↑((2 + r) * b) * I) = -E := by
    rw [show (2 + r) * b = 2 * b + Real.pi by unfold b; field_simp]
    rw [ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hP := lag_limit (2 + r) b
  rw [h] at hP
  have hM := lag_limit 2 b
  have hplus := (tendsto_const_nhds (x := v + w)).div hP (neg_ne_zero.mpr hE)
  have hminus := (tendsto_const_nhds (x := v - w)).div hM hE
  have ha := (hplus.add hminus).div_const (2:ℂ)
  have hc := (hplus.sub hminus).div_const (2:ℂ)
  have ea : ( (v + w) / (-E) + (v - w) / E ) / 2 = -w / E := by ring
  have ec : ( (v + w) / (-E) - (v - w) / E ) / 2 = -v / E := by ring
  change Tendsto _ _ (𝓝 (((v + w) / (-E) + (v - w) / E) / 2)) at ha
  change Tendsto _ _ (𝓝 (((v + w) / (-E) - (v - w) / E) / 2)) at hc
  rw [ea] at ha
  rw [ec] at hc
  have h1 : U < ‖-w / E‖ := by simpa [norm_div, hE'] using hu
  have h2 : V < ‖-v / E‖ := by simpa [norm_div, hE'] using hv
  obtain ⟨n, hn, hp, hm, h₁, h₂⟩ := ((eventually_gt_atTop 0).and
    ((hP.eventually_ne (neg_ne_zero.mpr hE)).and ((hM.eventually_ne hE).and
    ((ha.norm.eventually (lt_mem_nhds h1)).and (hc.norm.eventually (lt_mem_nhds h2)))))).exists
  exact ⟨n, b / n, hn, by positivity, hp, hm, h₁, h₂⟩

private theorem fit {r : ℝ} (hr : 0 < r) {f g : ℝ → ℂ}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (hz : g 0 ≠ 0) (hm : ‖g 0‖ < ‖f 0‖) :
    ∀ᶠ σ : ℝ in 𝓝 0, tailFits r (shift σ) (f σ / g σ) := by
  apply tail_closure (z := fun σ => f σ / g σ) hr (hf.div hg hz)
  rw [norm_div]
  exact (one_lt_div (norm_pos_iff.mpr hz)).mpr hm

private theorem pair_eq (v w P M : ℂ) (hp : P ≠ 0) (hm : M ≠ 0) :
    P * ((pair v w P M).1 + (pair v w P M).2) = v + w ∧
    M * ((pair v w P M).1 - (pair v w P M).2) = v - w := by
  simp only [pair]
  constructor <;> field_simp <;> ring

theorem close_gain {r R x : ℝ} (hr : 0 < r) (hR : 1 ≤ R)
    (hx : 0 < x) (hx' : x < 1) (hf : ¬ passes r R x) :
    unstableCycle r R := by
  obtain ⟨l, t, v, w, hl, ht, ⟨hQ, hv⟩, ⟨hT, hw⟩⟩ := triple_gain hr hR hx hx' hf
  obtain ⟨n, B, hn, hB, hP, hM, hu, hc⟩ := swap hr v w _ _ hw hv
  let q := fun σ => triple x r R l t v w (shift σ)
  let P := fun σ => lag (2 + r) B 1 (shift σ)^n
  let M := fun σ => lag 2 B 1 (shift σ)^n
  let W := fun σ => pair v w (P σ) (M σ)
  have hs : shift 0 = I := by simp [shift]
  have cp : ContinuousAt P 0 := by unfold P lag shift; fun_prop
  have cm : ContinuousAt M 0 := by unfold M lag shift; fun_prop
  have cq : ContinuousAt q 0 := by unfold q triple feed shift; fun_prop
  have p0 : P 0 ≠ 0 := by unfold P; rw [hs]; exact hP
  have m0 : M 0 ≠ 0 := by unfold M; rw [hs]; exact hM
  have ct : ContinuousAt W 0 := by
    unfold W pair
    fun_prop (disch := first | exact p0 | exact m0 | norm_num)
  have q1 : (q 0).1 ≠ 0 := by unfold q; rw [hs]; exact hQ
  have q2 : (q 0).2 ≠ 0 := by unfold q; rw [hs]; exact hT
  have h1 : ‖(q 0).2‖ < ‖(W 0).1‖ := by unfold q W P M; rw [hs]; exact hu
  have h2 : ‖(q 0).2‖ < ‖w‖ := by unfold q; rw [hs]; exact hw
  have h3 : ‖(q 0).1‖ < ‖(W 0).2‖ := by unfold q W P M; rw [hs]; exact hc
  have e1 := fit hr ct.fst cq.snd q2 h1
  have e2 := fit hr (continuousAt_const (y := w)) cq.snd q2 h2
  have e3 := fit hr ct.snd cq.fst q1 h3
  have hev := (cp.eventually_ne p0).and ((cm.eventually_ne m0).and
    ((cq.fst.eventually_ne q1).and ((cq.snd.eventually_ne q2).and (e1.and (e2.and e3)))))
  have hright : ∀ᶠ σ : ℝ in 𝓝[>] (0:ℝ), 0 < σ := self_mem_nhdsWithin
  obtain ⟨σ, hσ, hp, hm, ha, hb, f1, f2, f3⟩ :=
    (hright.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨ha', hb'⟩ := pair_eq v w (P σ) (M σ) hp hm
  exact ⟨x, l, t, σ, v, w, n, B, (W σ).1, (W σ).2, hx, hx', hl, ht, hσ, hn, hB,
    ha, hb, ha', hb', f1, f2, f3⟩

end CyclicDualPhos.Build
end

