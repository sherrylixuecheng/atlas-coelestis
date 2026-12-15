module

public import CyclicDualPhos.CapsGain

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Build
open Complex Filter Topology

def shift (σ : ℝ) : ℂ := σ + I

/-- Inverse scalar factor, with u = 1, catalytic time B and
dissociation/catalysis t. m = 2+r for a singleton or common mode. -/
def lag (m B t : ℝ) (s : ℂ) : ℂ :=
  1 + ((m * B : ℝ) : ℂ) * s + ((B^2 / (1 + t) : ℝ) : ℂ) * s^2

/-- One finite chain of distinct single-use enzymes, all at loading r. -/
def tailFits (r : ℝ) (s z : ℂ) : Prop :=
  ∃ n : ℕ, ∃ B C t : ℝ, 0 < n ∧ 0 < B ∧ 0 < C ∧ 0 < t ∧
    z = lag (2 + r) B 1 s ^ n * lag (2 + r) C t s


private def inside (m σ : ℝ) (q : ℂ) : Prop :=
  let d := (q - 1) / shift σ
  0 < d.im ∧ 0 < d.re - σ * d.im ∧ d.im * m^2 < (d.re - σ * d.im)^2

private theorem shift_ne (σ : ℝ) : shift σ ≠ 0 := by
  intro he
  simpa [shift] using congrArg Complex.im he

private theorem solve {m σ : ℝ} {q : ℂ} (hm : 0 < m) (ha : inside m σ q) :
    ∃ C t : ℝ, 0 < C ∧ 0 < t ∧ lag m C t (shift σ) = q := by
  let d := (q - 1) / shift σ
  let a := d.re - σ * d.im
  obtain ⟨hh, hp, he⟩ := ha
  change 0 < d.im at hh
  change 0 < a at hp
  change d.im * m^2 < a^2 at he
  let C := a / m
  have hC : 0 < C := by unfold C; positivity
  have hD : d.im < C^2 := by
    unfold C
    rw [div_pow]
    exact (lt_div_iff₀ (by positivity)).mpr he
  refine ⟨C, C^2 / d.im - 1, hC, sub_pos.mpr ((one_lt_div hh).mpr hD), ?_⟩
  have hc : C^2 / (1 + (C^2 / d.im - 1)) = d.im := by
    rw [add_sub_cancel, div_div_eq_mul_div]
    field_simp
  have hm' : m * C = a := by unfold C; field_simp
  have eq : (a:ℂ) + (d.im:ℂ) * shift σ = d := by
    apply Complex.ext <;> simp [a, shift]; ring
  unfold lag
  rw [hc, hm']
  have hw : d * shift σ = q - 1 := div_mul_cancel₀ _ (shift_ne σ)
  rw [← eq] at hw
  linear_combination hw

private theorem target {m M : ℝ} (hm : 0 < m) (hM : 1 < M) :
    ∃ q : ℂ, ‖q‖=M ∧ inside m 0 q := by
  have h1 : 0 < M^2 - 1 := by nlinarith
  let H := (M^2 - 1) / (m^2 + M^2)
  have hp : 0 < H := by unfold H; positivity
  have he : H * (m^2 + M^2) = M^2 - 1 := div_mul_cancel₀ _ (by positivity)
  have hu : H < 1 := by
    unfold H
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have ht : H * m^2 < M^2 - (1 - H)^2 := by
    nlinarith only [he, mul_pos hp h1, mul_pos hp (sub_pos.mpr hu), hp]
  let a := Real.sqrt (M^2 - (1 - H)^2)
  have hn : 0 < M^2 - (1 - H)^2 := lt_trans (by positivity) ht
  have ha : 0 < a := Real.sqrt_pos.mpr hn
  have hs : a^2 = M^2 - (1 - H)^2 := Real.sq_sqrt hn.le
  refine ⟨⟨1 - H, a⟩, ?_, ?_⟩
  · have hh := Complex.normSq_eq_norm_sq (⟨1 - H, a⟩ : ℂ)
    rw [Complex.normSq_apply] at hh
    dsimp only at hh
    nlinarith [norm_nonneg (⟨1 - H, a⟩ : ℂ)]
  · have eq : ((⟨1 - H, a⟩:ℂ) - 1) / shift 0 = ⟨a, H⟩ := by
      apply (div_eq_iff (shift_ne 0)).mpr
      apply Complex.ext <;> simp [shift]
    unfold inside
    rw [eq]
    simpa using (show 0 < H ∧ 0 < a ∧ H * m^2 < a^2 from ⟨hp, ha, hs.symm ▸ ht⟩)


set_option maxHeartbeats 600000 in
-- Complex coercions in the eventual identity require extra normalization.
theorem lag_limit (m B : ℝ) :
    Tendsto (fun n : ℕ => lag m (B / n) 1 I ^ n) atTop
      (𝓝 (Complex.exp (↑(m * B) * I))) := by
  let g := fun n : ℕ => (↑(m * (B / n)):ℂ) * I + (((B / n)^2 / (1 + 1):ℝ):ℂ) * I^2
  have h : Tendsto (fun n : ℕ => (n:ℂ) * g n) atTop (𝓝 (↑(m * B) * I)) := by
    have hz := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul
      (((B:ℂ)^2 / 2) * I^2)
    have ht := hz.const_add (↑(m * B) * I)
    rw [mul_zero, add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hne : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    unfold g
    push_cast
    field_simp
    ring
  simpa only [lag, g, add_assoc] using Complex.tendsto_one_add_pow_exp_of_tendsto h

private theorem phase {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ θ : ℝ, 0 < θ ∧ Complex.exp ((θ:ℂ) * I) = z := by
  refine ⟨z.arg + 2 * Real.pi, by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos], ?_⟩
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

private theorem preserved {α : Type} {l : Filter α} {m : ℝ} {z : ℂ}
    {f : α → ℂ} {σ : α → ℝ} (hf : Tendsto f l (𝓝 z)) (hs : Tendsto σ l (𝓝 0))
    (h : inside m 0 z) : ∀ᶠ a in l, inside m (σ a) (f a) := by
  have hc : ContinuousAt shift 0 := by unfold shift; fun_prop
  have hd := (hf.sub_const 1).div (hc.tendsto.comp hs) (shift_ne 0)
  have hi := Complex.continuous_im.continuousAt.tendsto.comp hd
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hd
  have ha := hr.sub (hs.mul hi)
  have hh := ((ha.pow 2).sub (hi.mul_const (m^2))).eventually
    (lt_mem_nhds (sub_pos.mpr h.2.2))
  filter_upwards [hi.eventually (lt_mem_nhds h.1), ha.eventually (lt_mem_nhds h.2.1), hh]
    with a h1 h2 h3
  exact ⟨h1, h2, sub_pos.mp h3⟩

theorem tail_closure {r : ℝ} (hr : 0 < r) {z : ℝ → ℂ}
    (hc : ContinuousAt z 0) (hz : 1 < ‖z 0‖) :
    ∀ᶠ σ : ℝ in 𝓝 0, tailFits r (shift σ) (z σ) := by
  let m := 2 + r
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨q, hq, hq'⟩ := target hm hz
  have hne : q ≠ 0 := norm_pos_iff.mp (by rw [hq]; linarith)
  have hnorm : ‖z 0 / q‖ = 1 := by rw [norm_div, hq, div_self (by linarith)]
  obtain ⟨θ, hθ, he⟩ := phase hnorm
  have ht := lag_limit m (θ / m)
  rw [mul_div_cancel₀ _ hm.ne', he] at ht
  have hdiv : z 0 / q ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; norm_num)
  have h0 : z 0 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hl := (tendsto_const_nhds (x := z 0)).div ht hdiv
  rw [div_div_cancel₀ h0] at hl
  obtain ⟨n, hn, hQ, had⟩ := ((eventually_gt_atTop 0).and
    ((ht.eventually_ne hdiv).and (preserved hl tendsto_const_nhds hq'))).exists
  let B := θ / m / n
  have hB : 0 < B := by unfold B; positivity
  let W := fun σ => lag m B 1 (shift σ) ^ n
  have hW : ContinuousAt W 0 := by unfold W lag shift; fun_prop
  have hW0 : W 0 ≠ 0 := by simpa [W, B, shift] using hQ
  have he0 : inside m 0 (z 0 / W 0) := by simpa [W, B, shift] using had
  have hlim := hc.tendsto.div hW.tendsto hW0
  filter_upwards [preserved hlim (show Tendsto (fun σ : ℝ => σ) (𝓝 0) (𝓝 0) from tendsto_id) he0,
    hW.eventually_ne hW0] with σ ho hnz
  obtain ⟨C, t, hC, ht', heq⟩ := solve hm ho
  refine ⟨n, B, C, t, hn, hB, hC, ht', ?_⟩
  change z σ = W σ * lag m C t (shift σ)
  change lag m C t (shift σ) = z σ / W σ at heq
  rw [heq, mul_div_cancel₀ _ hnz]

end CyclicDualPhos.Build
end

