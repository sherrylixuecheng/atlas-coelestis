import PaperVerify.MLTailRect

/-! # The modulus function `h(ε,Q) = Q tan γ - log(Γ(ε)x/α)` on the rectangle

* `hfun_mono`: `h(ε₁,Q) - h(ε₂,Q) ≥ (πQ/2 - 3)(ε₁ - ε₂)` (lem:mono + mean value theorem);
* `hfun_lip_Q`: `|h(ε,Q₁) - h(ε,Q₂)| ≤ (1.6ε + 1/b)|Q₁ - Q₂|`;
* `continuousOn_hfun`: joint continuity. -/

open Real Set Filter Topology

namespace PaperVerify.MLTail

open PaperVerify.MLZeros

lemma hfun_eq {Q e : ℝ} (hQ : 0 < Q) (he0 : 0 < e) (he1 : e < 1 / 2) :
    hfun Q e = Q * Real.tan (gam e) - Real.log (Real.Gamma e)
      - (1 - e) * Real.log (Q / Real.cos (gam e)) + Real.log (1 - e) := by
  obtain ⟨hge0, hge1⟩ := gam_mem he0 he1
  have hce : 0 < Real.cos (gam e) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hge1⟩
  have hΓe : 0 < Real.Gamma e := Real.Gamma_pos_of_pos he0
  have hqe : 0 < Q / Real.cos (gam e) := div_pos hQ hce
  have h1e : 0 < 1 - e := by linarith
  unfold hfun
  rw [Real.log_div (mul_pos hΓe (Real.rpow_pos_of_pos hqe _)).ne' h1e.ne',
    Real.log_mul hΓe.ne' (Real.rpow_pos_of_pos hqe _).ne', Real.log_rpow hqe]
  ring

lemma differentiableAt_hfun {Q e : ℝ} (hQ : 0 < Q) (he0 : 0 < e) (he1 : e < 1 / 2) :
    DifferentiableAt ℝ (hfun Q) e := by
  obtain ⟨hge0, hge1⟩ := gam_mem he0 he1
  have hce : 0 < Real.cos (gam e) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hge1⟩
  have hg : DifferentiableAt ℝ gam e := (hasDerivAt_gam (by linarith)).differentiableAt
  have htan : DifferentiableAt ℝ (fun e => Real.tan (gam e)) e :=
    (Real.hasDerivAt_tan hce.ne').differentiableAt.comp e hg
  have hΓ : DifferentiableAt ℝ (fun e => Real.log (Real.Gamma e)) e :=
    (differentiableAt_Gamma_pos he0).log (Real.Gamma_pos_of_pos he0).ne'
  have hcos : DifferentiableAt ℝ (fun e => Real.cos (gam e)) e :=
    Real.differentiableAt_cos.comp e hg
  have hlq : DifferentiableAt ℝ (fun e => Real.log (Q / Real.cos (gam e))) e :=
    ((differentiableAt_const Q).div hcos hce.ne').log (div_pos hQ hce).ne'
  have hl1 : DifferentiableAt ℝ (fun e : ℝ => Real.log (1 - e)) e :=
    ((differentiableAt_const 1).sub differentiableAt_id).log (by simp; linarith)
  have hD : DifferentiableAt ℝ (fun e => Q * Real.tan (gam e) - Real.log (Real.Gamma e)
      - (1 - e) * Real.log (Q / Real.cos (gam e)) + Real.log (1 - e)) e :=
    ((((differentiableAt_const Q).mul htan).sub hΓ).sub
      (((differentiableAt_const 1).sub differentiableAt_id).mul hlq)).add hl1
  refine hD.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds he0 he1] with x hx
  exact hfun_eq hQ hx.1 hx.2

/-- lem:mono integrated: `h` increases in `ε` at rate `≥ πQ/2 - 3`. -/
theorem hfun_mono {Q a₁ a₂ : ℝ} (hQ : 2 ≤ Q) (ha1 : 0 < a₁) (ha2 : a₂ ≤ 2 / 5) {e₁ e₂ : ℝ}
    (h1 : e₁ ∈ Icc a₁ a₂) (h2 : e₂ ∈ Icc a₁ a₂) (hle : e₂ ≤ e₁) :
    (π / 2 * Q - 3) * (e₁ - e₂) ≤ hfun Q e₁ - hfun Q e₂ := by
  have hdiff : ∀ e ∈ Icc a₁ a₂, DifferentiableAt ℝ (hfun Q) e := fun e he =>
    differentiableAt_hfun (by linarith) (by linarith [he.1]) (by linarith [he.2])
  refine (convex_Icc a₁ a₂).mul_sub_le_image_sub_of_le_deriv
    (fun e he => (hdiff e he).continuousAt.continuousWithinAt)
    (fun e he => (hdiff e (interior_subset he)).differentiableWithinAt)
    (fun e he => ?_) e₂ h2 e₁ h1 hle
  have he := interior_subset he
  exact (lem_mono hQ (by linarith [he.1]) (by linarith [he.2])).1

lemma abs_log_sub_le {b Q₁ Q₂ : ℝ} (hb : 0 < b) (h1 : b ≤ Q₁) (h2 : b ≤ Q₂) :
    |Real.log Q₁ - Real.log Q₂| ≤ |Q₁ - Q₂| / b := by
  have hQ1 : 0 < Q₁ := by linarith
  have hQ2 : 0 < Q₂ := by linarith
  have a := Real.log_le_sub_one_of_pos (div_pos hQ1 hQ2)
  have b' := Real.log_le_sub_one_of_pos (div_pos hQ2 hQ1)
  rw [Real.log_div hQ1.ne' hQ2.ne'] at a
  rw [Real.log_div hQ2.ne' hQ1.ne'] at b'
  have e1 : Q₁ / Q₂ - 1 = (Q₁ - Q₂) / Q₂ := by field_simp
  have e2 : Q₂ / Q₁ - 1 = (Q₂ - Q₁) / Q₁ := by field_simp
  rw [e1] at a; rw [e2] at b'
  have c1 : (Q₁ - Q₂) / Q₂ ≤ |Q₁ - Q₂| / b := by
    calc (Q₁ - Q₂) / Q₂ ≤ |Q₁ - Q₂| / Q₂ := by gcongr; exact le_abs_self _
      _ ≤ |Q₁ - Q₂| / b := by gcongr
  have c2 : (Q₂ - Q₁) / Q₁ ≤ |Q₁ - Q₂| / b := by
    calc (Q₂ - Q₁) / Q₁ ≤ |Q₁ - Q₂| / Q₁ := by gcongr; rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ |Q₁ - Q₂| / b := by gcongr
  rw [abs_le]; constructor <;> linarith

theorem hfun_lip_Q {e b Q₁ Q₂ : ℝ} (he0 : 0 < e) (he : e ≤ 0.01) (hb : 0 < b) (h1 : b ≤ Q₁)
    (h2 : b ≤ Q₂) : |hfun Q₁ e - hfun Q₂ e| ≤ (1.6 * e + 1 / b) * |Q₁ - Q₂| := by
  have hc := cos_gam_ge he0.le he
  rw [hfun_eq (by linarith) he0 (by linarith), hfun_eq (by linarith) he0 (by linarith)]
  rw [Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
  have ht := tan_gam_le he0.le he
  have ht0 : 0 ≤ Real.tan (gam e) := by have := tan_gam_ge he0.le he; nlinarith [Real.pi_pos]
  have hl := abs_log_sub_le hb h1 h2
  have e1 : Q₁ * Real.tan (gam e) - Real.log (Real.Gamma e) -
        (1 - e) * (Real.log Q₁ - Real.log (Real.cos (gam e))) + Real.log (1 - e) -
      (Q₂ * Real.tan (gam e) - Real.log (Real.Gamma e) -
        (1 - e) * (Real.log Q₂ - Real.log (Real.cos (gam e))) + Real.log (1 - e)) =
      (Q₁ - Q₂) * Real.tan (gam e) - (1 - e) * (Real.log Q₁ - Real.log Q₂) := by ring
  rw [e1]
  calc _ ≤ |(Q₁ - Q₂) * Real.tan (gam e)| + |(1 - e) * (Real.log Q₁ - Real.log Q₂)| :=
        abs_sub _ _
    _ = |Q₁ - Q₂| * Real.tan (gam e) + (1 - e) * |Real.log Q₁ - Real.log Q₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - e)]
    _ ≤ |Q₁ - Q₂| * (1.6 * e) + 1 * (|Q₁ - Q₂| / b) := by
        gcongr
        · linarith
    _ = (1.6 * e + 1 / b) * |Q₁ - Q₂| := by ring

theorem continuousOn_hfun {a₁ a₂ b₁ b₂ : ℝ} (ha1 : 0 < a₁) (ha2 : a₂ < 1 / 2) (hb1 : 0 < b₁) :
    ContinuousOn (fun p : ℝ × ℝ => hfun p.2 p.1) (Icc a₁ a₂ ×ˢ Icc b₁ b₂) := by
  intro p hp
  have he0 : 0 < p.1 := lt_of_lt_of_le ha1 hp.1.1
  have he1 : p.1 < 1 / 2 := lt_of_le_of_lt hp.1.2 ha2
  have hQ0 : 0 < p.2 := lt_of_lt_of_le hb1 hp.2.1
  obtain ⟨hge0, hge1⟩ := gam_mem he0 he1
  have hce : 0 < Real.cos (gam p.1) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hge1⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hfst : ContinuousAt (fun q : ℝ × ℝ => q.1) p := continuousAt_fst
  have hsnd : ContinuousAt (fun q : ℝ × ℝ => q.2) p := continuousAt_snd
  have hg : ContinuousAt (fun q : ℝ × ℝ => gam q.1) p := by
    unfold gam
    exact (continuousAt_const.mul hfst).div (continuousAt_const.mul (continuousAt_const.sub hfst))
      (by simp; linarith)
  have htan : ContinuousAt (fun q : ℝ × ℝ => Real.tan (gam q.1)) p :=
    ContinuousAt.comp (g := Real.tan) (Real.hasDerivAt_tan hce.ne').continuousAt hg
  have hcos : ContinuousAt (fun q : ℝ × ℝ => Real.cos (gam q.1)) p :=
    Real.continuous_cos.continuousAt.comp hg
  have hΓ : ContinuousAt (fun q : ℝ × ℝ => Real.Gamma q.1) p :=
    ContinuousAt.comp (g := Real.Gamma) (differentiableAt_Gamma_pos he0).continuousAt hfst
  have hbase : ContinuousAt (fun q : ℝ × ℝ => q.2 / Real.cos (gam q.1)) p :=
    hsnd.div hcos hce.ne'
  have hexp : ContinuousAt (fun q : ℝ × ℝ => 1 - q.1) p := continuousAt_const.sub hfst
  have hrp : ContinuousAt (fun q : ℝ × ℝ => (q.2 / Real.cos (gam q.1)) ^ (1 - q.1)) p :=
    hbase.rpow hexp (Or.inl (div_pos hQ0 hce).ne')
  have hin : ContinuousAt (fun q : ℝ × ℝ =>
      Real.Gamma q.1 * (q.2 / Real.cos (gam q.1)) ^ (1 - q.1) / (1 - q.1)) p :=
    (hΓ.mul hrp).div hexp (by simp; linarith)
  have hlog := hin.log (by
    have := Real.Gamma_pos_of_pos he0
    have := Real.rpow_pos_of_pos (div_pos hQ0 hce) (1 - p.1)
    have : 0 < 1 - p.1 := by linarith
    positivity)
  exact (hsnd.mul htan).sub hlog

end PaperVerify.MLTail
