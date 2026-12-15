/-
  虚轴零点论文 Lemma `lem:mono`（完整版）

  坐标：ε = 1 - α，γ(ε) = πε/(2α)，x = (Q/cos γ)^α，
      h(ε, Q) = Q tan γ - log(Γ(ε) x / α)。
  对 ε ∈ (0, 2/5]、Q ≥ 2：
      ∂_ε h = πQ sec²γ/(2α²) - ψ(ε) + log ρ - (π/(2α)) tan γ - 1/α ≥ πQ/2 - 3 > 0，
  其中 ρ = Q/cos γ，ψ = (log Γ)'。

  之前的 `mono_core` 只证明了不等式部分；这里补上对 ε 的求导公式，
  并用 `deriv_logGamma_neg`（ψ < 0 于 (0,1]）完成整个引理。
-/
import PaperVerify.MLImaginaryZeros
import PaperVerify.Fractional.MLSpecial

open Real Filter Topology Set

namespace PaperVerify.MLZeros

/-- `γ(ε) = πε/(2(1-ε))`。 -/
noncomputable def gam (e : ℝ) : ℝ := π * e / (2 * (1 - e))

/-- `h(ε, Q) = Q tan γ - log(Γ(ε) x / α)`，`α = 1 - ε`，`x = (Q / cos γ)^α`。 -/
noncomputable def hfun (Q e : ℝ) : ℝ :=
  Q * Real.tan (gam e) - Real.log (Real.Gamma e * (Q / Real.cos (gam e)) ^ (1 - e) / (1 - e))

lemma hasDerivAt_gam {e : ℝ} (he : e ≠ 1) :
    HasDerivAt gam (π / (2 * (1 - e) ^ 2)) e := by
  have h1 : HasDerivAt (fun x : ℝ => π * x) (π * 1) e := (hasDerivAt_id' e).const_mul π
  have h2 : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (2 * (0 - 1)) e :=
    ((hasDerivAt_const e (1:ℝ)).sub (hasDerivAt_id' e)).const_mul 2
  have hne : 2 * (1 - e) ≠ 0 := by
    intro h; apply he; linarith
  have := h1.div h2 hne
  unfold gam
  convert this using 1
  have : (1 - e) ≠ 0 := by intro h; apply he; linarith
  field_simp
  ring

lemma gam_mem {e : ℝ} (he0 : 0 < e) (he1 : e < 1 / 2) : 0 < gam e ∧ gam e < π / 2 := by
  unfold gam
  have h1e : 0 < 1 - e := by linarith
  constructor
  · exact div_pos (mul_pos Real.pi_pos he0) (by linarith)
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]

/-- **Lemma `lem:mono`**：`∂_ε h(ε, Q) ≥ πQ/2 - 3 > 0`（0 < ε ≤ 2/5，Q ≥ 2）。 -/
theorem lem_mono {Q ε : ℝ} (hQ : 2 ≤ Q) (hε0 : 0 < ε) (hε1 : ε ≤ 2 / 5) :
    π / 2 * Q - 3 ≤ deriv (hfun Q) ε ∧ 0 < π / 2 * Q - 3 := by
  have hεh : ε < 1 / 2 := by linarith
  have hα : 0 < 1 - ε := by linarith
  set g := gam ε with hg
  obtain ⟨hg0, hg1⟩ := gam_mem hε0 hεh
  have hcos : 0 < Real.cos g := Real.cos_pos_of_mem_Ioo ⟨by linarith, hg1⟩
  have hsin : 0 ≤ Real.sin g := Real.sin_nonneg_of_nonneg_of_le_pi hg0.le (by linarith)
  have hQ0 : 0 < Q := by linarith
  set gp := π / (2 * (1 - ε) ^ 2) with hgp
  have hgd : HasDerivAt gam gp ε := hasDerivAt_gam (by linarith)
  -- 各部分的导数
  have htan : HasDerivAt (fun e => Real.tan (gam e)) (1 / Real.cos g ^ 2 * gp) ε :=
    HasDerivAt.comp (h₂ := Real.tan) ε (Real.hasDerivAt_tan (x := gam ε) hcos.ne') hgd
  set ψ := deriv (fun y => Real.log (Real.Gamma y)) ε with hψ
  have hΓd : HasDerivAt (fun e => Real.log (Real.Gamma e)) ψ ε :=
    (((Real.hasDerivAt_Gamma_of_pos hε0).differentiableAt).log
      (Real.Gamma_pos_of_pos hε0).ne').hasDerivAt
  have hcd : HasDerivAt (fun e => Real.cos (gam e)) (-Real.sin g * gp) ε :=
    HasDerivAt.comp (h₂ := Real.cos) ε (Real.hasDerivAt_cos (gam ε)) hgd
  have hqd : HasDerivAt (fun e => Q / Real.cos (gam e))
      ((0 * Real.cos g - Q * (-Real.sin g * gp)) / Real.cos g ^ 2) ε :=
    (hasDerivAt_const ε Q).div hcd hcos.ne'
  have hqpos : 0 < Q / Real.cos g := div_pos hQ0 hcos
  have hlq : HasDerivAt (fun e => Real.log (Q / Real.cos (gam e)))
      ((0 * Real.cos g - Q * (-Real.sin g * gp)) / Real.cos g ^ 2 / (Q / Real.cos g)) ε :=
    hqd.log hqpos.ne'
  have hprod : HasDerivAt (fun e => (1 - e) * Real.log (Q / Real.cos (gam e)))
      ((0 - 1) * Real.log (Q / Real.cos g)
        + (1 - ε) * ((0 * Real.cos g - Q * (-Real.sin g * gp)) / Real.cos g ^ 2
          / (Q / Real.cos g))) ε :=
    ((hasDerivAt_const ε (1:ℝ)).sub (hasDerivAt_id' ε)).mul hlq
  have hl1 : HasDerivAt (fun e => Real.log (1 - e)) ((0 - 1) / (1 - ε)) ε :=
    ((hasDerivAt_const ε (1:ℝ)).sub (hasDerivAt_id' ε)).log hα.ne'
  have hH := (((htan.const_mul Q).sub hΓd).sub hprod).add hl1
  -- h 在 ε 附近的展开形式
  have heq : hfun Q =ᶠ[𝓝 ε] fun e => Q * Real.tan (gam e) - Real.log (Real.Gamma e)
      - (1 - e) * Real.log (Q / Real.cos (gam e)) + Real.log (1 - e) := by
    filter_upwards [Ioo_mem_nhds hε0 hεh] with e he
    obtain ⟨hge0, hge1⟩ := gam_mem he.1 he.2
    have hce : 0 < Real.cos (gam e) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hge1⟩
    have hΓe : 0 < Real.Gamma e := Real.Gamma_pos_of_pos he.1
    have hqe : 0 < Q / Real.cos (gam e) := div_pos hQ0 hce
    have h1e : 0 < 1 - e := by linarith [he.2]
    unfold hfun
    rw [Real.log_div (mul_pos hΓe (Real.rpow_pos_of_pos hqe _)).ne' h1e.ne',
      Real.log_mul hΓe.ne' (Real.rpow_pos_of_pos hqe _).ne', Real.log_rpow hqe]
    ring
  have hD := hH.congr_of_eventuallyEq heq
  rw [hD.deriv]
  -- 化成 mono_core 的形式
  have hsec : 1 / Real.cos g ^ 2 = 1 + Real.tan g ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    have : Real.cos g ^ 2 ≠ 0 := by positivity
    field_simp
    linarith [Real.sin_sq_add_cos_sq g]
  have hform : Q * (1 / Real.cos g ^ 2 * gp) - ψ
        - ((0 - 1) * Real.log (Q / Real.cos g)
          + (1 - ε) * ((0 * Real.cos g - Q * (-Real.sin g * gp)) / Real.cos g ^ 2
            / (Q / Real.cos g))) + (0 - 1) / (1 - ε)
      = π * Q * (1 + Real.tan g ^ 2) / (2 * (1 - ε) ^ 2) + (-ψ) + Real.log (Q / Real.cos g)
        - π / (2 * (1 - ε)) * Real.tan g - 1 / (1 - ε) := by
    rw [hsec, hgp]
    have hc : Real.cos g ≠ 0 := hcos.ne'
    have h1 : (1 - ε) ≠ 0 := hα.ne'
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    ring
  rw [hform]
  have hψneg := (PaperVerify.Fractional.deriv_logGamma_neg hε0 (by linarith)).2
  have hlogρ : 0 ≤ Real.log (Q / Real.cos g) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hcos]
    have := Real.cos_le_one g
    nlinarith
  have htan0 : 0 ≤ Real.tan g := by
    rw [Real.tan_eq_sin_div_cos]; exact div_nonneg hsin hcos.le
  exact mono_core (1 - ε) Q (Real.tan g) (-ψ) (Real.log (Q / Real.cos g))
    (by linarith) (by linarith) hQ htan0 (by linarith) hlogρ

end PaperVerify.MLZeros
