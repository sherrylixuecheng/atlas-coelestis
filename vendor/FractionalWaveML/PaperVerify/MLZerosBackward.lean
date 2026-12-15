import PaperVerify.MLZerosEta

/-! # ML zeros paper, Corollary cor:backward — the analytic ingredients

* From lem:eta: `𝓔(x) → 0` and `x|𝓔(x)|` is eventually bounded.
* If `η_n → ∞`, `𝓔(η_n) ≠ 0` for all `n` and `η 𝓔(η) → ℓ ≠ 0`, then
  `inf_n η_n |𝓔(η_n)| > 0` (this gives the lower constant `C₁` in (eq:wp)). -/

open Filter Topology Real

namespace PaperVerify.MLZeros

/-- Positivity of `inf_n η_n |𝓔(η_n)|`. -/
theorem inf_pos_of_tendsto {𝓔 : ℝ → ℂ} {ℓ : ℂ} (hℓ : ℓ ≠ 0)
    (hlim : Tendsto (fun x : ℝ => (x : ℂ) * 𝓔 x) atTop (𝓝 ℓ))
    {η : ℕ → ℝ} (hη : Tendsto η atTop atTop) (hpos : ∀ n, 0 < η n) (hne : ∀ n, 𝓔 (η n) ≠ 0) :
    ∃ ω > 0, ∀ n, ω ≤ η n * ‖𝓔 (η n)‖ := by
  have hn : Tendsto (fun x : ℝ => ‖(x : ℂ) * 𝓔 x‖) atTop (𝓝 ‖ℓ‖) := hlim.norm
  have hev : ∀ᶠ x : ℝ in atTop, ‖ℓ‖ / 2 ≤ ‖(x : ℂ) * 𝓔 x‖ :=
    hn.eventually (Ici_mem_nhds (by have := norm_pos_iff.2 hℓ; linarith : ‖ℓ‖ / 2 < ‖ℓ‖))
  obtain ⟨N, hN⟩ := (hη.eventually hev).exists_forall_of_atTop
  obtain ⟨n0, hn0, hmin⟩ := (Finset.range (N + 1)).exists_min_image
    (fun n => η n * ‖𝓔 (η n)‖) ⟨0, by simp⟩
  have hpos0 : 0 < η n0 * ‖𝓔 (η n0)‖ := mul_pos (hpos n0) (norm_pos_iff.2 (hne n0))
  refine ⟨min (‖ℓ‖ / 2) (η n0 * ‖𝓔 (η n0)‖), lt_min (by have := norm_pos_iff.2 hℓ; linarith)
    hpos0, fun n => ?_⟩
  rcases le_or_gt N n with h | h
  · have h' : ‖ℓ‖ / 2 ≤ ‖((η n : ℝ) : ℂ) * 𝓔 (η n)‖ := hN n h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos n).le] at h'
    exact (min_le_left _ _).trans h'
  · exact (min_le_right _ _).trans (hmin n (Finset.mem_range.2 (by omega)))

/-- From lem:eta: `𝓔(x) → 0`. -/
theorem tendsto_zero_of_mul_tendsto {𝓔 : ℝ → ℂ} {ℓ : ℂ}
    (hlim : Tendsto (fun x : ℝ => (x : ℂ) * 𝓔 x) atTop (𝓝 ℓ)) :
    Tendsto 𝓔 atTop (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ => ((x : ℂ))⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_inv_atTop_zero.congr' ?_)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp [abs_of_pos hx]
  have := hinv.mul hlim
  rw [zero_mul] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  field_simp

/-- **cor:backward ingredient, unconditional on the zero set**: for `1/2 < α < 1`, under the Hankel
representation, `𝓔(x) → 0`, and `inf_n η_n|𝓔(η_n)| > 0` whenever no `η_n` is a zero. -/
theorem backward_ingredients {α : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (𝓔 : ℝ → ℂ)
    (hrep : ∀ x : ℝ, 0 < x → 𝓔 x = (1 / α : ℂ) * Complex.exp (wexp α x) +
      -((Real.sin (π * α) / π : ℝ) : ℂ) *
        ∫ r in Set.Ioi (0:ℝ), ((Real.exp (-r) * r ^ (α - 1) : ℝ) : ℂ) * ((⟨0, -x⟩ : ℂ) / Dr α x r))
    {η : ℕ → ℝ} (hη : Tendsto η atTop atTop) (hpos : ∀ n, 0 < η n) (hne : ∀ n, 𝓔 (η n) ≠ 0) :
    Tendsto 𝓔 atTop (𝓝 0) ∧ ∃ ω > 0, ∀ n, ω ≤ η n * ‖𝓔 (η n)‖ := by
  have hl := lem_eta hα hα1 𝓔 hrep
  have hG : (Real.Gamma (1 - α) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hℓ : -Complex.I / (Real.Gamma (1 - α) : ℂ) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hG
  exact ⟨tendsto_zero_of_mul_tendsto hl, inf_pos_of_tendsto hℓ hl hη hpos hne⟩

end PaperVerify.MLZeros
