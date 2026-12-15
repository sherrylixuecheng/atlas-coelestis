import PaperVerify.MLZeroLog
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # ML zeros paper, §3–4: lem:mono and the uniqueness/existence argument of prop:tail

* `mono_bound`: the algebra of lem:mono (given `ψ(ε) ≤ 0` and `log ρ ≥ 0`).
* `rect_unique`, `rect_exists`: Steps 4 and 5 of prop:tail on the rectangle `Π_k`, for the phase
  function `U = Q - Q_k + Arg(1+δ)` and the modulus function `V = h + log|1+δ|`, from the
  derivative (Lipschitz) bounds of Step 3. Existence is proved with two applications of the
  intermediate value theorem (the implicit function `Q(ε)` of `U = 0` is Lipschitz), instead of the
  Poincaré–Miranda theorem used in the paper. -/

open Set Real

namespace PaperVerify.MLZero

/-- **lem:mono** (algebraic part): for `3/5 ≤ α ≤ 1`, `Q ≥ 2`, `v = tan γ ≥ 0`, `ψ(ε) ≤ 0`,
`log ρ ≥ 0`: `πQ(1+v²)/(2α²) - ψ + log ρ - πv/(2α) - 1/α ≥ πQ/2 - 3`. -/
theorem mono_bound {Q α v ψ lρ : ℝ} (hα1 : 3 / 5 ≤ α) (hα2 : α ≤ 1) (hQ : 2 ≤ Q) (hψ : ψ ≤ 0)
    (hlρ : 0 ≤ lρ) (hv : 0 ≤ v) :
    π * Q / 2 - 3 ≤ π * Q * (1 + v ^ 2) / (2 * α ^ 2) - ψ + lρ - π / (2 * α) * v - 1 / α := by
  have hπ := Real.pi_pos
  have hπ4 : π ≤ 4 := Real.pi_le_four
  have hα0 : 0 < α := by linarith
  have hinv : 1 / α ≤ 5 / 3 := by rw [div_le_iff₀ hα0]; linarith
  have hinv1 : 1 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
  have h1 : π * Q * (1 + v ^ 2) / 2 ≤ π * Q * (1 + v ^ 2) / (2 * α ^ 2) := by
    have : π * Q * (1 + v ^ 2) / (2 * α ^ 2) = π * Q * (1 + v ^ 2) / 2 * (1 / α) ^ 2 := by
      field_simp
    rw [this]
    have : 1 ≤ (1 / α) ^ 2 := by nlinarith
    have : 0 ≤ π * Q * (1 + v ^ 2) / 2 := by positivity
    nlinarith
  have h2 : π / (2 * α) * v ≤ π / 2 * (5 / 3) * v := by
    have : π / (2 * α) = π / 2 * (1 / α) := by field_simp
    rw [this]; gcongr
  -- `Qv² - (5/3)v ≥ -25/(36Q)`
  have h3 : π / 2 * (Q * v ^ 2 - 5 / 3 * v) ≥ -(π / 2) * (25 / 72) := by
    have hq : Q * v ^ 2 - 5 / 3 * v ≥ -(25 / (36 * Q)) := by
      have hQ0 : 0 < Q := by linarith
      rw [ge_iff_le, neg_le_iff_add_nonneg']
      have : 25 / (36 * Q) + (Q * v ^ 2 - 5 / 3 * v) = (Q * v - 5 / 6) ^ 2 / Q := by
        field_simp; ring
      rw [this]; positivity
    have : 25 / (36 * Q) ≤ 25 / 72 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    nlinarith
  nlinarith

variable {a₁ a₂ b₁ b₂ Qk Λe ΛQ κe κQ : ℝ} {P M h : ℝ → ℝ → ℝ}

/-- **prop:tail, Step 4 (uniqueness)** on the rectangle `[a₁,a₂]×[b₁,b₂]`. -/
theorem rect_unique
    (hPe : ∀ Q ∈ Icc b₁ b₂, ∀ e₁ ∈ Icc a₁ a₂, ∀ e₂ ∈ Icc a₁ a₂, |P e₁ Q - P e₂ Q| ≤ Λe * |e₁ - e₂|)
    (hPQ : ∀ e ∈ Icc a₁ a₂, ∀ Q₁ ∈ Icc b₁ b₂, ∀ Q₂ ∈ Icc b₁ b₂, |P e Q₁ - P e Q₂| ≤ ΛQ * |Q₁ - Q₂|)
    (hMe : ∀ Q ∈ Icc b₁ b₂, ∀ e₁ ∈ Icc a₁ a₂, ∀ e₂ ∈ Icc a₁ a₂, |M e₁ Q - M e₂ Q| ≤ Λe * |e₁ - e₂|)
    (hMQ : ∀ e ∈ Icc a₁ a₂, ∀ Q₁ ∈ Icc b₁ b₂, ∀ Q₂ ∈ Icc b₁ b₂, |M e Q₁ - M e Q₂| ≤ ΛQ * |Q₁ - Q₂|)
    (hhe : ∀ Q ∈ Icc b₁ b₂, ∀ e₁ ∈ Icc a₁ a₂, ∀ e₂ ∈ Icc a₁ a₂, e₂ ≤ e₁ →
      κe * (e₁ - e₂) ≤ h e₁ Q - h e₂ Q)
    (hhQ : ∀ e ∈ Icc a₁ a₂, ∀ Q₁ ∈ Icc b₁ b₂, ∀ Q₂ ∈ Icc b₁ b₂, |h e Q₁ - h e Q₂| ≤ κQ * |Q₁ - Q₂|)
    (hΛe : 0 ≤ Λe) (hΛQ0 : 0 ≤ ΛQ) (hΛQ : ΛQ < 1) (hκQ : 0 ≤ κQ)
    (hpos : 0 < κe - Λe - (κQ + ΛQ) * Λe / (1 - ΛQ))
    {e' Q' e'' Q'' : ℝ} (he' : e' ∈ Icc a₁ a₂) (hQ' : Q' ∈ Icc b₁ b₂)
    (he'' : e'' ∈ Icc a₁ a₂) (hQ'' : Q'' ∈ Icc b₁ b₂)
    (hz' : Q' - Qk + P e' Q' = 0 ∧ h e' Q' + M e' Q' = 0)
    (hz'' : Q'' - Qk + P e'' Q'' = 0 ∧ h e'' Q'' + M e'' Q'' = 0) : e' = e'' ∧ Q' = Q'' := by
  -- generic: for two zeros with `e₂ ≤ e₁`, `e₁ = e₂`
  have key : ∀ e₁ Q₁ e₂ Q₂, e₁ ∈ Icc a₁ a₂ → Q₁ ∈ Icc b₁ b₂ → e₂ ∈ Icc a₁ a₂ → Q₂ ∈ Icc b₁ b₂ →
      (Q₁ - Qk + P e₁ Q₁ = 0 ∧ h e₁ Q₁ + M e₁ Q₁ = 0) →
      (Q₂ - Qk + P e₂ Q₂ = 0 ∧ h e₂ Q₂ + M e₂ Q₂ = 0) → e₂ ≤ e₁ → e₁ = e₂ ∧ Q₁ = Q₂ := by
    intro e₁ Q₁ e₂ Q₂ h1 h2 h3 h4 z1 z2 hle
    have hΔQ : |Q₁ - Q₂| ≤ Λe * |e₁ - e₂| + ΛQ * |Q₁ - Q₂| := by
      have : Q₁ - Q₂ = -(P e₁ Q₁ - P e₂ Q₁) - (P e₂ Q₁ - P e₂ Q₂) := by linarith [z1.1, z2.1]
      calc |Q₁ - Q₂| = |-(P e₁ Q₁ - P e₂ Q₁) - (P e₂ Q₁ - P e₂ Q₂)| := by rw [this]
        _ ≤ |P e₁ Q₁ - P e₂ Q₁| + |P e₂ Q₁ - P e₂ Q₂| := by
            refine (abs_sub _ _).trans ?_; rw [abs_neg]
        _ ≤ _ := add_le_add (hPe Q₁ h2 e₁ h1 e₂ h3) (hPQ e₂ h3 Q₁ h2 Q₂ h4)
    have hQb : |Q₁ - Q₂| ≤ Λe * (e₁ - e₂) / (1 - ΛQ) := by
      rw [abs_of_nonneg (by linarith : 0 ≤ e₁ - e₂)] at hΔQ
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have hM : |M e₁ Q₁ - M e₂ Q₂| ≤ Λe * (e₁ - e₂) + ΛQ * |Q₁ - Q₂| := by
      have : M e₁ Q₁ - M e₂ Q₂ = (M e₁ Q₁ - M e₂ Q₁) + (M e₂ Q₁ - M e₂ Q₂) := by ring
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add ?_ (hMQ e₂ h3 Q₁ h2 Q₂ h4))
      have := hMe Q₁ h2 e₁ h1 e₂ h3
      rwa [abs_of_nonneg (by linarith : 0 ≤ e₁ - e₂)] at this
    have hh : κe * (e₁ - e₂) - κQ * |Q₁ - Q₂| ≤ h e₁ Q₁ - h e₂ Q₂ := by
      have a := hhe Q₁ h2 e₁ h1 e₂ h3 hle
      have b := hhQ e₂ h3 Q₁ h2 Q₂ h4
      have := neg_abs_le (h e₂ Q₁ - h e₂ Q₂)
      linarith
    have hhM : h e₁ Q₁ - h e₂ Q₂ = -(M e₁ Q₁ - M e₂ Q₂) := by linarith [z1.2, z2.2]
    have h5 : (κe - Λe) * (e₁ - e₂) ≤ (κQ + ΛQ) * |Q₁ - Q₂| := by
      have := le_abs_self (-(M e₁ Q₁ - M e₂ Q₂))
      rw [abs_neg] at this
      nlinarith
    have h6 : (κe - Λe - (κQ + ΛQ) * Λe / (1 - ΛQ)) * (e₁ - e₂) ≤ 0 := by
      have : (κQ + ΛQ) * |Q₁ - Q₂| ≤ (κQ + ΛQ) * (Λe * (e₁ - e₂) / (1 - ΛQ)) :=
        mul_le_mul_of_nonneg_left hQb (by linarith)
      have e : (κQ + ΛQ) * (Λe * (e₁ - e₂) / (1 - ΛQ)) = (κQ + ΛQ) * Λe / (1 - ΛQ) * (e₁ - e₂) := by
        field_simp
      nlinarith
    have he : e₁ = e₂ := by
      by_contra hne
      have : 0 < e₁ - e₂ := by rcases lt_or_eq_of_le hle with h | h; linarith; exact absurd h.symm hne
      nlinarith
    refine ⟨he, ?_⟩
    rw [he, sub_self, mul_zero, zero_div] at hQb
    exact sub_eq_zero.1 (abs_nonpos_iff.1 hQb)
  rcases le_total e'' e' with hle | hle
  · exact key _ _ _ _ he' hQ' he'' hQ'' hz' hz'' hle
  · obtain ⟨a, b⟩ := key _ _ _ _ he'' hQ'' he' hQ' hz'' hz' hle
    exact ⟨a.symm, b.symm⟩

/-- **prop:tail, Step 5 (existence)**, without Poincaré–Miranda: for each `ε` the phase function
`U(ε,·)` has a unique zero `q(ε)` (intermediate value theorem, strict monotonicity), `q` is
Lipschitz, and the modulus function along `ε ↦ (ε, q(ε))` changes sign. -/
theorem rect_exists (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hPe : ∀ Q ∈ Icc b₁ b₂, ∀ e₁ ∈ Icc a₁ a₂, ∀ e₂ ∈ Icc a₁ a₂, |P e₁ Q - P e₂ Q| ≤ Λe * |e₁ - e₂|)
    (hPQ : ∀ e ∈ Icc a₁ a₂, ∀ Q₁ ∈ Icc b₁ b₂, ∀ Q₂ ∈ Icc b₁ b₂, |P e Q₁ - P e Q₂| ≤ ΛQ * |Q₁ - Q₂|)
    (hΛe : 0 ≤ Λe) (hΛQ : ΛQ < 1)
    (hPc : ContinuousOn (Function.uncurry P) (Icc a₁ a₂ ×ˢ Icc b₁ b₂))
    (hVc : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2 + M p.1 p.2) (Icc a₁ a₂ ×ˢ Icc b₁ b₂))
    (hU1 : ∀ e ∈ Icc a₁ a₂, b₁ - Qk + P e b₁ < 0) (hU2 : ∀ e ∈ Icc a₁ a₂, 0 < b₂ - Qk + P e b₂)
    (hV1 : ∀ Q ∈ Icc b₁ b₂, h a₁ Q + M a₁ Q < 0) (hV2 : ∀ Q ∈ Icc b₁ b₂, 0 < h a₂ Q + M a₂ Q) :
    ∃ e ∈ Icc a₁ a₂, ∃ Q ∈ Icc b₁ b₂, Q - Qk + P e Q = 0 ∧ h e Q + M e Q = 0 := by
  -- the zero of `U(ε,·)`
  have hex : ∀ e ∈ Icc a₁ a₂, ∃ Q ∈ Icc b₁ b₂, Q - Qk + P e Q = 0 := by
    intro e he
    have hc : ContinuousOn (fun Q => Q - Qk + P e Q) (Icc b₁ b₂) := by
      refine (continuousOn_id.sub continuousOn_const).add ?_
      exact hPc.comp (continuousOn_const.prodMk continuousOn_id) fun Q hQ => ⟨he, hQ⟩
    have := intermediate_value_Icc hb hc
    exact this ⟨(hU1 e he).le, (hU2 e he).le⟩
  classical
  set q : ℝ → ℝ := fun e => if he : e ∈ Icc a₁ a₂ then (hex e he).choose else b₁
  have hq : ∀ e ∈ Icc a₁ a₂, q e ∈ Icc b₁ b₂ ∧ q e - Qk + P e (q e) = 0 := by
    intro e he
    simp only [q, he]
    exact (hex e he).choose_spec
  -- `q` is Lipschitz, hence continuous
  have hqL : ∀ e₁ ∈ Icc a₁ a₂, ∀ e₂ ∈ Icc a₁ a₂, |q e₁ - q e₂| ≤ Λe / (1 - ΛQ) * |e₁ - e₂| := by
    intro e₁ h1 e₂ h2
    obtain ⟨m1, z1⟩ := hq e₁ h1
    obtain ⟨m2, z2⟩ := hq e₂ h2
    have : |q e₁ - q e₂| ≤ Λe * |e₁ - e₂| + ΛQ * |q e₁ - q e₂| := by
      have e : q e₁ - q e₂ = -(P e₁ (q e₁) - P e₂ (q e₁)) - (P e₂ (q e₁) - P e₂ (q e₂)) := by linarith
      calc |q e₁ - q e₂| = |-(P e₁ (q e₁) - P e₂ (q e₁)) - (P e₂ (q e₁) - P e₂ (q e₂))| := by rw [e]
        _ ≤ |P e₁ (q e₁) - P e₂ (q e₁)| + |P e₂ (q e₁) - P e₂ (q e₂)| := by
            refine (abs_sub _ _).trans ?_; rw [abs_neg]
        _ ≤ _ := add_le_add (hPe _ m1 e₁ h1 e₂ h2) (hPQ e₂ h2 _ m1 _ m2)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hqc : ContinuousOn q (Icc a₁ a₂) := by
    intro e he
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (Λe / (1 - ΛQ) + 1), by positivity, fun e' he' hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    calc |q e' - q e| ≤ Λe / (1 - ΛQ) * |e' - e| := hqL e' he' e he
      _ ≤ (Λe / (1 - ΛQ) + 1) * |e' - e| := by
          gcongr
          linarith
      _ < (Λe / (1 - ΛQ) + 1) * (ε / (Λe / (1 - ΛQ) + 1)) := by
          have : 0 ≤ Λe / (1 - ΛQ) := div_nonneg hΛe (by linarith)
          gcongr
      _ = ε := by field_simp
  -- the modulus function along the curve
  have hφc : ContinuousOn (fun e => h e (q e) + M e (q e)) (Icc a₁ a₂) :=
    hVc.comp (continuousOn_id.prodMk hqc) fun e he => ⟨he, (hq e he).1⟩
  have hφ := intermediate_value_Icc ha hφc
  obtain ⟨e, he, hz⟩ := hφ ⟨(hV1 _ (hq a₁ ⟨le_rfl, ha⟩).1).le, (hV2 _ (hq a₂ ⟨ha, le_rfl⟩).1).le⟩
  exact ⟨e, he, q e, (hq e he).1, (hq e he).2, hz⟩

end PaperVerify.MLZero
