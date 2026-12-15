import PaperVerify.MLTailLip

/-! # prop:tail on a rectangle `[a₁,a₂] × [b₁,b₂]` in the coordinates `(ε, Q)`

With `δ̃(ε,Q) = δ(1-ε, X ε Q)`, the phase function `P = Arg(1+δ̃)` and the modulus function
`M = log|1+δ̃|` are Lipschitz in each variable, `h` is Lipschitz in `Q` and increasing in `ε`
(lem:mono), and everything is continuous: the hypotheses of `rect_unique` / `rect_exists`. -/

open Complex Real Set Filter Topology

namespace PaperVerify.MLTail

open PaperVerify.MLZeros

/-- `δ̃(ε, Q) = δ(1-ε, X ε Q)`. -/
noncomputable def dt (e Q : ℝ) : ℂ := delta (1 - e) (X e Q)
/-- phase function `Arg(1+δ̃)`. -/
noncomputable def Pf (e Q : ℝ) : ℝ := arg (1 + dt e Q)
/-- modulus function `log|1+δ̃|`. -/
noncomputable def Mf (e Q : ℝ) : ℝ := Real.log ‖1 + dt e Q‖

/-- the standing hypotheses on the rectangle. -/
structure Rect (a₁ a₂ b₁ b₂ xl : ℝ) : Prop where
  ha1 : 0 < a₁
  ha12 : a₁ ≤ a₂
  ha2 : a₂ ≤ 0.01
  hb1 : 2500 ≤ b₁
  hb12 : b₁ ≤ b₂
  hxl : 100 ≤ xl
  hX : ∀ e ∈ Icc a₁ a₂, ∀ Q ∈ Icc b₁ b₂, xl ≤ X e Q

variable {a₁ a₂ b₁ b₂ xl : ℝ}

/-- the radius `r = 2/xl + 6.48/xl²`. -/
noncomputable def rad (xl : ℝ) : ℝ := 2 / xl + 6.48 / xl ^ 2

lemma rad_le {xl : ℝ} (hxl : 100 ≤ xl) : rad xl ≤ 0.0207 := by
  unfold rad
  have h1 : 2 / xl ≤ 0.02 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : 6.48 / xl ^ 2 ≤ 0.0007 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

lemma norm_dt_le (R : Rect a₁ a₂ b₁ b₂ xl) {e Q : ℝ} (he : e ∈ Icc a₁ a₂) (hQ : Q ∈ Icc b₁ b₂) :
    ‖dt e Q‖ ≤ rad xl := by
  have hx := R.hX e he Q hQ
  have hxl := R.hxl
  have ha1 := R.ha1
  have ha2 := R.ha2
  refine (norm_delta_le (by linarith [he.2]) (by linarith [he.1]) (by linarith)).trans ?_
  unfold rad
  have hx0 : 0 < xl := by linarith
  gcongr

/-- `|δ̃(ε₁,Q) - δ̃(ε₂,Q)| ≤ (500/(a₁xl) + 40 DX/(a₁xl²)) |ε₁-ε₂|`. -/
theorem dt_lip_e (R : Rect a₁ a₂ b₁ b₂ xl) {Q e₁ e₂ : ℝ} (hQ : Q ∈ Icc b₁ b₂)
    (h1 : e₁ ∈ Icc a₁ a₂) (h2 : e₂ ∈ Icc a₁ a₂) :
    ‖dt e₁ Q - dt e₂ Q‖ ≤ (500 / (a₁ * xl) + 40 / (a₁ * xl ^ 2) *
      (1.0003 * b₂ * (0.03 + Real.log (1.0003 * b₂)))) * |e₁ - e₂| := by
  have ha1 := R.ha1
  have ha2 := R.ha2
  have hxl := R.hxl
  have hb1 := R.hb1
  have hX1 := R.hX e₁ h1 Q hQ
  have hX2 := R.hX e₂ h2 Q hQ
  have hα1 : 1 - e₁ ∈ Icc (0.99 : ℝ) (1 - a₁) := ⟨by linarith [h1.2], by linarith [h1.1]⟩
  have hα2 : 1 - e₂ ∈ Icc (0.99 : ℝ) (1 - a₁) := ⟨by linarith [h2.2], by linarith [h2.1]⟩
  have A := delta_lip_alpha (x := X e₁ Q) (hxl.trans hX1) ha1 hα1 hα2
  have B := delta_lip_x (α := 1 - e₂) hxl ha1 hα2 hX1 hX2
  have hQ1 : 1 ≤ Q := by linarith [hQ.1]
  have C := X_lip_e (Q := Q) ha1 ha2 hQ1 h1 h2
  have hDX : 1.0003 * Q * (0.03 + Real.log (1.0003 * Q)) ≤
      1.0003 * b₂ * (0.03 + Real.log (1.0003 * b₂)) := by
    have hl : Real.log (1.0003 * Q) ≤ Real.log (1.0003 * b₂) :=
      Real.log_le_log (by linarith) (by linarith [hQ.2])
    have hl0 : 0 ≤ Real.log (1.0003 * Q) := Real.log_nonneg (by linarith)
    have := hQ.2
    nlinarith
  have hA' : 500 / (a₁ * X e₁ Q) ≤ 500 / (a₁ * xl) := by gcongr
  have he : |1 - e₁ - (1 - e₂)| = |e₁ - e₂| := by rw [show 1 - e₁ - (1 - e₂) = e₂ - e₁ by ring, abs_sub_comm]
  rw [he] at A
  unfold dt
  calc ‖delta (1 - e₁) (X e₁ Q) - delta (1 - e₂) (X e₂ Q)‖
      = ‖(delta (1 - e₁) (X e₁ Q) - delta (1 - e₂) (X e₁ Q)) +
          (delta (1 - e₂) (X e₁ Q) - delta (1 - e₂) (X e₂ Q))‖ := by ring_nf
    _ ≤ ‖delta (1 - e₁) (X e₁ Q) - delta (1 - e₂) (X e₁ Q)‖ +
          ‖delta (1 - e₂) (X e₁ Q) - delta (1 - e₂) (X e₂ Q)‖ := norm_add_le _ _
    _ ≤ 500 / (a₁ * xl) * |e₁ - e₂| + 40 / (a₁ * xl ^ 2) *
          (1.0003 * b₂ * (0.03 + Real.log (1.0003 * b₂)) * |e₁ - e₂|) := by
        refine add_le_add (A.trans (by gcongr)) (B.trans ?_)
        gcongr
        exact C.trans (by gcongr)
    _ = _ := by ring

/-- `|δ̃(ε,Q₁) - δ̃(ε,Q₂)| ≤ 40·1.0003/(a₁xl²) |Q₁-Q₂|`. -/
theorem dt_lip_Q (R : Rect a₁ a₂ b₁ b₂ xl) {e Q₁ Q₂ : ℝ} (he : e ∈ Icc a₁ a₂)
    (h1 : Q₁ ∈ Icc b₁ b₂) (h2 : Q₂ ∈ Icc b₁ b₂) :
    ‖dt e Q₁ - dt e Q₂‖ ≤ 40 / (a₁ * xl ^ 2) * 1.0003 * |Q₁ - Q₂| := by
  have ha1 := R.ha1
  have ha2 := R.ha2
  have hxl := R.hxl
  have hb1 := R.hb1
  have hα : 1 - e ∈ Icc (0.99 : ℝ) (1 - a₁) := ⟨by linarith [he.2], by linarith [he.1]⟩
  have B := delta_lip_x (α := 1 - e) hxl ha1 hα (R.hX e he Q₁ h1) (R.hX e he Q₂ h2)
  have C := X_lip_Q (b := b₁) (lt_of_lt_of_le ha1 he.1) (le_trans he.2 ha2)
    ((by norm_num : (1:ℝ) ≤ 2500).trans hb1) h1.1 h2.1
  unfold dt
  refine B.trans ?_
  rw [mul_assoc]
  gcongr

/-- generic: a function on a rectangle, Lipschitz in each variable, is continuous. -/
theorem continuousOn_of_lip {F : ℝ → ℝ → ℝ} {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ Q ∈ Icc b₁ b₂, ∀ e₁ ∈ Icc a₁ a₂, ∀ e₂ ∈ Icc a₁ a₂, |F e₁ Q - F e₂ Q| ≤ A * |e₁ - e₂|)
    (hB : ∀ e ∈ Icc a₁ a₂, ∀ Q₁ ∈ Icc b₁ b₂, ∀ Q₂ ∈ Icc b₁ b₂, |F e Q₁ - F e Q₂| ≤ B * |Q₁ - Q₂|) :
    ContinuousOn (Function.uncurry F) (Icc a₁ a₂ ×ˢ Icc b₁ b₂) := by
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / (A + B + 1), by positivity, fun {q} hq hd => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hd
  rw [Real.dist_eq] at hd ⊢
  rw [Real.dist_eq] at hd
  obtain ⟨hd1, hd2⟩ := hd
  simp only [Function.uncurry]
  have t1 := hA q.2 hq.2 q.1 hq.1 p.1 hp.1
  have t2 := hB p.1 hp.1 q.2 hq.2 p.2 hp.2
  have hD : 0 < A + B + 1 := by linarith
  calc |F q.1 q.2 - F p.1 p.2| ≤ |F q.1 q.2 - F p.1 q.2| + |F p.1 q.2 - F p.1 p.2| := abs_sub_le _ _ _
    _ ≤ A * |q.1 - p.1| + B * |q.2 - p.2| := add_le_add t1 t2
    _ ≤ A * (ε / (A + B + 1)) + B * (ε / (A + B + 1)) := by gcongr
    _ < ε := by
        rw [← add_mul, mul_div_assoc', div_lt_iff₀ hD]; nlinarith

/-- the Lipschitz constants of `P` and `M`. -/
lemma PM_lip_aux {d₁ d₂ : ℂ} {r : ℝ} (hr : r < 1) (h1 : ‖d₁‖ ≤ r) (h2 : ‖d₂‖ ≤ r) :
    |arg (1 + d₁) - arg (1 + d₂)| ≤ ‖d₁ - d₂‖ / (1 - r) ∧
      |Real.log ‖1 + d₁‖ - Real.log ‖1 + d₂‖| ≤ ‖d₁ - d₂‖ / (1 - r) := by
  have h := log_lip hr h1 h2
  constructor
  · rw [← Complex.log_im, ← Complex.log_im, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans h
  · rw [← Complex.log_re, ← Complex.log_re, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h

end PaperVerify.MLTail
