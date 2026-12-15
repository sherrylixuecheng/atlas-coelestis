import PaperVerify.MLZerosMonoBounds

/-! # ML zeros paper, lem:RM — the `α`-derivative of the remainder integrand

Pointwise derivative in `α` of `RMint α x M r` and its bound
`|∂_α(…)| ≤ E x^{-M}[(M+1)|log r| |G|/|D| + |∂_αG|/|D| + |G||∂_αD|/|D|²]`. -/

open Real MeasureTheory Set Filter Topology

namespace PaperVerify.MLZeros

variable (x r : ℝ) (M : ℕ)

/-- The pieces as functions of `α` (for fixed `x`, `r`). -/
noncomputable def zz (x : ℝ) : ℂ := ⟨0, -x⟩
noncomputable def ρa (r α : ℝ) : ℝ := r ^ α
noncomputable def Ga (x r : ℝ) (M : ℕ) (α : ℝ) : ℂ :=
  zz x * (Real.sin ((M + 1) * π * α) : ℂ) - ((r ^ α : ℝ) : ℂ) * (Real.sin (M * π * α) : ℂ)
noncomputable def Da (x r α : ℝ) : ℂ :=
  ((r ^ α : ℝ) : ℂ) ^ 2 - 2 * zz x * ((r ^ α : ℝ) : ℂ) * (Real.cos (π * α) : ℂ) + zz x ^ 2

noncomputable def Ga' (x r : ℝ) (M : ℕ) (α : ℝ) : ℂ :=
  zz x * (((M + 1) * π * Real.cos ((M + 1) * π * α) : ℝ) : ℂ)
    - ((r ^ α * Real.log r : ℝ) : ℂ) * (Real.sin (M * π * α) : ℂ)
    - ((r ^ α : ℝ) : ℂ) * ((M * π * Real.cos (M * π * α) : ℝ) : ℂ)
noncomputable def Da' (x r α : ℝ) : ℂ :=
  2 * ((r ^ α : ℝ) : ℂ) * ((r ^ α * Real.log r : ℝ) : ℂ)
    - 2 * zz x * (((r ^ α * Real.log r : ℝ) : ℂ) * (Real.cos (π * α) : ℂ)
      + ((r ^ α : ℝ) : ℂ) * ((-(π * Real.sin (π * α)) : ℝ) : ℂ))

lemma hasDerivAt_rpow_cast {r : ℝ} (hr : 0 < r) (α : ℝ) :
    HasDerivAt (fun α : ℝ => ((r ^ α : ℝ) : ℂ)) ((r ^ α * Real.log r : ℝ) : ℂ) α := by
  have h := (Real.hasStrictDerivAt_const_rpow hr α).hasDerivAt
  exact h.ofReal_comp

lemma hasDerivAt_sin_cast (a α : ℝ) :
    HasDerivAt (fun α : ℝ => (Real.sin (a * α) : ℂ)) ((a * Real.cos (a * α) : ℝ) : ℂ) α := by
  have h := ((Real.hasDerivAt_sin (a * α)).comp α ((hasDerivAt_id α).const_mul a))
  have h2 := h.ofReal_comp
  exact h2.congr_deriv (by push_cast; ring)

lemma hasDerivAt_Ga {r : ℝ} (hr : 0 < r) (α : ℝ) :
    HasDerivAt (Ga x r M) (Ga' x r M α) α := by
  have h1 := hasDerivAt_sin_cast ((M + 1) * π) α
  have h0 := hasDerivAt_sin_cast (M * π) α
  have hρ := hasDerivAt_rpow_cast hr α
  have := (h1.const_mul (zz x)).sub (hρ.mul h0)
  unfold Ga Ga'
  convert this using 1; ring

lemma hasDerivAt_Da {r : ℝ} (hr : 0 < r) (α : ℝ) :
    HasDerivAt (Da x r) (Da' x r α) α := by
  have hρ := hasDerivAt_rpow_cast hr α
  have hc : HasDerivAt (fun α : ℝ => (Real.cos (π * α) : ℂ))
      ((-(π * Real.sin (π * α)) : ℝ) : ℂ) α := by
    have h := ((Real.hasDerivAt_cos (π * α)).comp α ((hasDerivAt_id α).const_mul π))
    have h2 := h.ofReal_comp
    exact h2.congr_deriv (by push_cast; ring)
  have := ((hρ.pow 2).sub ((hρ.const_mul (2 * zz x)).mul hc)).add_const (zz x ^ 2)
  unfold Da Da'
  convert this using 1; push_cast; ring

lemma RMint_eq_alpha (α : ℝ) :
    RMint α x M r = ((Ew α M r : ℝ) : ℂ) * (zz x ^ M)⁻¹ * (Ga x r M α / Da x r α) := by
  unfold RMint Ew Ga Da zz; push_cast; ring

lemma hasDerivAt_Ew {r : ℝ} (hr : 0 < r) (α : ℝ) :
    HasDerivAt (fun α => ((Ew α M r : ℝ) : ℂ))
      (((Ew α M r * ((M + 1) * Real.log r)) : ℝ) : ℂ) α := by
  have h1 : HasDerivAt (fun α : ℝ => α * (M + 1) - 1) (M + 1) α := by
    simpa using ((hasDerivAt_id α).mul_const ((M:ℝ) + 1)).sub_const 1
  have h2 := (Real.hasStrictDerivAt_const_rpow hr (α * (M + 1) - 1)).hasDerivAt.comp α h1
  have h3 := (h2.const_mul (Real.exp (-r))).ofReal_comp
  refine h3.congr_deriv ?_
  unfold Ew; push_cast; ring

/-- The `α`-derivative of the integrand. -/
noncomputable def dαRMint (α x : ℝ) (M : ℕ) (r : ℝ) : ℂ :=
  (((Ew α M r * ((M + 1) * Real.log r)) : ℝ) : ℂ) * (zz x ^ M)⁻¹ * (Ga x r M α / Da x r α)
    + ((Ew α M r : ℝ) : ℂ) * (zz x ^ M)⁻¹ *
      ((Ga' x r M α * Da x r α - Ga x r M α * Da' x r α) / Da x r α ^ 2)

lemma Da_ne {α x r : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (hx : 0 < x) (hr : 0 < r) :
    Da x r α ≠ 0 := by
  have h := norm_D_ge (ρ := r ^ α) hα hα1 hx (Real.rpow_nonneg hr.le _)
  have hc := cos_neg_of hα hα1
  intro h0
  have : Da x r α = ((r ^ α : ℝ) : ℂ) ^ 2 - 2 * (⟨0, -x⟩ : ℂ) * ((r ^ α : ℝ) : ℂ) *
      (Real.cos (π * α) : ℂ) + (⟨0, -x⟩ : ℂ) ^ 2 := rfl
  rw [← this, h0, norm_zero] at h
  have : 0 < -Real.cos (π * α) * x ^ 2 := by positivity
  linarith

lemma hasDerivAt_RMint_alpha {α x r : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (hx : 0 < x)
    (hr : 0 < r) : HasDerivAt (fun α => RMint α x M r) (dαRMint α x M r) α := by
  have hD := Da_ne hα hα1 hx hr
  have hq := (hasDerivAt_Ga x M hr α).div (hasDerivAt_Da x hr α) hD
  have := ((hasDerivAt_Ew M hr α).mul_const ((zz x ^ M)⁻¹)).mul hq
  have e : (fun α => RMint α x M r) = fun α => ((Ew α M r : ℝ) : ℂ) * (zz x ^ M)⁻¹ *
      (Ga x r M α / Da x r α) := by
    funext α; exact RMint_eq_alpha x r M α
  rw [e]
  refine this.congr_deriv ?_
  simp only [Pi.div_apply]
  unfold dαRMint; ring

/-- Pointwise bound for the `α`-derivative of the integrand. -/
theorem norm_dαRMint_le {α x r : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (hx : 0 < x) (hr : 0 < r) :
    ‖dαRMint α x M r‖ ≤ Ew α M r / x ^ M *
      ((M + 1) * |Real.log r| * (x * |Real.sin ((M + 1) * π * α)| + r ^ α * |Real.sin (M * π * α)|)
          / (-Real.cos (π * α) * x ^ 2)
        + (x * |(M + 1) * π * Real.cos ((M + 1) * π * α)| + r ^ α * |Real.log r| *
            |Real.sin (M * π * α)| + r ^ α * |M * π * Real.cos (M * π * α)|)
          / (-Real.cos (π * α) * x ^ 2)
        + (x * |Real.sin ((M + 1) * π * α)| + r ^ α * |Real.sin (M * π * α)|) *
            (2 * r ^ α * (r ^ α * |Real.log r|) + 2 * x * (r ^ α * |Real.log r| * -Real.cos (π * α)
              + r ^ α * (π * Real.sin (π * α))))
          / ((-Real.cos (π * α)) ^ 2 * x ^ 4)) := by
  set ρ := r ^ α
  have hρ : 0 ≤ ρ := Real.rpow_nonneg hr.le _
  set c := -Real.cos (π * α)
  have hc : 0 < c := cos_neg_of hα hα1
  have hsθ : 0 ≤ Real.sin (π * α) := (sin_pos_of hα hα1).le
  have hz : ‖zz x‖ = x := norm_z x hx
  have hE : 0 ≤ Ew α M r := by unfold Ew; positivity
  have hDge : c * x ^ 2 ≤ ‖Da x r α‖ := norm_D_ge hα hα1 hx hρ
  have hDpos : 0 < ‖Da x r α‖ := lt_of_lt_of_le (by positivity) hDge
  have hG : ‖Ga x r M α‖ ≤ x * |Real.sin ((M + 1) * π * α)| + ρ * |Real.sin (M * π * α)| := by
    unfold Ga
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ, ρ]
  have hG' : ‖Ga' x r M α‖ ≤ x * |(M + 1) * π * Real.cos ((M + 1) * π * α)| + ρ * |Real.log r| *
      |Real.sin (M * π * α)| + ρ * |M * π * Real.cos (M * π * α)| := by
    unfold Ga'
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) le_rfl).trans (le_of_eq ?_)
    simp only [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ, ρ]
  have hD' : ‖Da' x r α‖ ≤ 2 * ρ * (ρ * |Real.log r|) + 2 * x * (ρ * |Real.log r| * c +
      ρ * (π * Real.sin (π * α))) := by
    unfold Da'
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add (le_of_eq ?_) ?_
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ,
        Complex.norm_ofNat, ρ]
    · rw [norm_mul, norm_mul, Complex.norm_ofNat, hz]
      gcongr
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ, abs_neg,
        abs_of_nonneg Real.pi_pos.le, abs_of_nonneg hsθ, c, ρ]
      rw [abs_of_neg (by linarith : Real.cos (π * α) < 0)]
  have hzM : ‖(zz x ^ M)⁻¹‖ = 1 / x ^ M := by rw [norm_inv, norm_pow, hz, one_div]
  have hq1 : ‖Ga x r M α / Da x r α‖ ≤ (x * |Real.sin ((M + 1) * π * α)| +
      ρ * |Real.sin (M * π * α)|) / (c * x ^ 2) := by
    rw [norm_div]; gcongr
  have hq2 : ‖(Ga' x r M α * Da x r α - Ga x r M α * Da' x r α) / Da x r α ^ 2‖ ≤
      (x * |(M + 1) * π * Real.cos ((M + 1) * π * α)| + ρ * |Real.log r| *
        |Real.sin (M * π * α)| + ρ * |M * π * Real.cos (M * π * α)|) / (c * x ^ 2)
      + (x * |Real.sin ((M + 1) * π * α)| + ρ * |Real.sin (M * π * α)|) *
        (2 * ρ * (ρ * |Real.log r|) + 2 * x * (ρ * |Real.log r| * c + ρ * (π * Real.sin (π * α))))
        / (c ^ 2 * x ^ 4) := by
    have hD0 : Da x r α ≠ 0 := norm_pos_iff.1 hDpos
    have e : (Ga' x r M α * Da x r α - Ga x r M α * Da' x r α) / Da x r α ^ 2
        = Ga' x r M α / Da x r α - Ga x r M α * Da' x r α / Da x r α ^ 2 := by
      field_simp
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div]; gcongr
    · rw [norm_div, norm_mul, norm_pow]
      have : c ^ 2 * x ^ 4 = (c * x ^ 2) ^ 2 := by ring
      rw [this]
      gcongr
  unfold dαRMint
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hzM, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg hE, abs_mul, abs_of_nonneg hE]
  have hM1 : |((M:ℝ) + 1) * Real.log r| = (M + 1) * |Real.log r| := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < M + 1)]
  rw [hM1]
  have hx' : 0 < x ^ M := pow_pos hx M
  calc Ew α M r * ((M + 1) * |Real.log r|) * (1 / x ^ M) * ‖Ga x r M α / Da x r α‖ +
        Ew α M r * (1 / x ^ M) *
          ‖(Ga' x r M α * Da x r α - Ga x r M α * Da' x r α) / Da x r α ^ 2‖
      ≤ Ew α M r * ((M + 1) * |Real.log r|) * (1 / x ^ M) *
          ((x * |Real.sin ((M + 1) * π * α)| + ρ * |Real.sin (M * π * α)|) / (c * x ^ 2)) +
        Ew α M r * (1 / x ^ M) *
          ((x * |(M + 1) * π * Real.cos ((M + 1) * π * α)| + ρ * |Real.log r| *
            |Real.sin (M * π * α)| + ρ * |M * π * Real.cos (M * π * α)|) / (c * x ^ 2)
          + (x * |Real.sin ((M + 1) * π * α)| + ρ * |Real.sin (M * π * α)|) *
            (2 * ρ * (ρ * |Real.log r|) + 2 * x * (ρ * |Real.log r| * c +
              ρ * (π * Real.sin (π * α)))) / (c ^ 2 * x ^ 4)) := by
        gcongr
    _ = _ := by ring

/-- Logarithmic moments `L_k = ∫₀^∞ e^{-r} r^{α(M+1+k)-1} |log r| dr`. -/
noncomputable def Lk (α : ℝ) (M k : ℕ) : ℝ := ∫ r in Ioi (0:ℝ), gk α M k r * |Real.log r|

lemma integrableOn_gk_log {α : ℝ} (hα : 0 < α) (M k : ℕ) :
    IntegrableOn (fun r => gk α M k r * |Real.log r|) (Ioi 0) := by
  have := (integrableOn_exp_rpow_log (p := α * (M + 1 + k)) (by positivity)).norm
  refine this.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hr
  unfold gk
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.rpow_pos_of_pos hr0 _)]

/-- **lem:RM, the bound for the `α`-derivative (integrated form).** With `μ_k = Γ(α(M+1+k))`,
`L_k` the logarithmic moments, `c = -cos πα`, `s = sin πα`, `s₁ = |sin((M+1)πα)|`,
`s₀ = |sin Mπα|`, `d₁ = |(M+1)π cos((M+1)πα)|`, `d₀ = |Mπ cos Mπα|`. -/
theorem norm_integral_dαRMint_le {α x : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (hx : 0 < x) :
    ‖∫ r in Ioi (0:ℝ), dαRMint α x M r‖ ≤
      ((M + 1) * (x * |Real.sin ((M + 1) * π * α)| * Lk α M 0 + |Real.sin (M * π * α)| * Lk α M 1)
        + x * |(M + 1) * π * Real.cos ((M + 1) * π * α)| * Real.Gamma (α * (M + 1 + 0))
        + |Real.sin (M * π * α)| * Lk α M 1
        + |M * π * Real.cos (M * π * α)| * Real.Gamma (α * (M + 1 + 1)))
        / (-Real.cos (π * α) * x ^ (M + 2))
      + (x * |Real.sin ((M + 1) * π * α)| * (2 * Lk α M 2 + 2 * x * -Real.cos (π * α) * Lk α M 1
            + 2 * x * (π * Real.sin (π * α)) * Real.Gamma (α * (M + 1 + 1)))
          + |Real.sin (M * π * α)| * (2 * Lk α M 3 + 2 * x * -Real.cos (π * α) * Lk α M 2
            + 2 * x * (π * Real.sin (π * α)) * Real.Gamma (α * (M + 1 + 2))))
        / ((-Real.cos (π * α)) ^ 2 * x ^ (M + 4)) := by
  have hα0 : 0 < α := by linarith
  have hc0 := cos_neg_of hα hα1
  obtain ⟨c, hcdef⟩ : ∃ c, c = -Real.cos (π * α) := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s, s = |Real.sin ((M + 1) * π * α)| := ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ : ∃ s, s = |Real.sin (M * π * α)| := ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ s, s = |(M + 1) * π * Real.cos ((M + 1) * π * α)| := ⟨_, rfl⟩
  obtain ⟨d0, hd0⟩ : ∃ s, s = |M * π * Real.cos (M * π * α)| := ⟨_, rfl⟩
  obtain ⟨sθ, hsθ⟩ : ∃ s, s = Real.sin (π * α) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; exact hc0
  simp only [← hcdef, ← hs1, ← hs0, ← hd1, ← hd0, ← hsθ]
  have hP : 0 < x ^ M := pow_pos hx M
  -- the seven basic functions and coefficients
  let f : Fin 7 → ℝ → ℝ := ![fun r => gk α M 0 r * |Real.log r|, fun r => gk α M 1 r * |Real.log r|,
    fun r => gk α M 0 r, fun r => gk α M 1 r, fun r => gk α M 2 r * |Real.log r|,
    fun r => gk α M 2 r, fun r => gk α M 3 r * |Real.log r|]
  let a : Fin 7 → ℝ := ![(M + 1) * x * s1 / (c * x ^ 2 * x ^ M),
    (M + 1) * s0 / (c * x ^ 2 * x ^ M) + s0 / (c * x ^ 2 * x ^ M) + 2 * x ^ 2 * c * s1 / (c ^ 2 * x ^ 4 * x ^ M),
    x * d1 / (c * x ^ 2 * x ^ M),
    d0 / (c * x ^ 2 * x ^ M) + 2 * x ^ 2 * (π * sθ) * s1 / (c ^ 2 * x ^ 4 * x ^ M),
    2 * x * s1 / (c ^ 2 * x ^ 4 * x ^ M) + 2 * x * c * s0 / (c ^ 2 * x ^ 4 * x ^ M),
    2 * x * (π * sθ) * s0 / (c ^ 2 * x ^ 4 * x ^ M),
    2 * s0 / (c ^ 2 * x ^ 4 * x ^ M)]
  have hfi : ∀ i, IntegrableOn (f i) (Ioi 0) := by
    intro i
    fin_cases i
    · exact integrableOn_gk_log hα0 M 0
    · exact integrableOn_gk_log hα0 M 1
    · exact integrableOn_gk M hα0 0
    · exact integrableOn_gk M hα0 1
    · exact integrableOn_gk_log hα0 M 2
    · exact integrableOn_gk M hα0 2
    · exact integrableOn_gk_log hα0 M 3
  set g : ℝ → ℝ := fun r => ∑ i, a i * f i r
  have hgint : IntegrableOn g (Ioi 0) :=
    integrable_finsetSum _ fun i _ => (hfi i).const_mul (a i)
  have hbound : ∀ r ∈ Ioi (0:ℝ), ‖dαRMint α x M r‖ ≤ g r := by
    intro r hr
    have hr0 : 0 < r := hr
    refine (norm_dαRMint_le M hα hα1 hx hr0).trans (le_of_eq ?_)
    have e1 := Ew_mul_pow M (α := α) hr0 1
    have e2 := Ew_mul_pow M (α := α) hr0 2
    have e3 := Ew_mul_pow M (α := α) hr0 3
    have e0 := Ew_mul_pow M (α := α) hr0 0
    simp only [pow_zero, mul_one, pow_one] at e0 e1
    simp only [← hcdef, ← hs1, ← hs0, ← hd1, ← hd0, ← hsθ]
    simp only [g, Fin.sum_univ_succ, Fin.sum_univ_zero, f, a, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.head_cons, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, add_zero, ← e0, ← e1, ← e2, ← e3]
    field_simp
    ring
  have hint := norm_integral_le_of_norm_le hgint
    ((ae_restrict_mem measurableSet_Ioi).mono hbound)
  refine hint.trans (le_of_eq ?_)
  simp only [g]
  rw [integral_finsetSum _ fun i _ => (hfi i).const_mul (a i)]
  simp only [integral_const_mul, Fin.sum_univ_succ, Fin.sum_univ_zero, f, a,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.head_cons,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_zero]
  rw [integral_gk M hα0 0, integral_gk M hα0 1, integral_gk M hα0 2]
  simp only [Lk]
  field_simp
  ring

/-- `L_k ≤ Γ(p)ψ(p) + 2/p²` with `p = α(M+1+k)`, i.e. `L_k ≤ ℓ`. -/
lemma Lk_le {α : ℝ} (hα : 0 < α) (M k : ℕ) :
    Lk α M k ≤ (Complex.Gamma ((α * (M + 1 + k) : ℝ) : ℂ) *
      Complex.digamma ((α * (M + 1 + k) : ℝ) : ℂ)).re + 2 / (α * (M + 1 + k)) ^ 2 := by
  have := moments_log_digamma (p := α * (M + 1 + k)) (by positivity)
  unfold Lk gk; exact this

lemma gk_le_two {α αl αu r : ℝ} (hr : 0 < r) (hl : αl ≤ α) (hu : α ≤ αu) (M k : ℕ) :
    gk α M k r ≤ gk αl M k r + gk αu M k r := by
  unfold gk
  have hk : (0:ℝ) ≤ M + 1 + k := by positivity
  rcases le_or_gt r 1 with h1 | h1
  · have : r ^ (α * (M + 1 + k) - 1) ≤ r ^ (αl * (M + 1 + k) - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hr h1 (by nlinarith)
    have h2 : 0 ≤ Real.exp (-r) * r ^ (αu * (M + 1 + k) - 1) := by positivity
    have := mul_le_mul_of_nonneg_left this (Real.exp_pos (-r)).le
    linarith
  · have : r ^ (α * (M + 1 + k) - 1) ≤ r ^ (αu * (M + 1 + k) - 1) :=
      Real.rpow_le_rpow_of_exponent_le h1.le (by nlinarith)
    have h2 : 0 ≤ Real.exp (-r) * r ^ (αl * (M + 1 + k) - 1) := by positivity
    have := mul_le_mul_of_nonneg_left this (Real.exp_pos (-r)).le
    linarith

lemma measurable_dαRMint (α x : ℝ) (M : ℕ) : Measurable (dαRMint α x M) := by
  unfold dαRMint Ew Ga Da Ga' Da' zz; fun_prop

/-- Uniform (in `α ∈ [αl, αu] ⊂ (1/2,1)`) integrable majorant of the `α`-derivative. -/
lemma norm_dαRMint_le_unif {α αl αu x r : ℝ} (hl : 1/2 < αl) (hu : αu < 1) (h1 : αl ≤ α)
    (h2 : α ≤ αu) (hx : 0 < x) (hr : 0 < r) :
    ‖dαRMint α x M r‖ ≤
      (((M + 1) * x + (M + 1) + x * (M + 1) * π + 1 + M * π) / (-Real.cos (π * αl) * x ^ 2)
        + (4 * x + 2 * x ^ 2 + 2 * x ^ 2 * π + 2 + 2 * x * π) / ((-Real.cos (π * αl)) ^ 2 * x ^ 4))
        / x ^ M * ((1 + |Real.log r|) * ∑ k ∈ Finset.range 4, (gk αl M k r + gk αu M k r)) := by
  have hα : 1/2 < α := by linarith
  have hα1 : α < 1 := by linarith
  have hcl : 0 < -Real.cos (π * αl) := cos_neg_of hl (by linarith)
  -- c(α) ≥ c(αl)
  have hcα : -Real.cos (π * αl) ≤ -Real.cos (π * α) := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos] : π * αl ≤ π * α)
    linarith
  have hc1 : -Real.cos (π * α) ≤ 1 := by linarith [Real.neg_one_le_cos (π * α)]
  set c := -Real.cos (π * α)
  set cl := -Real.cos (π * αl)
  have hc : 0 < c := lt_of_lt_of_le hcl hcα
  set L := |Real.log r|
  have hL : 0 ≤ L := abs_nonneg _
  set ρ := r ^ α
  have hρ : 0 ≤ ρ := Real.rpow_nonneg hr.le _
  have hE : 0 ≤ Ew α M r := by unfold Ew; positivity
  have hs1 : |Real.sin ((M + 1) * π * α)| ≤ 1 := abs_sin_le_one _
  have hs0 : |Real.sin (M * π * α)| ≤ 1 := abs_sin_le_one _
  have hd1 : |(M + 1) * π * Real.cos ((M + 1) * π * α)| ≤ (M + 1) * π := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (M + 1) * π)]
    have := abs_cos_le_one ((M + 1) * π * α)
    have h0 : (0:ℝ) ≤ (M + 1) * π := by positivity
    nlinarith
  have hd0 : |M * π * Real.cos (M * π * α)| ≤ M * π := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ M * π)]
    have := abs_cos_le_one (M * π * α)
    have h0 : (0:ℝ) ≤ M * π := by positivity
    nlinarith
  have hsθ0 : 0 ≤ Real.sin (π * α) := (sin_pos_of hα hα1).le
  have hsθ : Real.sin (π * α) ≤ 1 := Real.sin_le_one _
  refine (norm_dαRMint_le M hα hα1 hx hr).trans ?_
  -- crude bound of the bracket
  set W := (1 + L) * (1 + ρ + ρ ^ 2 + ρ ^ 3)
  have hW1 : 1 ≤ W := by nlinarith [pow_nonneg hρ 2, pow_nonneg hρ 3]
  have hWL : L ≤ W := by nlinarith [pow_nonneg hρ 2, pow_nonneg hρ 3]
  have hWρ : ρ ≤ W := by nlinarith [pow_nonneg hρ 2, pow_nonneg hρ 3]
  have hWρL : ρ * L ≤ W := by nlinarith [pow_nonneg hρ 2, pow_nonneg hρ 3]
  have hWρ2 : ρ ^ 2 ≤ W := by nlinarith [pow_nonneg hρ 2, pow_nonneg hρ 3]
  have hWρ2L : ρ ^ 2 * L ≤ W := by nlinarith [pow_nonneg hρ 2, pow_nonneg hρ 3, mul_nonneg (pow_nonneg hρ 2) hL]
  have hWρ3L : ρ ^ 3 * L ≤ W := by nlinarith [pow_nonneg hρ 2, pow_nonneg hρ 3, mul_nonneg (pow_nonneg hρ 3) hL]
  have hxpos : 0 < x ^ M := pow_pos hx M
  have hbr : (M + 1) * L * (x * |Real.sin ((M + 1) * π * α)| + ρ * |Real.sin (M * π * α)|)
          / (c * x ^ 2)
        + (x * |(M + 1) * π * Real.cos ((M + 1) * π * α)| + ρ * L * |Real.sin (M * π * α)|
            + ρ * |M * π * Real.cos (M * π * α)|) / (c * x ^ 2)
        + (x * |Real.sin ((M + 1) * π * α)| + ρ * |Real.sin (M * π * α)|) *
            (2 * ρ * (ρ * L) + 2 * x * (ρ * L * c + ρ * (π * Real.sin (π * α))))
          / (c ^ 2 * x ^ 4)
      ≤ (((M + 1) * x + (M + 1) + x * (M + 1) * π + 1 + M * π) / (cl * x ^ 2)
        + (4 * x + 2 * x ^ 2 + 2 * x ^ 2 * π + 2 + 2 * x * π) / (cl ^ 2 * x ^ 4)) * W := by
    have t1 : (M + 1) * L * (x * |Real.sin ((M + 1) * π * α)| + ρ * |Real.sin (M * π * α)|)
        / (c * x ^ 2) ≤ ((M + 1) * x * W + (M + 1) * W) / (cl * x ^ 2) := by
      apply div_le_div₀ (by positivity) _ (by positivity) (by gcongr)
      have : L * (x * |Real.sin ((M + 1) * π * α)| + ρ * |Real.sin (M * π * α)|) ≤ x * W + W := by
        have a1 : L * (x * |Real.sin ((M + 1) * π * α)|) ≤ x * W := by
          calc L * (x * |Real.sin ((M + 1) * π * α)|) ≤ L * (x * 1) := by gcongr
            _ = x * L := by ring
            _ ≤ x * W := by gcongr
        have a2 : L * (ρ * |Real.sin (M * π * α)|) ≤ W := by
          calc L * (ρ * |Real.sin (M * π * α)|) ≤ L * (ρ * 1) := by gcongr
            _ = ρ * L := by ring
            _ ≤ W := hWρL
        linarith
      have hM : (0:ℝ) ≤ M + 1 := by positivity
      nlinarith
    have t2 : (x * |(M + 1) * π * Real.cos ((M + 1) * π * α)| + ρ * L * |Real.sin (M * π * α)|
            + ρ * |M * π * Real.cos (M * π * α)|) / (c * x ^ 2)
        ≤ (x * (M + 1) * π * W + W + M * π * W) / (cl * x ^ 2) := by
      apply div_le_div₀ (by positivity) _ (by positivity) (by gcongr)
      have a1 : x * |(M + 1) * π * Real.cos ((M + 1) * π * α)| ≤ x * (M + 1) * π * W := by
        calc x * |(M + 1) * π * Real.cos ((M + 1) * π * α)| ≤ x * ((M + 1) * π) := by gcongr
          _ = x * (M + 1) * π * 1 := by ring
          _ ≤ x * (M + 1) * π * W := by gcongr
      have a2 : ρ * L * |Real.sin (M * π * α)| ≤ W := by
        calc ρ * L * |Real.sin (M * π * α)| ≤ ρ * L * 1 := by gcongr
          _ ≤ W := by rw [mul_one]; exact hWρL
      have a3 : ρ * |M * π * Real.cos (M * π * α)| ≤ M * π * W := by
        calc ρ * |M * π * Real.cos (M * π * α)| ≤ ρ * (M * π) := by gcongr
          _ = M * π * ρ := by ring
          _ ≤ M * π * W := by gcongr
      linarith
    have t3 : (x * |Real.sin ((M + 1) * π * α)| + ρ * |Real.sin (M * π * α)|) *
            (2 * ρ * (ρ * L) + 2 * x * (ρ * L * c + ρ * (π * Real.sin (π * α))))
          / (c ^ 2 * x ^ 4)
        ≤ (4 * x * W + 2 * x ^ 2 * W + 2 * x ^ 2 * π * W + 2 * W + 2 * x * π * W)
          / (cl ^ 2 * x ^ 4) := by
      apply div_le_div₀ (by positivity) _ (by positivity) (by gcongr)
      have b1 : x * |Real.sin ((M + 1) * π * α)| + ρ * |Real.sin (M * π * α)| ≤ x + ρ := by
        have := mul_le_mul_of_nonneg_left hs1 hx.le
        have := mul_le_mul_of_nonneg_left hs0 hρ
        linarith
      have b2 : 2 * ρ * (ρ * L) + 2 * x * (ρ * L * c + ρ * (π * Real.sin (π * α))) ≤
          2 * ρ ^ 2 * L + 2 * x * ρ * L + 2 * x * ρ * π := by
        have e1 : ρ * L * c ≤ ρ * L := by
          calc ρ * L * c ≤ ρ * L * 1 := by gcongr
            _ = ρ * L := by ring
        have e2 : ρ * (π * Real.sin (π * α)) ≤ ρ * π := by
          calc ρ * (π * Real.sin (π * α)) ≤ ρ * (π * 1) := by gcongr
            _ = ρ * π := by ring
        nlinarith
      have hb2nn : 0 ≤ 2 * ρ * (ρ * L) + 2 * x * (ρ * L * c + ρ * (π * Real.sin (π * α))) := by
        positivity
      calc (x * |Real.sin ((M + 1) * π * α)| + ρ * |Real.sin (M * π * α)|) *
            (2 * ρ * (ρ * L) + 2 * x * (ρ * L * c + ρ * (π * Real.sin (π * α))))
          ≤ (x + ρ) * (2 * ρ ^ 2 * L + 2 * x * ρ * L + 2 * x * ρ * π) := by
            apply mul_le_mul b1 b2 hb2nn (by positivity)
        _ = 2 * x * (ρ ^ 2 * L) + 2 * x ^ 2 * (ρ * L) + 2 * x ^ 2 * π * ρ + 2 * (ρ ^ 3 * L)
            + 2 * x * (ρ ^ 2 * L) + 2 * x * π * ρ ^ 2 := by ring
        _ ≤ 2 * x * W + 2 * x ^ 2 * W + 2 * x ^ 2 * π * W + 2 * W + 2 * x * W + 2 * x * π * W := by
            gcongr
        _ = _ := by ring
    have e : (((M + 1) * x + (M + 1) + x * (M + 1) * π + 1 + M * π) / (cl * x ^ 2)
        + (4 * x + 2 * x ^ 2 + 2 * x ^ 2 * π + 2 + 2 * x * π) / (cl ^ 2 * x ^ 4)) * W
        = ((M + 1) * x * W + (M + 1) * W) / (cl * x ^ 2)
          + (x * (M + 1) * π * W + W + M * π * W) / (cl * x ^ 2)
          + (4 * x * W + 2 * x ^ 2 * W + 2 * x ^ 2 * π * W + 2 * W + 2 * x * π * W)
            / (cl ^ 2 * x ^ 4) := by ring
    rw [e]; linarith
  -- Ew * W ≤ (1 + L) Σ (gk αl + gk αu)
  have hEW : Ew α M r * W ≤ (1 + L) * ∑ k ∈ Finset.range 4, (gk αl M k r + gk αu M k r) := by
    have hsum : Ew α M r * (1 + ρ + ρ ^ 2 + ρ ^ 3) = ∑ k ∈ Finset.range 4, gk α M k r := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [← Ew_mul_pow M hr 0, ← Ew_mul_pow M hr 1, ← Ew_mul_pow M hr 2, ← Ew_mul_pow M hr 3]
      ring
    calc Ew α M r * W = (1 + L) * (Ew α M r * (1 + ρ + ρ ^ 2 + ρ ^ 3)) := by simp only [W]; ring
      _ = (1 + L) * ∑ k ∈ Finset.range 4, gk α M k r := by rw [hsum]
      _ ≤ _ := by
        gcongr with k hk
        exact gk_le_two hr h1 h2 M k
  set K := ((M + 1) * x + (M + 1) + x * (M + 1) * π + 1 + M * π) / (cl * x ^ 2)
        + (4 * x + 2 * x ^ 2 + 2 * x ^ 2 * π + 2 + 2 * x * π) / (cl ^ 2 * x ^ 4)
  have hK : 0 ≤ K := by positivity
  calc Ew α M r / x ^ M * ((M + 1) * L * (x * |Real.sin ((M + 1) * π * α)| +
          ρ * |Real.sin (M * π * α)|) / (c * x ^ 2)
        + (x * |(M + 1) * π * Real.cos ((M + 1) * π * α)| + ρ * L * |Real.sin (M * π * α)|
            + ρ * |M * π * Real.cos (M * π * α)|) / (c * x ^ 2)
        + (x * |Real.sin ((M + 1) * π * α)| + ρ * |Real.sin (M * π * α)|) *
            (2 * ρ * (ρ * L) + 2 * x * (ρ * L * c + ρ * (π * Real.sin (π * α))))
          / (c ^ 2 * x ^ 4))
      ≤ Ew α M r / x ^ M * (K * W) := mul_le_mul_of_nonneg_left hbr (div_nonneg hE hxpos.le)
    _ = K / x ^ M * (Ew α M r * W) := by ring
    _ ≤ K / x ^ M * ((1 + L) * ∑ k ∈ Finset.range 4, (gk αl M k r + gk αu M k r)) :=
        mul_le_mul_of_nonneg_left hEW (div_nonneg hK hxpos.le)

/-- **Differentiation of `R_M` in `α` under the integral sign.** -/
theorem hasDerivAt_RM_alpha {α₀ x : ℝ} (hα : 1/2 < α₀) (hα1 : α₀ < 1) (hx : 0 < x) :
    HasDerivAt (fun α => RM α x M) (-(1 / π : ℂ) * ∫ r in Ioi (0:ℝ), dαRMint α₀ x M r) α₀ := by
  set δ := min (α₀ - 1/2) (1 - α₀) / 2
  have hδ : 0 < δ := by simp only [δ]; apply div_pos (lt_min (by linarith) (by linarith)); norm_num
  set αl := α₀ - δ
  set αu := α₀ + δ
  have hl : 1/2 < αl := by
    simp only [αl, δ]
    have := min_le_left (α₀ - 1/2) (1 - α₀)
    linarith
  have hu : αu < 1 := by
    simp only [αu, δ]
    have := min_le_right (α₀ - 1/2) (1 - α₀)
    linarith
  have hball : ∀ α ∈ Metric.ball α₀ δ, αl ≤ α ∧ α ≤ αu := by
    intro α hα'
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hα'
    constructor <;> simp only [αl, αu] <;> linarith [hα'.1, hα'.2]
  have hαl0 : 0 < αl := by linarith
  have hαu0 : 0 < αu := by linarith
  set K := ((M + 1) * x + (M + 1) + x * (M + 1) * π + 1 + M * π) / (-Real.cos (π * αl) * x ^ 2)
        + (4 * x + 2 * x ^ 2 + 2 * x ^ 2 * π + 2 + 2 * x * π) / ((-Real.cos (π * αl)) ^ 2 * x ^ 4)
  set bnd : ℝ → ℝ := fun r =>
    K / x ^ M * ((1 + |Real.log r|) * ∑ k ∈ Finset.range 4, (gk αl M k r + gk αu M k r))
  have hbnd : IntegrableOn bnd (Ioi 0) := by
    have hterm : ∀ k ∈ Finset.range 4, IntegrableOn (fun r => (gk αl M k r + gk αl M k r *
        |Real.log r|) + (gk αu M k r + gk αu M k r * |Real.log r|)) (Ioi 0) := fun k _ =>
      ((integrableOn_gk M hαl0 k).add (integrableOn_gk_log hαl0 M k)).add
        ((integrableOn_gk M hαu0 k).add (integrableOn_gk_log hαu0 M k))
    have hs := (integrable_finsetSum _ hterm).const_mul (K / x ^ M)
    refine hs.congr (Filter.Eventually.of_forall fun r => ?_)
    show K / x ^ M * ∑ k ∈ Finset.range 4, ((gk αl M k r + gk αl M k r * |Real.log r|) +
      (gk αu M k r + gk αu M k r * |Real.log r|)) =
      K / x ^ M * ((1 + |Real.log r|) * ∑ k ∈ Finset.range 4, (gk αl M k r + gk αu M k r))
    rw [Finset.mul_sum (Finset.range 4) (fun k => gk αl M k r + gk αu M k r) (1 + |Real.log r|)]
    refine congrArg (K / x ^ M * ·) (Finset.sum_congr rfl fun k _ => ?_)
    ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun α r => RMint α x M r) (F' := fun α r => dαRMint α x M r) (x₀ := α₀)
    (μ := volume.restrict (Ioi 0)) (s := Metric.ball α₀ δ) (bound := bnd)
    (Metric.ball_mem_nhds α₀ hδ)
    (Filter.Eventually.of_forall fun α => (measurable_RMint α x M).aestronglyMeasurable)
    (integrableOn_RMint hα hα1 hx M)
    (measurable_dαRMint α₀ x M).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr α hα'
      obtain ⟨h1, h2⟩ := hball α hα'
      exact norm_dαRMint_le_unif M hl hu h1 h2 hx hr)
    hbnd
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr α hα'
      obtain ⟨h1, h2⟩ := hball α hα'
      exact hasDerivAt_RMint_alpha (M := M) (x := x) (r := r) (α := α) (by linarith) (by linarith)
        hx hr)
  unfold RM
  exact hmain.2.const_mul _

end PaperVerify.MLZeros
