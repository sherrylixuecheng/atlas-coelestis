import PaperVerify.Hankel.ML
import PaperVerify.MLZerosBackward

/-! # ML zeros paper: the Hankel representation (eq:rep), proved

For `1/2 < α < 1` and `x > 0`,
`E_α(-ix) = (1/α) e^{w} - (sin πα/π) ∫_0^∞ e^{-r} r^{α-1} z/D(r) dr`, `z = -ix`,
`w = x^{1/α} e^{-iπ/(2α)}`. Consequently `lem:eta` and the `cor:backward` ingredients hold
for `𝓔(x) = E_α(-ix)` without any hypothesis. -/

open Complex MeasureTheory Set Filter Topology PaperVerify.Hankel

namespace PaperVerify.MLZeros

lemma zix_eq (x : ℝ) : (⟨0, -x⟩ : ℂ) = (x : ℂ) * (-I) := by
  apply Complex.ext <;> simp

lemma arg_zix {x : ℝ} (hx : 0 < x) : arg (⟨0, -x⟩ : ℂ) = -(Real.pi / 2) := by
  rw [zix_eq, arg_real_mul _ hx, arg_neg_I]

lemma norm_zix {x : ℝ} (hx : 0 < x) : ‖(⟨0, -x⟩ : ℂ)‖ = x := by
  rw [zix_eq, norm_mul, norm_neg, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hx]

lemma exp_log_zix {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    cexp (log (⟨0, -x⟩ : ℂ) / α) = wexp α x := by
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hlog : log (⟨0, -x⟩ : ℂ) = (Real.log x : ℂ) + (-(Real.pi / 2) : ℝ) * I := by
    apply Complex.ext
    · simp [log_re, norm_zix hx]
    · simp [log_im, arg_zix hx]
  rw [hlog, wexp, Real.rpow_def_of_pos hx, ofReal_exp]
  rw [← exp_add]
  congr 1
  push_cast
  field_simp

/-- **(eq:rep)**, proved. -/
theorem hankel_rep {α : ℝ} (hα : 1/2 < α) (hα1 : α < 1) {x : ℝ} (hx : 0 < x) :
    PaperVerify.Fractional.mittagLeffler α 1 (⟨0, -x⟩ : ℂ) =
      (1 / α : ℂ) * cexp (wexp α x) +
      -((Real.sin (Real.pi * α) / Real.pi : ℝ) : ℂ) *
        ∫ r in Ioi (0:ℝ), ((Real.exp (-r) * r ^ (α - 1) : ℝ) : ℂ) * ((⟨0, -x⟩ : ℂ) / Dr α x r) := by
  have hα0 : 0 < α := by linarith
  set z : ℂ := ⟨0, -x⟩ with hzdef
  have hz : z ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [z] at this; linarith
  have harg : |arg z| < α * Real.pi := by
    rw [arg_zix hx, abs_neg, abs_of_pos (by positivity)]; nlinarith [Real.pi_pos]
  rw [ML_collapsed hα0 hα1 hz harg, exp_log_zix hα0 hx]
  -- the two rays
  obtain ⟨δ1, hδ1, hd1⟩ := den_lower hα0 hα1 hz harg abs_pi
  obtain ⟨δ2, hδ2, hd2⟩ := den_lower hα0 hα1 hz harg abs_neg_pi
  set G : ℝ → ℂ := fun r => ((Real.exp (-r) * r ^ (α - 1) : ℝ) : ℂ) * (z / Dr α x r) with hG
  have hpt : ∀ v : ℝ, Phi α z (v + (Real.pi : ℂ) * I) - Phi α z (v + ((-Real.pi : ℝ) : ℂ) * I) =
      Real.exp v • (G (Real.exp v) * (-(2 * I * Real.sin (Real.pi * α)))) := by
    intro v
    set ρ := Real.exp v with hρ
    have hρ0 : 0 < ρ := Real.exp_pos v
    set A : ℂ := ((ρ ^ α : ℝ) : ℂ) with hA
    obtain ⟨e1, he1⟩ : ∃ e, e = cexp (α * Real.pi * I) := ⟨_, rfl⟩
    obtain ⟨e2, he2⟩ : ∃ e, e = cexp (-(α * Real.pi * I)) := ⟨_, rfl⟩
    have he12 : e1 * e2 = 1 := by rw [he1, he2, ← exp_add]; simp
    have hc2 : e1 + e2 = 2 * (Real.cos (Real.pi * α) : ℂ) := by
      rw [ofReal_cos, two_cos, he1, he2]; push_cast; ring_nf
    have hs2 : e1 - e2 = 2 * I * (Real.sin (Real.pi * α) : ℂ) := by
      have h := two_sin ((Real.pi : ℂ) * α)
      rw [ofReal_sin, he1, he2]; push_cast
      rw [show (Real.pi : ℂ) * α * I = α * Real.pi * I by ring,
        show -((Real.pi : ℂ) * α) * I = -(α * Real.pi * I) by ring] at h
      linear_combination (-I) * h + (cexp (α * Real.pi * I) - cexp (-(α * Real.pi * I))) * I_sq
    have hexpα : ∀ c : ℝ, cexp (α * ((v : ℂ) + c * I)) = A * cexp (α * c * I) := fun c => by
      rw [show (α : ℂ) * ((v : ℂ) + c * I) = ((α * v : ℝ) : ℂ) + α * c * I by push_cast; ring,
        exp_add, ← ofReal_exp, hA, Real.rpow_def_of_pos hρ0, hρ, Real.log_exp]
      congr 2; ring
    have hexp1 : ∀ c : ℝ, cexp ((c : ℂ) * I) = -1 → cexp (cexp ((v : ℂ) + c * I)) =
        ((Real.exp (-ρ) : ℝ) : ℂ) := fun c hc => by
      have h1 : cexp ((v : ℂ) + c * I) = -(ρ : ℂ) := by rw [exp_add, hc, hρ, ofReal_exp]; ring
      rw [h1, ofReal_exp (-ρ), ofReal_neg]
    have hd1' : A * e1 - z ≠ 0 := by
      intro h; have := hd1 v; rw [hexpα, show (α : ℂ) * (Real.pi : ℝ) * I = α * Real.pi * I by rfl,
        ← he1, h, norm_zero] at this; linarith
    have hd2' : A * e2 - z ≠ 0 := by
      intro h; have := hd2 v
      rw [hexpα, show (α : ℂ) * ((-Real.pi : ℝ) : ℂ) * I = -(α * Real.pi * I) by push_cast; ring,
        ← he2, h, norm_zero] at this; linarith
    have hDr : Dr α x ρ = (A * e1 - z) * (A * e2 - z) := by
      unfold Dr
      rw [← hzdef]
      linear_combination (-(A ^ 2)) * he12 + A * z * hc2
    unfold Phi
    rw [hexp1 _ exp_pi_I', hexp1 _ exp_neg_pi_I', hexpα, hexpα]
    rw [show (α : ℂ) * (Real.pi : ℝ) * I = α * Real.pi * I by rfl,
      show (α : ℂ) * ((-Real.pi : ℝ) : ℂ) * I = -(α * Real.pi * I) by push_cast; ring, ← he1, ← he2]
    simp only [hG]
    rw [hDr, real_smul, Real.rpow_sub_one hρ0.ne', ofReal_mul, ofReal_div, ← hA]
    obtain ⟨S, hS⟩ : ∃ S : ℂ, S = (Real.sin (Real.pi * α) : ℂ) := ⟨_, rfl⟩
    rw [← hS] at hs2 ⊢
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    rw [div_sub_div _ _ hd1' hd2']
    field_simp
    linear_combination (-(A * z)) * hs2
  have hint1 := integrable_Phi_ray hα0 hα1 hz harg abs_pi Real.cos_pi
  have hint2 := integrable_Phi_ray hα0 hα1 hz harg abs_neg_pi cos_neg_pi'
  have hsub : -(∫ v : ℝ, Phi α z (v + ((-Real.pi : ℝ) : ℂ) * I)) +
      ∫ v : ℝ, Phi α z (v + (Real.pi : ℂ) * I) =
      (∫ r in Ioi (0:ℝ), G r) * (-(2 * I * Real.sin (Real.pi * α))) := by
    rw [← MeasureTheory.integral_mul_const, ← integral_comp_exp, neg_add_eq_sub,
      ← integral_sub hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun v => hpt v)
  rw [hsub]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- **lem:eta**, unconditional: `x E_α(-ix) → -i/Γ(1-α)` for `1/2 < α < 1`. -/
theorem lem_eta_ML {α : ℝ} (hα : 1/2 < α) (hα1 : α < 1) :
    Tendsto (fun x : ℝ => (x : ℂ) * PaperVerify.Fractional.mittagLeffler α 1 (⟨0, -x⟩ : ℂ)) atTop
      (𝓝 (-I / (Real.Gamma (1 - α) : ℂ))) :=
  lem_eta hα hα1 _ fun _ hx => hankel_rep hα hα1 hx

/-- **cor:backward ingredients**, unconditional, for `𝓔(x) = E_α(-ix)`. -/
theorem backward_ingredients_ML {α : ℝ} (hα : 1/2 < α) (hα1 : α < 1)
    {η : ℕ → ℝ} (hη : Tendsto η atTop atTop) (hpos : ∀ n, 0 < η n)
    (hne : ∀ n, PaperVerify.Fractional.mittagLeffler α 1 (⟨0, -η n⟩ : ℂ) ≠ 0) :
    Tendsto (fun x : ℝ => PaperVerify.Fractional.mittagLeffler α 1 (⟨0, -x⟩ : ℂ)) atTop (𝓝 0) ∧
      ∃ ω > 0, ∀ n, ω ≤ η n * ‖PaperVerify.Fractional.mittagLeffler α 1 (⟨0, -η n⟩ : ℂ)‖ :=
  backward_ingredients hα hα1 (fun x => PaperVerify.Fractional.mittagLeffler α 1 (⟨0, -x⟩ : ℂ))
    (fun _ hx => hankel_rep hα hα1 hx) hη hpos hne

end PaperVerify.MLZeros
