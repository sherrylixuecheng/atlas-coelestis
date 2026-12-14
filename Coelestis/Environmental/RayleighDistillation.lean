import ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability

/-!
# EG-04 · Rayleigh distillation fractionation (proof)

Proofs of the statements in `CoelestisStatements/Environmental/RayleighDistillation.lean`, under the
same names.

Proof sketch:
1. `x ↦ H0 (x / L0) ^ α` has derivative `α H0 (x / L0) ^ α / x` (power rule for `rpow`).
2. If `H` obeys `H' = α H / x`, then `g x = H x / x ^ α` has derivative `0` on `(0, L0)` and is
   continuous on `(0, L0]`; the mean value theorem on `[x, L0]` gives `g x = g L0`, i.e.
   `H x = H0 (x / L0) ^ α`.
3. Divide by `x` for the residual ratio (rewritten with FormalChem's `rayleighR`), and subtract from
   the initial amounts for the accumulated product.

Catalogue id EG-04 (propositions EG-04.1–EG-04.3).
-/

namespace Coelestis.Environmental

open Set
open ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability (rayleighR)

/-- **The Rayleigh law has the explicit solution `N_h = N_h⁰ (N_l / N_l⁰) ^ α`.** For an initial light
amount `L0 > 0` and heavy amount `H0`, the function `x ↦ H0 * (x / L0) ^ α` satisfies
`dN_h / dN_l = α N_h / N_l` at every positive light amount `x`, and takes the value `H0` at `x = L0`. -/
theorem rayleigh_solution (α L0 H0 : ℝ) (hL0 : 0 < L0) :
    (∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y => H0 * (y / L0) ^ α) (α * (H0 * (x / L0) ^ α) / x) x) ∧
    H0 * (L0 / L0) ^ α = H0 := by
  refine ⟨fun x hx => ?_, by rw [div_self hL0.ne', Real.one_rpow, mul_one]⟩
  have hx0 : 0 < x / L0 := div_pos hx hL0
  have h1 : HasDerivAt (fun y : ℝ => y / L0) (1 / L0) x := by
    simpa using (hasDerivAt_id x).div_const L0
  have h2 := (h1.rpow_const (p := α) (Or.inl hx0.ne')).const_mul H0
  convert h2 using 1
  rw [Real.rpow_sub_one hx0.ne']
  field_simp

/-- Rayleigh's law fixes the heavy amount: `H x = H0 (x / L0) ^ α` on `(0, L0]`. -/
private theorem amount_eq {α L0 H0 : ℝ} {H : ℝ → ℝ}
    (hLaw : ∀ x ∈ Ioo 0 L0, HasDerivAt H (α * H x / x) x)
    (hCont : ContinuousOn H (Ioc 0 L0)) (hInit : H L0 = H0) :
    ∀ x ∈ Ioc 0 L0, H x = H0 * (x / L0) ^ α := by
  intro x hx
  have hL0 : 0 < L0 := hx.1.trans_le hx.2
  set g : ℝ → ℝ := fun y => H y / y ^ α with hg
  have hgx : g x = g L0 := by
    rcases hx.2.lt_or_eq with hlt | heq
    · have hsub : Icc x L0 ⊆ Ioc 0 L0 := fun y hy => ⟨hx.1.trans_le hy.1, hy.2⟩
      have hgc : ContinuousOn g (Icc x L0) := by
        refine (hCont.mono hsub).div ?_ ?_
        · exact continuousOn_id.rpow_const fun y hy => Or.inl (hx.1.trans_le hy.1).ne'
        · intro y hy
          exact (Real.rpow_pos_of_pos (hx.1.trans_le hy.1) α).ne'
      have hgd : ∀ y ∈ Ioo x L0, HasDerivAt g 0 y := by
        intro y hy
        have hy0 : 0 < y := hx.1.trans hy.1
        have hp := Real.rpow_pos_of_pos hy0 α
        have hd := (hLaw y ⟨hy0, hy.2⟩).div
          ((hasDerivAt_id y).rpow_const (p := α) (Or.inl hy0.ne')) hp.ne'
        show HasDerivAt (H / fun y => id y ^ α) 0 y
        refine hd.congr_deriv ?_
        simp only [id]
        rw [Real.rpow_sub_one hy0.ne']
        field_simp
        ring
      obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ => (0 : ℝ)) hlt hgc hgd
      have hne : L0 - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have := (eq_div_iff hne).mp hslope
      linarith
    · rw [heq]
  have hxp := Real.rpow_pos_of_pos hx.1 α
  have hLp := Real.rpow_pos_of_pos hL0 α
  simp only [hg, hInit] at hgx
  rw [Real.div_rpow hx.1.le hL0.le]
  rw [div_eq_div_iff hxp.ne' hLp.ne'] at hgx
  field_simp
  linarith

/-- **Residual reservoir: `R = R₀ f ^ (α - 1)`.** If the heavy amount `H` obeys Rayleigh's law
`dN_h / dN_l = α N_h / N_l` for light amounts `0 < x < L0`, is continuous on `(0, L0]` and starts at
`H L0 = H0`, then at every light amount `0 < x ≤ L0` the reservoir ratio is
`H x / x = (H0 / L0) * (x / L0) ^ (α - 1)`, i.e. `R = R₀ f ^ (α - 1)` with `f = x / L0`. -/
theorem rayleigh_residual_ratio {α L0 H0 : ℝ} {H : ℝ → ℝ}
    (hLaw : ∀ x ∈ Ioo 0 L0, HasDerivAt H (α * H x / x) x)
    (hCont : ContinuousOn H (Ioc 0 L0)) (hInit : H L0 = H0) :
    ∀ x ∈ Ioc 0 L0, H x / x = rayleighR (H0 / L0) α (x / L0) := by
  intro x hx
  have hL0 : 0 < L0 := hx.1.trans_le hx.2
  rw [amount_eq hLaw hCont hInit x hx, rayleighR, Real.rpow_sub_one (div_pos hx.1 hL0).ne']
  field_simp

/-- **Accumulated product: `R_acc = R₀ (1 - f ^ α) / (1 - f)`.** Under the hypotheses of
`rayleigh_residual_ratio`, when the light amount has fallen to `0 < x < L0`, the material removed so
far (heavy `H0 - H x`, light `L0 - x`) has isotope ratio
`(H0 - H x) / (L0 - x) = (H0 / L0) * (1 - f ^ α) / (1 - f)` with `f = x / L0`. -/
theorem rayleigh_product_ratio {α L0 H0 : ℝ} {H : ℝ → ℝ}
    (hLaw : ∀ x ∈ Ioo 0 L0, HasDerivAt H (α * H x / x) x)
    (hCont : ContinuousOn H (Ioc 0 L0)) (hInit : H L0 = H0) :
    ∀ x ∈ Ioo 0 L0,
      (H0 - H x) / (L0 - x) = H0 / L0 * (1 - (x / L0) ^ α) / (1 - x / L0) := by
  intro x hx
  have hL0 : 0 < L0 := hx.1.trans hx.2
  rw [amount_eq hLaw hCont hInit x ⟨hx.1, hx.2.le⟩]
  have h1 : L0 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  rw [show 1 - x / L0 = (L0 - x) / L0 by field_simp]
  field_simp

end Coelestis.Environmental
