import Mathlib

/-!
# PS-14 · Coexistence criterion for the uniaxial Maier–Saupe free energy

Use the molecular field x = a S and inverse coupling b = 1/(2a).
For log Z(x) = x² R(x), the free energy is x²(b − R(x)).
The positive isotropic cubic coefficient pushes the maximum of R away
from zero. The angular bound P₂ ≤ 1 gives the tail cutoff x = 10.
For a continuous extension R with R(0)=1/10 and R'(0)=1/105, prove
global coexistence and a uniform separation of ordered minimizers from
the isotropic state on the prolate branch. Deriving the removable
singularity and derivative from the continuum integral is a separate step.
-/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
namespace Coelestis.SoftMatter

noncomputable def maierSaupeAngularZ (x : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, Real.exp (x * ((3 * u ^ 2 - 1) / 2)) / 2

/-- Upper envelope from the actual orientational integral. -/
theorem maierSaupe_logZ_le (x : ℝ) (hx : 0 ≤ x) :
    Real.log (maierSaupeAngularZ x) ≤ x := by
  let f := fun u : ℝ => Real.exp (x * ((3 * u ^ 2 - 1) / 2)) / 2
  have hp : 0 < maierSaupeAngularZ x := by
    have h : (∫ _u in (-1 : ℝ)..1, Real.exp (-x / 2) / 2) ≤ maierSaupeAngularZ x := by
      refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        intervalIntegrable_const ((by fun_prop : Continuous f).intervalIntegrable _ _) ?_
      intro u _
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hx (sq_nonneg u)]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    exact lt_of_lt_of_le (mul_pos (by norm_num) (by positivity)) h
  apply (Real.log_le_iff_le_exp hp).mpr
  have h : maierSaupeAngularZ x ≤ ∫ _u in (-1 : ℝ)..1, Real.exp x / 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      ((by fun_prop : Continuous f).intervalIntegrable _ _) intervalIntegrable_const ?_
    intro u hu
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hs : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    nlinarith [mul_le_mul_of_nonneg_left hs hx]
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- At the critical inverse coupling the two global minima have equal
energy. Above it the isotropic state is strictly preferred; below it
all states between zero and the selected minimizer lose to that
minimizer. Here x is a molecular field, not the order parameter itself. -/
theorem maierSaupe_prolate_coexistence (R : ℝ → ℝ) (hc : Continuous R)
    (hr : ∀ x, 0 ≤ x → Real.log (maierSaupeAngularZ x) = x ^ 2 * R x)
    (h0 : R 0 = 1 / 10) (hd : HasDerivAt R (1 / 105) 0) :
    let F := fun b x : ℝ => b * x ^ 2 - Real.log (maierSaupeAngularZ x)
    ∃ b y : ℝ, 1 / 10 < b ∧ 0 < y ∧ F b 0 = 0 ∧ F b y = 0 ∧
      (∀ x, 0 ≤ x → 0 ≤ F b x) ∧
      (∀ c, b < c → ∀ x, 0 < x → 0 < F c x) ∧
      (∀ c, c < b → ∀ x ∈ Ico 0 y, F c y < F c x) := by
  intro F
  have hpos := hd.tendsto_slope_zero_right.eventually
    (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 105))
  obtain ⟨u, hu, hv⟩ := (hpos.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 10))).exists
  change 0 < u⁻¹ • (R (0 + u) - R 0) at hu
  rw [zero_add, smul_eq_mul] at hu
  have hu' : R 0 < R u := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hv.1.le)
      (sub_nonpos.mpr h))) hu
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 10).Nonempty from ⟨u, hv.1.le, hv.2.le⟩) hc.continuousOn
  have hb : 1 / 10 < R y := by
    rw [← h0]
    exact hu'.trans_le (hmax ⟨hv.1.le, hv.2.le⟩)
  have hyp : 0 < y := hy.1.lt_of_ne (by intro he; rw [← he, h0] at hb; exact lt_irrefl _ hb)
  have bound (x : ℝ) (hx : 0 ≤ x) : R x ≤ R y := by
    rcases le_or_gt x 10 with h | h
    · exact hmax ⟨hx, h⟩
    have hl := maierSaupe_logZ_le x hx
    rw [hr x hx] at hl
    have hp : 0 < x := by linarith
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    exact hl.trans (by nlinarith [mul_lt_mul_of_pos_left hb (sq_pos_of_pos hp)])
  refine ⟨R y, y, hb, hyp, ?_, ?_, ?_, ?_, ?_⟩
  · simp [F, hr 0 le_rfl]
  · dsimp [F]; rw [hr y hyp.le]; ring
  · intro x hx
    dsimp [F]; rw [hr x hx]
    nlinarith [mul_le_mul_of_nonneg_left (bound x hx) (sq_nonneg x)]
  · intro c h x hx
    dsimp [F]; rw [hr x hx.le]
    nlinarith [mul_lt_mul_of_pos_left ((bound x hx.le).trans_lt h) (sq_pos_of_pos hx)]
  · intro c h x hx
    have hs : x ^ 2 < y ^ 2 := by nlinarith [hx.1, hx.2]
    dsimp [F]; rw [hr y hyp.le, hr x hx.1]
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hs),
      mul_le_mul_of_nonneg_left (bound x hx.1) (sq_nonneg x)]

end Coelestis.SoftMatter
