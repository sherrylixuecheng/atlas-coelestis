import Mathlib

/-!
# AC-33 · Global isothermal branch of the dimensionless Bernoulli relation (part of AC-16)

Write x = r/r_s and w = v/c. With the critical isothermal mass flux,
the reduced Bernoulli relation is w²/2−ln w = 2 ln x+2/x−3/2.
The right-hand side has its unique minimum 1/2 at x=1. The left-hand
side decreases up to w=1 and increases thereafter, and attains every
larger value on both branches. Combining the supersonic inner root
with the subsonic outer root gives a unique Mach value at every
positive radius. Differentiability through the sonic radius and
the polytropic problem are outside this result.
-/

set_option autoImplicit false
namespace Coelestis.Astrophysics

open Set

noncomputable def bondiMachPotential (w : ℝ) : ℝ := w ^ 2 / 2 - Real.log w

noncomputable def bondiRadiusPotential (x : ℝ) : ℝ := 2 * Real.log x + 2 / x - 3 / 2

/-- The physically selected, inward-accelerating branch of the isothermal relation. -/
def IsBondiIsothermalMach (x w : ℝ) : Prop :=
  0 < w ∧ bondiMachPotential w = bondiRadiusPotential x ∧
    (x < 1 → 1 < w) ∧ (1 < x → w < 1) ∧ (x = 1 → w = 1)

/-- The critical Bernoulli right-hand side is strictly above the sonic value away from x=1. -/
theorem bondi_radiusPotential_gt {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) :
    1 / 2 < bondiRadiusPotential x := by
  have hi : x⁻¹ ≠ 1 := by
    intro h
    apply hne
    simpa only [inv_inv, inv_one] using congrArg Inv.inv h
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr hx) hi
  rw [Real.log_inv] at h
  unfold bondiRadiusPotential
  rw [show 2 / x = 2 * x⁻¹ from div_eq_mul_inv _ _]
  linarith

/-- Existence and uniqueness of each critical isothermal Mach root on the chosen side. -/
theorem bondi_isothermal_mach_unique (x : ℝ) (hx : 0 < x) :
    ∃! w : ℝ, IsBondiIsothermalMach x w := by
  have hDeriv (w : ℝ) (hw : 0 < w) :
      HasDerivAt bondiMachPotential (w - 1 / w) w := by
    apply ((((hasDerivAt_id' w).pow 2).div_const 2).sub
      (Real.hasDerivAt_log hw.ne')).congr_deriv
    norm_num [one_div] <;> ring
  have hCont : ContinuousOn bondiMachPotential (Ioi 0) :=
    fun w hw => (hDeriv w hw).continuousAt.continuousWithinAt
  have hAnti : StrictAntiOn bondiMachPotential (Ioc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
      (hCont.mono fun _ hw => hw.1)
    intro w hw
    rw [interior_Ioc] at hw
    rw [(hDeriv w hw.1).deriv]
    exact sub_neg.mpr ((lt_div_iff₀ hw.1).mpr (by
      nlinarith [mul_pos hw.1 (sub_pos.mpr hw.2)]))
  have hMono : StrictMonoOn bondiMachPotential (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 1)
      (hCont.mono fun w hw => show 0 < w from zero_lt_one.trans_le (show 1 ≤ w from hw))
    intro w hw
    rw [interior_Ici] at hw
    change 1 < w at hw
    have hw0 : 0 < w := zero_lt_one.trans hw
    rw [(hDeriv w hw0).deriv]
    exact sub_pos.mpr ((div_lt_iff₀ hw0).mpr (by
      nlinarith [mul_pos hw0 (sub_pos.mpr hw)]))
  have hAtOne : bondiMachPotential 1 = 1 / 2 := by norm_num [bondiMachPotential]
  rcases lt_trichotomy x 1 with hxSmall | rfl | hxLarge
  · let H := bondiRadiusPotential x
    have hH : 1 / 2 < H := bondi_radiusPotential_gt hx hxSmall.ne
    let B := 2 * H + 2
    have hB : 1 ≤ B := by dsimp [B]; linarith
    have hUpper : H ≤ bondiMachPotential B := by
      have hLog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hB)
      unfold bondiMachPotential
      dsimp [B] at hLog ⊢
      nlinarith [sq_nonneg H]
    obtain ⟨w, hw, hEq⟩ := intermediate_value_Icc hB
      (hCont.mono fun y hy => zero_lt_one.trans_le hy.1)
      (show H ∈ Icc (bondiMachPotential 1) (bondiMachPotential B) by rw [hAtOne]; exact ⟨hH.le, hUpper⟩)
    have hwGt : 1 < w := hw.1.lt_of_ne (by intro h; rw [← h, hAtOne] at hEq; linarith)
    refine ⟨w, ⟨zero_lt_one.trans hwGt, hEq, fun _ => hwGt,
      fun h => (lt_asymm hxSmall h).elim, fun h => (hxSmall.ne h).elim⟩, ?_⟩
    intro u hu
    exact hMono.injOn ((hu.2.2.1 hxSmall).le) hwGt.le (hu.2.1.trans hEq.symm)
  · refine ⟨1, ⟨one_pos, ?_, fun h => (lt_irrefl 1 h).elim,
      fun h => (lt_irrefl 1 h).elim, fun _ => rfl⟩, fun u hu => hu.2.2.2.2 rfl⟩
    norm_num [bondiMachPotential, bondiRadiusPotential]
  · let H := bondiRadiusPotential x
    have hH : 1 / 2 < H := bondi_radiusPotential_gt hx hxLarge.ne'
    let A := Real.exp (-H)
    have hA0 : 0 < A := Real.exp_pos _
    have hA1 : A ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hUpper : H ≤ bondiMachPotential A := by
      unfold bondiMachPotential
      dsimp [A]
      rw [Real.log_exp]
      nlinarith [sq_nonneg A]
    obtain ⟨w, hw, hEq⟩ := intermediate_value_Icc' hA1
      (hCont.mono fun y hy => hA0.trans_le hy.1)
      (show H ∈ Icc (bondiMachPotential 1) (bondiMachPotential A) by rw [hAtOne]; exact ⟨hH.le, hUpper⟩)
    have hwLt : w < 1 := hw.2.lt_of_ne (by intro h; rw [h, hAtOne] at hEq; linarith)
    have hw0 := hA0.trans_le hw.1
    refine ⟨w, ⟨hw0, hEq, fun h => (lt_asymm hxLarge h).elim,
      fun _ => hwLt, fun h => (hxLarge.ne' h).elim⟩, ?_⟩
    intro u hu
    exact hAnti.injOn ⟨hu.1, (hu.2.2.2.1 hxLarge).le⟩ ⟨hw0, hwLt.le⟩ (hu.2.1.trans hEq.symm)

end Coelestis.Astrophysics
