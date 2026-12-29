import Coelestis.Astrophysics.BondiPhysicalFields

/-!
# AC-16 · Positive-radius regularity of the selected transonic profiles

The Mach number is selected by the critical Bernoulli relation on the
supersonic branch inside the sonic radius and the subsonic branch outside it.
Away from the sonic point the derivative of the Mach potential is nonzero,
so local inversion makes the selected profile differentiable. At the sonic
point the existing branch theorem supplies the derivative. The polytropic
part requires 1 < γ < 5/3. The result concerns the steady radial profile.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Set Filter
open scoped Topology

private theorem selected_profile_derivative
    {F H m : ℝ → ℝ} {x dF dH : ℝ} {radiusSide machSide : Set ℝ}
    (hF : HasStrictDerivAt F dF (m x)) (hNonzero : dF ≠ 0)
    (hH : HasDerivAt H dH x) (hEq : F (m x) = H x)
    (hRadius : radiusSide ∈ 𝓝 x) (hMach : machSide ∈ 𝓝 (m x))
    (hSelect : ∀ y ∈ radiusSide, ∀ w ∈ machSide, F w = H y → m y = w) :
    HasDerivAt m (dF⁻¹ * dH) x := by
  let inverse := hF.localInverse _ _ _ hNonzero
  have hInv : HasDerivAt inverse dF⁻¹ (H x) := by
    rw [← hEq]
    exact (hF.to_localInverse hNonzero).hasDerivAt
  let branch := fun y => inverse (H y)
  have hBranch : HasDerivAt branch (dF⁻¹ * dH) x := hInv.comp x hH
  have hValue : branch x = m x := by
    change inverse (H x) = m x
    rw [← hEq]
    exact (hF.eventually_left_inverse hNonzero).self_of_nhds
  have hNear : ∀ᶠ y in 𝓝 x, branch y ∈ machSide := by
    have hMapped : machSide ∈ 𝓝 (branch x) := by rwa [hValue]
    exact hBranch.continuousAt hMapped
  have hRight : ∀ᶠ y in 𝓝 (H x), F (inverse y) = y := by
    rw [← hEq]
    exact hF.eventually_right_inverse hNonzero
  apply hBranch.congr_of_eventuallyEq
  filter_upwards [hRadius, hNear, hH.continuousAt.eventually hRight] with y hy hw hfy
  exact hSelect y hy (branch y) hw hfy

private theorem isothermal_mach_strict_derivative {w : ℝ} (hw : 0 < w) :
    HasStrictDerivAt bondiMachPotential (w - w⁻¹) w := by
  apply ((((hasStrictDerivAt_id w).pow 2).div_const 2).sub
    (Real.hasStrictDerivAt_log_of_pos hw)).congr_deriv
  simp <;> ring

private theorem isothermal_radius_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt bondiRadiusPotential (2 * x⁻¹ - 2 * (x ^ 2)⁻¹) x := by
  unfold bondiRadiusPotential
  have hSum := ((Real.hasDerivAt_log hx.ne').const_mul (2 : ℝ)).fun_add
    ((hasDerivAt_inv hx.ne').const_mul (2 : ℝ))
  have hShift := hSum.sub_const (3 / 2)
  change HasDerivAt (fun y : ℝ => 2 * Real.log y + 2 * y⁻¹ - 3 / 2)
    (2 * x⁻¹ + 2 * (-(x ^ 2)⁻¹)) x at hShift
  simpa only [div_eq_mul_inv, mul_neg, sub_eq_add_neg] using hShift

private theorem two_powers_strict_derivative (a b u : ℝ) (hu : 0 < u) :
    HasStrictDerivAt (bondiTwoPowers a b)
      (a * b / (a + b) * u ^ (-b - 1) * (u ^ (a + b) - 1)) u := by
  have ha := (Real.hasStrictDerivAt_rpow_const_of_ne hu.ne' a).const_mul (b / (a + b))
  have hb := (Real.hasStrictDerivAt_rpow_const_of_ne hu.ne' (-b)).const_mul (a / (a + b))
  apply (ha.add hb).congr_deriv
  rw [mul_sub, mul_one, mul_assoc _ _ (u ^ (a + b)), ← Real.rpow_add hu,
    show -b - 1 + (a + b) = a - 1 by ring]
  ring

/-- The selected isothermal Mach profile is differentiable at every positive radius. -/
theorem bondi_isothermal_mach_differentiable (m : ℝ → ℝ)
    (hm : ∀ x, 0 < x → IsBondiIsothermalMach x (m x))
    (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ m x := by
  by_cases hSonic : x = 1
  · subst x
    exact (bondi_isothermal_sonic_derivative m hm).differentiableAt
  have hRoot := hm x hx
  have hRootNotOne : m x ≠ 1 := by
    rcases lt_or_gt_of_ne hSonic with hInner | hOuter
    · exact (hRoot.2.2.1 hInner).ne'
    · exact (hRoot.2.2.2.1 hOuter).ne
  have hNonzero : m x - (m x)⁻¹ ≠ 0 := by
    intro hZero
    have hEq := sub_eq_zero.mp hZero
    have hSquare : m x ^ 2 = 1 := by
      calc
        _ = (m x)⁻¹ * m x := by
          rw [pow_two]
          exact congrArg (fun t : ℝ => t * m x) hEq
        _ = 1 := inv_mul_cancel₀ hRoot.1.ne' 
    have hFact : (m x - 1) * (m x + 1) = 0 := by
      nlinarith only [hSquare]
    exact (mul_ne_zero (sub_ne_zero.mpr hRootNotOne) (add_pos hRoot.1 one_pos).ne') hFact
  have hF := isothermal_mach_strict_derivative hRoot.1
  have hH := isothermal_radius_derivative hx
  rcases lt_or_gt_of_ne hSonic with hInner | hOuter
  · apply (selected_profile_derivative hF hNonzero hH hRoot.2.1
      (Ioo_mem_nhds hx hInner) (Ioi_mem_nhds (hRoot.2.2.1 hInner)) ?_).differentiableAt
    intro y hy w hw hEq
    have hCandidate : IsBondiIsothermalMach y w :=
      ⟨one_pos.trans hw, hEq, fun _ => hw, fun h => (lt_asymm hy.2 h).elim,
        fun h => (hy.2.ne h).elim⟩
    exact (bondi_isothermal_mach_unique y hy.1).unique (hm y hy.1) hCandidate
  · apply (selected_profile_derivative hF hNonzero hH hRoot.2.1
      (Ioi_mem_nhds hOuter) (Ioo_mem_nhds hRoot.1 (hRoot.2.2.2.1 hOuter)) ?_).differentiableAt
    intro y hy w hw hEq
    have hyPos : 0 < y := one_pos.trans hy
    have hCandidate : IsBondiIsothermalMach y w :=
      ⟨hw.1, hEq, fun h => (lt_asymm hy h).elim, fun _ => hw.2, fun h => (hy.ne' h).elim⟩
    exact (bondi_isothermal_mach_unique y hyPos).unique (hm y hyPos) hCandidate

/-- The selected polytropic Mach profile is differentiable at every positive radius. -/
theorem bondi_polytropic_mach_differentiable (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (m : ℝ → ℝ) (hm : ∀ x, 0 < x → IsBondiPolytropicProfileAt γ x (m x))
    (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ m x := by
  have hRoot (y : ℝ) (hy : 0 < y) : IsBondiPolytropicMach γ y (m y) := hm y hy
  by_cases hSonic : x = 1
  · subst x
    exact (bondi_polytropic_sonic_derivative γ hγ₁ hγ₂ m hRoot).differentiableAt
  let b := bondiPolytropicExponent γ
  have hb : 0 < b := div_pos (by linarith) (by linarith)
  have hbHalf : b < 1 / 2 := (div_lt_iff₀ (by linarith : 0 < γ + 1)).mpr (by linarith)
  have ha : 0 < 2 - b := by linarith
  have hRootPos := (hRoot x hx).1
  have hBase : (m x) ^ (2 - b + b) ≠ 1 := by
    rcases lt_or_gt_of_ne hSonic with hInner | hOuter
    · exact (Real.one_lt_rpow ((hRoot x hx).2.2.1 hInner) (add_pos ha hb)).ne'
    · exact (Real.rpow_lt_one hRootPos.le ((hRoot x hx).2.2.2.1 hOuter)
        (add_pos ha hb)).ne
  have hNonzero : (2 - b) * b / (2 - b + b) * (m x) ^ (-b - 1) *
      ((m x) ^ (2 - b + b) - 1) ≠ 0 :=
    mul_ne_zero
      (mul_pos (div_pos (mul_pos ha hb) (add_pos ha hb)) (Real.rpow_pos_of_pos hRootPos _)).ne'
      (sub_ne_zero.mpr hBase)
  have hF := two_powers_strict_derivative (2 - b) b (m x) hRootPos
  have hH := (two_powers_strict_derivative (2 * b) (1 - 2 * b) x hx).hasDerivAt
  rcases lt_or_gt_of_ne hSonic with hInner | hOuter
  · apply (selected_profile_derivative hF hNonzero hH (hRoot x hx).2.1
      (Ioo_mem_nhds hx hInner) (Ioi_mem_nhds ((hRoot x hx).2.2.1 hInner)) ?_).differentiableAt
    intro y hy w hw hEq
    have hCandidate : IsBondiPolytropicMach γ y w :=
      ⟨one_pos.trans hw, hEq, fun _ => hw, fun h => (lt_asymm hy.2 h).elim,
        fun h => (hy.2.ne h).elim⟩
    exact (bondi_polytropic_mach_unique γ y hγ₁ hγ₂ hy.1).unique (hRoot y hy.1) hCandidate
  · apply (selected_profile_derivative hF hNonzero hH (hRoot x hx).2.1
      (Ioi_mem_nhds hOuter) (Ioo_mem_nhds hRootPos ((hRoot x hx).2.2.2.1 hOuter)) ?_).differentiableAt
    intro y hy w hw hEq
    have hyPos : 0 < y := one_pos.trans hy
    have hCandidate : IsBondiPolytropicMach γ y w :=
      ⟨hw.1, hEq, fun h => (lt_asymm hy h).elim, fun _ => hw.2, fun h => (hy.ne' h).elim⟩
    exact (bondi_polytropic_mach_unique γ y hγ₁ hγ₂ hyPos).unique (hRoot y hyPos) hCandidate

end Coelestis.Astrophysics
