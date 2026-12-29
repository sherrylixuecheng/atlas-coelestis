import Coelestis.Astrophysics.BondiPositiveRadiusRegularity
import Coelestis.Astrophysics.BondiPolytropicFarField
import Coelestis.Astrophysics.BondiPolytropic

/-!
# AC-16 · Polytropic reconstruction of the classical transonic branch

For a Newtonian point mass and 1 < γ < 5/3, the selected critical
normalized Mach profile yields positive differentiable physical density
and velocity at every positive radius. The reconstructed fields obey
mass conservation, the polytropic Bernoulli and wind equations, cross
the sound speed at the sonic radius, and match the prescribed ambient
density and zero velocity. Evaluating the conserved flux at the sonic
point determines the critical accretion coefficient.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Astrophysics

/-- Classical steady radial fields for the selected polytropic branch. -/
theorem bondi_polytropic_classical_global_solution (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3) :
    let b := 2 / (5 - 3 * γ)
    let rs := p.G * p.M / (2 * (b * p.c ^ 2))
    let coefficient := b ^ (1 / (γ - 1)) / (4 * b ^ 2) * Real.sqrt b
    let flux := 4 * Real.pi * coefficient * p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3
    ∃ ρ v : ℝ → ℝ,
      Tendsto ρ atTop (𝓝 p.ρinf) ∧ Tendsto v atTop (𝓝 0) ∧
      (∀ r > 0, 0 < ρ r ∧ 0 < v r ∧ DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r) ∧
      (∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r = flux) ∧
      (∀ r > 0, v r ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf (ρ r) / (γ - 1) -
        p.G * p.M / r = p.c ^ 2 / (γ - 1)) ∧
      (∀ r > 0, r ^ 2 * (v r ^ 2 - bondiSoundSq γ p.c p.ρinf (ρ r)) * deriv v r =
        v r * (2 * bondiSoundSq γ p.c p.ρinf (ρ r) * r - p.G * p.M)) ∧
      (∀ r > 0, r < rs → bondiSoundSq γ p.c p.ρinf (ρ r) < v r ^ 2) ∧
      v rs ^ 2 = bondiSoundSq γ p.c p.ρinf (ρ rs) ∧
      (∀ r > rs, v r ^ 2 < bondiSoundSq γ p.c p.ρinf (ρ r)) := by
  dsimp only
  let b : ℝ := 2 / (5 - 3 * γ)
  let rs := p.G * p.M / (2 * (b * p.c ^ 2))
  have hγ : 0 < γ - 1 := by linarith
  have hb : 0 < b := div_pos (by norm_num) (by linarith)
  have hrs : 0 < rs := div_pos (mul_pos p.hG p.hM)
    (mul_pos (by norm_num) (mul_pos hb (pow_pos p.hc 2)))
  let β := bondiPolytropicExponent γ
  let cs := p.c * Real.sqrt b
  let ρs := p.ρinf * b ^ (1 / (γ - 1))
  have hcs : 0 < cs := mul_pos p.hc (Real.sqrt_pos.2 hb)
  have hρs : 0 < ρs := mul_pos p.hρinf (Real.rpow_pos_of_pos hb _)
  have hcsSq : cs ^ 2 = b * p.c ^ 2 := by
    dsimp [cs]
    rw [mul_pow, Real.sq_sqrt hb.le, mul_comm]
  have hβ : β / (γ - 1) + β / 2 = 1 := by
    dsimp [β, bondiPolytropicExponent]
    field_simp [hγ.ne', show γ + 1 ≠ 0 by linarith] <;> ring
  obtain ⟨mach, hMach, _⟩ := bondi_polytropic_transonic_profile γ hγ₁ hγ₂
  let x := fun r : ℝ => r / rs
  let m := fun r : ℝ => mach (x r)
  let W := fun r : ℝ => m r * x r ^ 2
  let ρ := fun r : ℝ => ρs * W r ^ (-β / (γ - 1))
  let v := fun r : ℝ => cs * m r * W r ^ (-β / 2)
  let Mdot := 4 * Real.pi * rs ^ 2 * ρs * cs
  have hXPos (r : ℝ) (hr : 0 < r) : 0 < x r := div_pos hr hrs
  have hMPos (r : ℝ) (hr : 0 < r) : 0 < m r := (hMach (x r) (hXPos r hr)).1
  have hWPos (r : ℝ) (hr : 0 < r) : 0 < W r :=
    mul_pos (hMPos r hr) (pow_pos (hXPos r hr) 2)
  have hFields (r : ℝ) (hr : 0 < r) :
      0 < ρ r ∧ 0 < v r ∧ DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r := by
    have hXDiff : DifferentiableAt ℝ x r := differentiableAt_id.div_const _
    have hMDiff : DifferentiableAt ℝ m r :=
      (bondi_polytropic_mach_differentiable γ hγ₁ hγ₂ mach hMach (x r) (hXPos r hr)).comp r hXDiff
    have hWDiff : DifferentiableAt ℝ W r := hMDiff.mul (hXDiff.pow 2)
    refine ⟨mul_pos hρs (Real.rpow_pos_of_pos (hWPos r hr) _),
      mul_pos (mul_pos hcs (hMPos r hr)) (Real.rpow_pos_of_pos (hWPos r hr) _), ?_, ?_⟩
    · exact (hWDiff.rpow_const (Or.inl (hWPos r hr).ne')).const_mul _
    · exact (hMDiff.const_mul _).mul (hWDiff.rpow_const (Or.inl (hWPos r hr).ne'))
  have hSound (r : ℝ) (hr : 0 < r) :
      bondiSoundSq γ p.c p.ρinf (ρ r) = cs ^ 2 * W r ^ (-β) := by
    have hPow : (ρ r / p.ρinf) ^ (γ - 1) = b * W r ^ (-β) := by
      have hRatio : ρ r / p.ρinf = b ^ (1 / (γ - 1)) * W r ^ (-β / (γ - 1)) := by
        dsimp [ρ, ρs]
        field_simp [p.hρinf.ne']
      rw [hRatio, Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg (hWPos r hr).le _),
        ← Real.rpow_mul hb.le, ← Real.rpow_mul (hWPos r hr).le,
        div_mul_cancel₀ _ hγ.ne', div_mul_cancel₀ _ hγ.ne', Real.rpow_one]
    rw [bondiSoundSq, hPow, hcsSq]
    ring
  have hVSq (r : ℝ) (hr : 0 < r) :
      v r ^ 2 = (cs ^ 2 * W r ^ (-β)) * m r ^ 2 := by
    dsimp only [v]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (W r ^ (-β / 2)) 2,
      ← Real.rpow_mul (hWPos r hr).le, show -β / 2 * ((2 : ℕ) : ℝ) = -β by norm_num <;> ring]
    ring
  have hRad (r : ℝ) : rs * x r = r := by
    dsimp [x]
    exact mul_div_cancel₀ _ hrs.ne'
  have hFlux (r : ℝ) (hr : 0 < r) : 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot := by
    have hExponent : -β / (γ - 1) + -β / 2 = -1 := by
      simp only [neg_div]
      linarith only [hβ]
    have hPowers : W r ^ (-β / (γ - 1)) * W r ^ (-β / 2) = (W r)⁻¹ := by
      rw [← Real.rpow_add (hWPos r hr), hExponent, Real.rpow_neg_one]
    have hCancel : W r * (W r)⁻¹ = 1 := mul_inv_cancel₀ (hWPos r hr).ne'
    calc
      _ = Mdot * W r * (W r ^ (-β / (γ - 1)) * W r ^ (-β / 2)) := by
        have hRadSq : r ^ 2 = rs ^ 2 * x r ^ 2 := by rw [← mul_pow, hRad r]
        rw [hRadSq]
        dsimp [ρ, v, W, Mdot]
        ring
      _ = Mdot := by rw [hPowers, mul_assoc, hCancel, mul_one]
  have hBern (r : ℝ) (hr : 0 < r) :
      v r ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf (ρ r) / (γ - 1) -
        p.G * p.M / r = p.c ^ 2 / (γ - 1) := by
    have hDimensionless := bondi_polytropic_mach_bernoulli γ (x r) (m r) hγ₁
      (hXPos r hr) (hMach (x r) (hXPos r hr))
    have hGravity : p.G * p.M / r = cs ^ 2 * (2 / x r) := by
      rw [hcsSq]
      dsimp [x, rs]
      field_simp [hr.ne', hb.ne', p.hc.ne'] <;> ring
    have hSoundInf : cs ^ 2 * (1 / (γ - 1) - 3 / 2) = p.c ^ 2 / (γ - 1) := by
      rw [hcsSq]
      dsimp [b]
      field_simp [hγ.ne', show 5 - 3 * γ ≠ 0 by linarith] <;> ring
    rw [hVSq r hr, hSound r hr, hGravity, ← hSoundInf]
    change W r ^ (-β) * (m r ^ 2 / 2 + 1 / (γ - 1)) =
      1 / (γ - 1) - 3 / 2 + 2 / x r at hDimensionless
    linear_combination (cs ^ 2) * hDimensionless
  have hxSonic : x rs = 1 := div_self hrs.ne'
  have hmSonic : m rs = 1 := (hMach (x rs) (hXPos rs hrs)).2.2.2.2 hxSonic
  have hSonic : v rs ^ 2 = bondiSoundSq γ p.c p.ρinf (ρ rs) := by
    rw [hVSq rs hrs, hSound rs hrs, hmSonic]
    ring
  have hRate : Mdot = 4 * Real.pi * (b ^ (1 / (γ - 1)) / (4 * b ^ 2) * Real.sqrt b)
      * p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3 :=
    (bondi_polytropic_sonic hγ₁ hγ₂ p.hc p.hρinf hFlux hBern hrs (hFields rs hrs).1
      (hFields rs hrs).2.1 (hFields rs hrs).2.2.1.hasDerivAt
      (hFields rs hrs).2.2.2.hasDerivAt hSonic).2.2
  have hxTop : Tendsto x atTop atTop :=
    (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).atTop_div_const hrs
  have hmTop : Tendsto m atTop (𝓝 0) :=
    (bondi_polytropic_far_mach γ mach hγ₁ hγ₂ hMach).1.comp hxTop
  have hRatio : Tendsto (fun r => W r ^ (-β)) atTop (𝓝 ((5 - 3 * γ) / 2)) :=
    (bondi_polytropic_far_soundSq_ratio γ mach hγ₁ hγ₂ hMach).comp hxTop
  have hRatioPos : 0 < (5 - 3 * γ) / 2 := by linarith
  have hbRatio : b * ((5 - 3 * γ) / 2) = 1 := by
    dsimp [b]
    field_simp [hRatioPos.ne', show 5 - 3 * γ ≠ 0 by linarith] <;> ring
  have hFarDensity : Tendsto ρ atTop (𝓝 p.ρinf) := by
    have hBase := (hRatio.const_mul b)
    rw [hbRatio] at hBase
    have h := (hBase.rpow_const (Or.inl one_ne_zero) : Tendsto
      (fun r => (b * W r ^ (-β)) ^ (1 / (γ - 1))) atTop
      (𝓝 ((1 : ℝ) ^ (1 / (γ - 1))))).const_mul p.ρinf
    rw [Real.one_rpow, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    change p.ρinf * (b * W r ^ (-β)) ^ (1 / (γ - 1)) = ρ r
    rw [Real.mul_rpow hb.le (Real.rpow_nonneg (hWPos r hr).le _),
      ← Real.rpow_mul (hWPos r hr).le, mul_one_div]
    dsimp [ρ, ρs]
    ring
  have hFarVelocity : Tendsto v atTop (𝓝 0) := by
    have h := (hmTop.const_mul cs).mul
      (hRatio.rpow_const (Or.inl hRatioPos.ne') : Tendsto
        (fun r => (W r ^ (-β)) ^ (1 / 2 : ℝ)) atTop (𝓝 (((5 - 3 * γ) / 2) ^ (1 / 2 : ℝ))))
    rw [mul_zero, zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    change cs * m r * (W r ^ (-β)) ^ (1 / 2 : ℝ) = v r
    rw [← Real.rpow_mul (hWPos r hr).le, mul_one_div]
  refine ⟨ρ, v, hFarDensity, hFarVelocity, hFields, fun r hr => (hFlux r hr).trans ?_,
    hBern, ?_, ?_, hSonic, ?_⟩
  · simpa only [mul_assoc] using hRate
  · intro r hr
    exact bondi_polytropic_wind hγ₁ p.hρinf hFlux hBern hr (hFields r hr).1
      (hFields r hr).2.2.1.hasDerivAt (hFields r hr).2.2.2.hasDerivAt
  · intro r hr hInner
    have hMachGt := (hMach (x r) (hXPos r hr)).2.2.1 ((div_lt_one hrs).2 hInner)
    rw [hSound r hr, hVSq r hr]
    exact lt_mul_of_one_lt_right
      (mul_pos (pow_pos hcs 2) (Real.rpow_pos_of_pos (hWPos r hr) _)) (by nlinarith [sq_nonneg (m r - 1)])
  · intro r hOuter
    have hr : 0 < r := hrs.trans hOuter
    have hMachLt := (hMach (x r) (hXPos r hr)).2.2.2.1 ((one_lt_div hrs).2 hOuter)
    rw [hSound r hr, hVSq r hr]
    exact mul_lt_of_lt_one_right
      (mul_pos (pow_pos hcs 2) (Real.rpow_pos_of_pos (hWPos r hr) _))
      (by nlinarith [mul_pos (sub_pos.mpr hMachLt) (add_pos (hMPos r hr) one_pos)])

end Coelestis.Astrophysics
