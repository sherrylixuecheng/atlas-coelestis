import Coelestis.Astrophysics.BondiPolytropicClassicalGlobal

/-!
# AC-16 · Positive-radius uniqueness for selected polytropic Bondi flows

At the critical flux and for 1 < γ < 5/3, mass conservation and Bernoulli
recover the selected Mach relation from the physical fields. The unique
Mach root fixes density and inward speed at every positive radius.

Catalogue id AC-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

/-- A positive field pair on the selected critical polytropic branch. -/
def IsBondiPolytropicCriticalFlow (p : BondiPhysicalParameters) (γ : ℝ) (ρ v : ℝ → ℝ) : Prop :=
  let b := 2 / (5 - 3 * γ)
  let rs := p.G * p.M / (2 * (b * p.c ^ 2))
  let flux := 4 * Real.pi * (b ^ (1 / (γ - 1)) / (4 * b ^ 2) * Real.sqrt b) *
    p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3
  (∀ r > 0, 0 < ρ r ∧ 0 < v r) ∧
  (∀ r > 0, 4 * Real.pi * r ^ 2 * ρ r * v r = flux) ∧
  (∀ r > 0, v r ^ 2 / 2 + bondiSoundSq γ p.c p.ρinf (ρ r) / (γ - 1) -
      p.G * p.M / r = p.c ^ 2 / (γ - 1)) ∧
  (∀ r > 0, r < rs → bondiSoundSq γ p.c p.ρinf (ρ r) < v r ^ 2) ∧
  v rs ^ 2 = bondiSoundSq γ p.c p.ρinf (ρ rs) ∧
  (∀ r > rs, v r ^ 2 < bondiSoundSq γ p.c p.ρinf (ρ r))

/-- Reverse the normalized Bernoulli identity into the two-powers Mach equation. -/
private theorem mach_equation_of_bernoulli (γ x m : ℝ)
    (hγ : 1 < γ) (hx : 0 < x) (hm : 0 < m)
    (hEnergy : (m * x ^ 2) ^ (-bondiPolytropicExponent γ) *
        (m ^ 2 / 2 + 1 / (γ - 1)) = 1 / (γ - 1) - 3 / 2 + 2 / x) :
    bondiTwoPowers (2 - bondiPolytropicExponent γ) (bondiPolytropicExponent γ) m =
      bondiTwoPowers (2 * bondiPolytropicExponent γ)
        (1 - 2 * bondiPolytropicExponent γ) x := by
  let b := bondiPolytropicExponent γ
  have hδ : 0 < γ - 1 := sub_pos.mpr hγ
  have hγ' : 0 < γ + 1 := by linarith
  have hcoeff : b / (γ - 1) = 1 - b / 2 := by
    unfold b bondiPolytropicExponent
    field_simp [hδ.ne', hγ'.ne']
    ring
  have hpowM : m ^ (2 - b) = m ^ (2 : ℕ) * m ^ (-b) := by
    rw [show 2 - b = 2 + (-b) by ring, Real.rpow_add hm]
    norm_num
  have hpowX : x ^ (2 * b - 1) = x ^ (2 * b) / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  have hSound : x ^ (2 * b) * (m * x ^ 2) ^ (-b) = m ^ (-b) := by
    have hInner : (x ^ (2 : ℕ)) ^ (-b) = x ^ (-(2 * b)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      congr 1
      push_cast
      ring
    rw [Real.mul_rpow hm.le (sq_nonneg x), hInner, mul_comm (m ^ (-b)), ← mul_assoc,
      ← Real.rpow_add hx,
      show 2 * b + -(2 * b) = 0 by ring, Real.rpow_zero, one_mul]
  have hLeft :
      (b * x ^ (2 * b)) * ((m * x ^ 2) ^ (-b) * (m ^ 2 / 2 + 1 / (γ - 1))) =
        bondiTwoPowers (2 - b) b m := by
    rw [mul_assoc, ← mul_assoc (x ^ (2 * b)), hSound, bondiTwoPowers, hpowM,
      show 2 - b + b = 2 by ring]
    have he : b * (1 / (γ - 1)) = 1 - b / 2 := by simpa [div_eq_mul_inv] using hcoeff
    linear_combination m ^ (-b) * he
  have hRight :
      (b * x ^ (2 * b)) * (1 / (γ - 1) - 3 / 2 + 2 / x) =
        bondiTwoPowers (2 * b) (1 - 2 * b) x := by
    rw [bondiTwoPowers, show -(1 - 2 * b) = 2 * b - 1 by ring, hpowX,
      show 2 * b + (1 - 2 * b) = 1 by ring, div_one, div_one]
    have he : b * (1 / (γ - 1)) = 1 - b / 2 := by simpa [div_eq_mul_inv] using hcoeff
    linear_combination x ^ (2 * b) * he
  exact hLeft.symm.trans
    ((congrArg (fun z : ℝ => (b * x ^ (2 * b)) * z) hEnergy).trans hRight)

/-- Normalize the physical critical flow at a positive radius, recovering
the selected Mach root and the physical fields it determines. -/
theorem bondi_polytropic_critical_mach_reconstruction (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (ρ v : ℝ → ℝ) (hFlow : IsBondiPolytropicCriticalFlow p γ ρ v)
    (r : ℝ) (hr : 0 < r) :
    let b : ℝ := 2 / (5 - 3 * γ)
    let rs := p.G * p.M / (2 * (b * p.c ^ 2))
    let ρs := p.ρinf * b ^ (1 / (γ - 1))
    let e := 2 / (γ + 1)
    ∃ m, IsBondiPolytropicMach γ (r / rs) m ∧
      ρ r = ρs * (m * (r / rs) ^ 2) ^ (-e) ∧
      v r = Real.sqrt (bondiSoundSq γ p.c p.ρinf (ρ r)) * m := by
  dsimp only
  let b : ℝ := 2 / (5 - 3 * γ)
  let rs := p.G * p.M / (2 * (b * p.c ^ 2))
  let cs := p.c * Real.sqrt b
  let ρs := p.ρinf * b ^ (1 / (γ - 1))
  let e := 2 / (γ + 1)
  let β := bondiPolytropicExponent γ
  have hδ : 0 < γ - 1 := sub_pos.mpr hγ₁
  have hγplus : 0 < γ + 1 := by linarith
  have hb : 0 < b := div_pos (by norm_num) (by linarith)
  have hrs : 0 < rs := div_pos (mul_pos p.hG p.hM)
    (mul_pos (by norm_num) (mul_pos hb (pow_pos p.hc 2)))
  have hcs : 0 < cs := mul_pos p.hc (Real.sqrt_pos.2 hb)
  have hρs : 0 < ρs := mul_pos p.hρinf (Real.rpow_pos_of_pos hb _)
  have hcsSq : cs ^ 2 = b * p.c ^ 2 := by
    dsimp [cs]
    rw [mul_pow, Real.sq_sqrt hb.le, mul_comm]
  have hFluxFactor :
      4 * Real.pi * rs ^ 2 * ρs * cs =
        4 * Real.pi * (b ^ (1 / (γ - 1)) / (4 * b ^ 2) * Real.sqrt b) *
          p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3 := by
    dsimp [rs, ρs, cs]
    field_simp [hb.ne', p.hc.ne']; ring
  have hSoundInf : cs ^ 2 * (1 / (γ - 1) - 3 / 2) = p.c ^ 2 / (γ - 1) := by
    rw [hcsSq]
    dsimp [b]
    field_simp [hδ.ne', show 5 - 3 * γ ≠ 0 by linarith]; ring
  obtain ⟨hFields, hFlux, hBern, hInner, hSonic, hOuter⟩ := hFlow
  obtain ⟨hρ, hv⟩ := hFields r hr
  let x := r / rs
  let y := ρ r / ρs
  let a := Real.sqrt (bondiSoundSq γ p.c p.ρinf (ρ r))
  let m := v r / a
  let W := m * x ^ 2
  have hx : 0 < x := div_pos hr hrs
  have hy : 0 < y := div_pos hρ hρs
  have hSound : 0 < bondiSoundSq γ p.c p.ρinf (ρ r) :=
    mul_pos (pow_pos p.hc 2) (Real.rpow_pos_of_pos (div_pos hρ p.hρinf) _)
  have ha : 0 < a := Real.sqrt_pos.2 hSound
  have hm : 0 < m := div_pos hv ha
  have hW : 0 < W := mul_pos hm (pow_pos hx 2)
  have hRho : ρs * y = ρ r := mul_div_cancel₀ _ hρs.ne'
  have hV : a * m = v r := mul_div_cancel₀ _ ha.ne'
  have haSq : a ^ 2 = bondiSoundSq γ p.c p.ρinf (ρ r) := Real.sq_sqrt hSound.le
  have hSoundY : bondiSoundSq γ p.c p.ρinf (ρ r) = cs ^ 2 * y ^ (γ - 1) := by
    have hRatio : ρ r / p.ρinf = b ^ (1 / (γ - 1)) * y := by
      calc
        _ = (ρs * y) / p.ρinf := congrArg (fun z : ℝ => z / p.ρinf) hRho.symm
        _ = _ := by
          dsimp only [ρs]
          field_simp [p.hρinf.ne']
    rw [bondiSoundSq, hRatio,
      Real.mul_rpow (Real.rpow_nonneg hb.le _) hy.le, ← Real.rpow_mul hb.le,
      div_mul_cancel₀ _ hδ.ne', Real.rpow_one, hcsSq]
    ring
  have hHalfSq : (y ^ ((γ - 1) / 2)) ^ (2 : ℕ) = y ^ (γ - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    congr 1
    push_cast
    ring
  have haY : a = cs * y ^ ((γ - 1) / 2) := by
    apply (sq_eq_sq₀ ha.le (mul_nonneg hcs.le (Real.rpow_nonneg hy.le _))).1
    rw [haSq, hSoundY, mul_pow cs, hHalfSq]
  have hRadSq : r ^ 2 = rs ^ 2 * x ^ 2 := by
    rw [← mul_pow, show rs * x = r from mul_div_cancel₀ _ hrs.ne']
  have hYProduct : y * y ^ ((γ - 1) / 2) = y ^ ((γ + 1) / 2) := by
    calc
      _ = y ^ (1 : ℝ) * y ^ ((γ - 1) / 2) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hy, show 1 + (γ - 1) / 2 = (γ + 1) / 2 by ring]
  have hMass :
      (4 * Real.pi * rs ^ 2 * ρs * cs) * (W * y ^ ((γ + 1) / 2)) =
        (4 * Real.pi * rs ^ 2 * ρs * cs) * 1 := by
    calc
      _ = 4 * Real.pi * r ^ 2 * ρ r * v r := by
        rw [hRadSq, ← hRho, ← hV, haY, ← hYProduct]
        dsimp only [W]
        ring
      _ = _ := by rw [mul_one, hFluxFactor]; exact hFlux r hr
  have hMassUnit : W * y ^ ((γ + 1) / 2) = 1 :=
    mul_left_cancel₀
      (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hrs 2))
        hρs) hcs).ne' hMass
  have hYInv : y ^ ((γ + 1) / 2) = W⁻¹ :=
    mul_left_cancel₀ hW.ne' (hMassUnit.trans (mul_inv_cancel₀ hW.ne').symm)
  have hY : y = W ^ (-e) := by
    have hPow := congrArg (fun z : ℝ => z ^ e) hYInv
    change (y ^ ((γ + 1) / 2)) ^ e = W⁻¹ ^ e at hPow
    rw [← Real.rpow_mul hy.le, show (γ + 1) / 2 * e = 1 by
      dsimp [e]
      field_simp [hγplus.ne'], Real.rpow_one, ← Real.rpow_neg_eq_inv_rpow] at hPow
    exact hPow
  have hExponent : -e * (γ - 1) = -β := by
    dsimp [e, β, bondiPolytropicExponent]
    ring
  have haNormalized : a ^ 2 = cs ^ 2 * W ^ (-β) := by
    rw [haSq, hSoundY, hY, ← Real.rpow_mul hW.le, hExponent]
  have hVSq : v r ^ 2 = a ^ 2 * m ^ 2 := by rw [← mul_pow, hV]
  have hGravity : p.G * p.M / r = cs ^ 2 * (2 / x) := by
    rw [hcsSq]
    dsimp [x, rs]
    field_simp [hr.ne', hb.ne', p.hc.ne']
  have hE := hBern r hr
  rw [hVSq, ← haSq, haNormalized, hGravity, ← hSoundInf] at hE
  have hEnergy : W ^ (-β) * (m ^ 2 / 2 + 1 / (γ - 1)) =
      1 / (γ - 1) - 3 / 2 + 2 / x := by
    apply mul_left_cancel₀ (pow_pos hcs 2).ne'
    linear_combination hE
  have hSelected : IsBondiPolytropicMach γ x m := by
    refine ⟨hm, mach_equation_of_bernoulli γ x m hγ₁ hx hm hEnergy, ?_, ?_, ?_⟩
    · intro hxSmall
      have hSq : a ^ 2 < v r ^ 2 := haSq.trans_lt (hInner r hr ((div_lt_one hrs).1 hxSmall))
      exact (one_lt_div ha).2 ((sq_lt_sq₀ ha.le hv.le).1 hSq)
    · intro hxLarge
      have hSq : v r ^ 2 < a ^ 2 :=
        (hOuter r ((one_lt_div hrs).1 hxLarge)).trans_eq haSq.symm
      exact (div_lt_one ha).2 ((sq_lt_sq₀ hv.le ha.le).1 hSq)
    · intro hxOne
      have hrSonic : r = rs := (div_eq_iff hrs.ne').1 hxOne |>.trans (one_mul rs)
      have hSq : v r ^ 2 = a ^ 2 := by
        rw [haSq, hrSonic]
        exact hSonic
      exact (div_eq_iff ha.ne').2 (((sq_eq_sq₀ hv.le ha.le).1 hSq).trans (one_mul a).symm)
  refine ⟨m, hSelected, ?_, hV.symm⟩
  calc
    ρ r = ρs * y := hRho.symm
    _ = _ := congrArg (fun z : ℝ => ρs * z) hY

/-- Physical density and inward speed are unique on the positive radius axis
for the selected polytropic branch with critical flux. -/
theorem bondi_polytropic_positive_axis_unique (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (ρ₁ v₁ ρ₂ v₂ : ℝ → ℝ)
    (h₁ : IsBondiPolytropicCriticalFlow p γ ρ₁ v₁)
    (h₂ : IsBondiPolytropicCriticalFlow p γ ρ₂ v₂) :
    Set.EqOn ρ₁ ρ₂ (Set.Ioi 0) ∧ Set.EqOn v₁ v₂ (Set.Ioi 0) := by
  let b : ℝ := 2 / (5 - 3 * γ)
  let rs := p.G * p.M / (2 * (b * p.c ^ 2))
  have hb : 0 < b := div_pos (by norm_num) (by linarith)
  have hrs : 0 < rs := div_pos (mul_pos p.hG p.hM)
    (mul_pos (by norm_num) (mul_pos hb (pow_pos p.hc 2)))
  have agree (r : ℝ) (hr : 0 < r) : ρ₁ r = ρ₂ r ∧ v₁ r = v₂ r := by
    obtain ⟨m₁, hm₁, hρ₁, hv₁⟩ := bondi_polytropic_critical_mach_reconstruction p γ hγ₁ hγ₂ ρ₁ v₁ h₁ r hr
    obtain ⟨m₂, hm₂, hρ₂, hv₂⟩ := bondi_polytropic_critical_mach_reconstruction p γ hγ₁ hγ₂ ρ₂ v₂ h₂ r hr
    have hm : m₁ = m₂ :=
      (bondi_polytropic_mach_unique γ (r / rs) hγ₁ hγ₂ (div_pos hr hrs)).unique hm₁ hm₂
    have hρ : ρ₁ r = ρ₂ r := by rw [hρ₁, hρ₂, hm]
    exact ⟨hρ, by rw [hv₁, hv₂, hρ, hm]⟩
  exact ⟨fun _ hr => (agree _ hr).1, fun _ hr => (agree _ hr).2⟩

end Coelestis.Astrophysics
