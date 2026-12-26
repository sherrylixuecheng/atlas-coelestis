import Coelestis.Relativistic.DiracCoulombGroundState

/-!
# RQ-03 · Nodeless Dirac–Coulomb states for every angular quantum number

For `κ = -k` with real `k > 0` and `0 < Zα < k`, set `γ = √(k² - (Zα)²)`,
`λ = m c Zα/(ħ k)`, `g = r^(γ-1) e^(-λ r)` and `f = -((k - γ)/(Zα)) g`. Then `(g, f)` solves the
radial Dirac system of RQ-15 at every `r > 0` with `E = m c² γ/k`. For integer `k` these are the
states `1s₁/₂, 2p₃/₂, 3d₅/₂, …` with principal quantum number `n = k`; `k = 1` is RQ-15.

Convention: `IsRadialDiracSolution` of RQ-15. Hypotheses: `ħ > 0` and `0 < Zα < k`.
Proof sketch: with `s = (k - γ)/(Zα)` one has `s Zα = k - γ` and `s (k + γ) = Zα`; the `1/r`
and the constant terms of both equations reduce to these identities.
Not covered: states with radial nodes, normalization, self-adjointness and completeness of the
spectrum. Catalogue id: RQ-03. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Relativistic

open Real

/-- `γ = √(k² - (Zα)²)`. -/
noncomputable def circularGamma (k za : ℝ) : ℝ := sqrt (k ^ 2 - za ^ 2)

/-- Decay constant `m c Zα/(ħ k)`. -/
noncomputable def circularDecay (hbar c m k za : ℝ) : ℝ := m * c * za / (hbar * k)

/-- Energy `m c² γ/k`. -/
noncomputable def circularEnergy (c m k za : ℝ) : ℝ := m * c ^ 2 * circularGamma k za / k

/-- Large radial function. -/
noncomputable def circularLarge (hbar c m k za r : ℝ) : ℝ :=
  r ^ (circularGamma k za - 1) * exp (-(circularDecay hbar c m k za * r))

/-- Small radial function. -/
noncomputable def circularSmall (hbar c m k za r : ℝ) : ℝ :=
  -((k - circularGamma k za) / za) * circularLarge hbar c m k za r

private theorem circularLarge_hasDerivAt (hbar c m k za : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (circularLarge hbar c m k za)
      (((circularGamma k za - 1) * r⁻¹ - circularDecay hbar c m k za) *
        (r ^ (circularGamma k za - 1) * exp (-(circularDecay hbar c m k za * r)))) r := by
  have hPow : HasDerivAt (fun x : ℝ => x ^ (circularGamma k za - 1))
      ((circularGamma k za - 1) * r ^ (circularGamma k za - 1 - 1)) r :=
    hasDerivAt_rpow_const (Or.inl hr.ne')
  have hExp : HasDerivAt (fun x : ℝ => exp (-(circularDecay hbar c m k za * x)))
      (exp (-(circularDecay hbar c m k za * r)) * -(circularDecay hbar c m k za * 1)) r :=
    ((hasDerivAt_id r).const_mul (circularDecay hbar c m k za)).neg.exp
  have hMul : HasDerivAt (fun x : ℝ =>
      x ^ (circularGamma k za - 1) * exp (-(circularDecay hbar c m k za * x)))
      ((circularGamma k za - 1) * r ^ (circularGamma k za - 1 - 1) *
          exp (-(circularDecay hbar c m k za * r)) +
        r ^ (circularGamma k za - 1) *
          (exp (-(circularDecay hbar c m k za * r)) * -(circularDecay hbar c m k za * 1))) r :=
    hPow.mul hExp
  refine hMul.congr_deriv ?_
  rw [rpow_sub_one hr.ne' (circularGamma k za - 1)]
  ring

/-- The nodeless functions solve the radial Dirac–Coulomb system with `κ = -k`. -/
theorem diracCoulomb_circular_solves {hbar c m k za : ℝ} (hHbar : 0 < hbar) (hZa : 0 < za)
    (hSub : za < k) :
    IsRadialDiracSolution hbar c m (circularEnergy c m k za) (-k)
      (radialCoulombPotential hbar c za) (circularLarge hbar c m k za)
      (circularSmall hbar c m k za) := by
  have hk : 0 < k := hZa.trans hSub
  have hγ2 : circularGamma k za ^ 2 = k ^ 2 - za ^ 2 := by
    unfold circularGamma
    exact sq_sqrt (by nlinarith)
  have hs1 : (k - circularGamma k za) / za * za = k - circularGamma k za :=
    div_mul_cancel₀ _ hZa.ne'
  have hs2 : (k - circularGamma k za) / za * (k + circularGamma k za) = za := by
    rw [div_mul_eq_mul_div, div_eq_iff hZa.ne']
    linear_combination -hγ2
  have hkk : k * k⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
  have hDecay : hbar * circularDecay hbar c m k za = m * c * za * k⁻¹ := by
    unfold circularDecay
    field_simp
  intro r hr
  have hG := circularLarge_hasDerivAt hbar c m k za hr
  have hF : HasDerivAt (circularSmall hbar c m k za)
      (-((k - circularGamma k za) / za) *
        (((circularGamma k za - 1) * r⁻¹ - circularDecay hbar c m k za) *
          (r ^ (circularGamma k za - 1) * exp (-(circularDecay hbar c m k za * r))))) r :=
    hG.const_mul _
  refine ⟨hG.differentiableAt, hF.differentiableAt, ?_, ?_⟩
  · rw [hG.deriv]
    simp only [circularSmall, circularLarge, circularEnergy, radialCoulombPotential]
    generalize (k - circularGamma k za) / za = s at hs1 hs2 ⊢
    generalize r ^ (circularGamma k za - 1) * exp (-(circularDecay hbar c m k za * r)) = P
    linear_combination (hbar * c * P * r⁻¹) * hs1 - (c * P) * hDecay +
      (m * c ^ 2 * k⁻¹ * P) * hs2 - (m * c ^ 2 * s * P) * hkk
  · rw [hF.deriv]
    simp only [circularSmall, circularLarge, circularEnergy, radialCoulombPotential]
    generalize (k - circularGamma k za) / za = s at hs1 hs2 ⊢
    generalize r ^ (circularGamma k za - 1) * exp (-(circularDecay hbar c m k za * r)) = P
    linear_combination -(hbar * c * P * r⁻¹) * hs2 + (c * s * P) * hDecay +
      (m * c ^ 2 * k⁻¹ * P) * hs1 + (m * c ^ 2 * P) * hkk

/-- The energy is the Sommerfeld value at `n = k`. -/
theorem circularEnergy_eq_diracEnergyRatio {c m k za : ℝ} (hZa : 0 < za) (hSub : za < k) :
    circularEnergy c m k za = m * c ^ 2 * diracEnergyRatio za k k := by
  have hk : 0 < k := hZa.trans hSub
  have hArg : 0 < k ^ 2 - za ^ 2 := by nlinarith
  have hγ : 0 < sqrt (k ^ 2 - za ^ 2) := sqrt_pos.mpr hArg
  have hγ2 : sqrt (k ^ 2 - za ^ 2) ^ 2 = k ^ 2 - za ^ 2 := sq_sqrt hArg.le
  have hInner : 1 + (za / sqrt (k ^ 2 - za ^ 2)) ^ 2 = (k / sqrt (k ^ 2 - za ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, hγ2, one_add_div hArg.ne']
    congr 1
    ring
  unfold circularEnergy diracEnergyRatio circularGamma
  rw [sub_self, zero_add, hInner, sqrt_sq (div_pos hk hγ).le, one_div_div]
  ring

end Coelestis.Relativistic
