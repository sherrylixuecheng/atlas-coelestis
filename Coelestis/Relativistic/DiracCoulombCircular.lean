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
spectrum. Catalogue id: RQ-03. Proof author: GPT-6.2 Sol medium.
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

/-- The nodeless functions solve the radial Dirac–Coulomb system with `κ = -k`. -/
theorem diracCoulomb_circular_solves {hbar c m k za : ℝ} (hHbar : 0 < hbar) (hZa : 0 < za)
    (hSub : za < k) :
    IsRadialDiracSolution hbar c m (circularEnergy c m k za) (-k)
      (radialCoulombPotential hbar c za) (circularLarge hbar c m k za)
      (circularSmall hbar c m k za) := by
  let γ := circularGamma k za
  let decay := circularDecay hbar c m k za
  let s := (k - γ) / za
  let E := circularEnergy c m k za
  let g := circularLarge hbar c m k za
  let f := circularSmall hbar c m k za
  have hk : 0 < k := hZa.trans hSub
  have hRadicand : 0 < k ^ 2 - za ^ 2 :=
    sub_pos.mpr ((sq_lt_sq₀ hZa.le hk.le).mpr hSub)
  have hSquare : γ ^ 2 = k ^ 2 - za ^ 2 := Real.sq_sqrt hRadicand.le
  have hSmall : s * za = k - γ := div_mul_cancel₀ _ hZa.ne'
  have hLarge : s * (k + γ) = za := by
    dsimp [s]
    field_simp [hZa.ne']
    linear_combination -hSquare
  have hDecay : hbar * c * decay = s * (E + m * c ^ 2) := by
    change hbar * c * (m * c * za / (hbar * k)) =
      s * (m * c ^ 2 * γ / k + m * c ^ 2)
    field_simp [hHbar.ne', hk.ne']
    linear_combination -(m * c ^ 2) * hLarge
  have hDecaySmall : s * (hbar * c * decay) = m * c ^ 2 - E := by
    change s * (hbar * c * (m * c * za / (hbar * k))) =
      m * c ^ 2 - m * c ^ 2 * γ / k
    field_simp [hHbar.ne', hk.ne']
    linear_combination (m * c ^ 2) * hSmall
  intro r hr
  have hPower := Real.hasDerivAt_rpow_const (x := r) (p := γ - 1) (Or.inl hr.ne')
  have hExp : HasDerivAt (fun x : ℝ => exp (-(decay * x))) (-decay * exp (-(decay * r))) r := by
    convert (((hasDerivAt_id r).const_mul decay).neg).exp using 1
    · rfl
    · change -decay * exp (-(decay * r)) = exp (-(decay * r)) * -(decay * 1)
      ring
  have hG : HasDerivAt g (((γ - 1) / r - decay) * g r) r := by
    convert hPower.mul hExp using 1
    · rfl
    · change ((γ - 1) / r - decay) * (r ^ (γ - 1) * exp (-(decay * r))) = _
      rw [Real.rpow_sub_one hr.ne' (γ - 1)]
      ring
  have hF : HasDerivAt f (-s * (((γ - 1) / r - decay) * g r)) r :=
    hG.const_mul (-s)
  refine ⟨hG.differentiableAt, hF.differentiableAt, ?_, ?_⟩
  · change hbar * c * (deriv g r + (1 + -k) / r * g r) =
      (E + m * c ^ 2 - -(za * hbar * c / r)) * (-s * g r)
    rw [hG.deriv]
    linear_combination (hbar * c * g r / r) * hSmall - g r * hDecay
  · change hbar * c * (deriv f r + (1 - -k) / r * (-s * g r)) =
      -(E - m * c ^ 2 - -(za * hbar * c / r)) * g r
    rw [hF.deriv]
    linear_combination -(hbar * c * g r / r) * hLarge + g r * hDecaySmall

/-- The energy is the Sommerfeld value at `n = k`. -/
theorem circularEnergy_eq_diracEnergyRatio {c m k za : ℝ} (hZa : 0 < za) (hSub : za < k) :
    circularEnergy c m k za = m * c ^ 2 * diracEnergyRatio za k k := by
  have hk : 0 < k := hZa.trans hSub
  let γ := circularGamma k za
  have hPos : 0 < k ^ 2 - za ^ 2 :=
    sub_pos.mpr ((sq_lt_sq₀ hZa.le hk.le).mpr hSub)
  have hγ : 0 < γ := sqrt_pos.mpr hPos
  have hSquare : γ ^ 2 = k ^ 2 - za ^ 2 := sq_sqrt hPos.le
  have hRatio : 1 + (za / γ) ^ 2 = (k / γ) ^ 2 := by
    field_simp [hγ.ne']
    linear_combination hSquare
  unfold diracEnergyRatio
  rw [sub_self, zero_add]
  change m * c ^ 2 * γ / k = m * c ^ 2 * (1 / sqrt (1 + (za / γ) ^ 2))
  rw [hRatio, sqrt_sq (div_nonneg hk.le hγ.le)]
  field_simp [hk.ne', hγ.ne']

end Coelestis.Relativistic
