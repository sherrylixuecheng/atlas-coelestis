import CoelestisStatements.Relativistic.DiracCoulombGroundState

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

/-- The nodeless functions solve the radial Dirac–Coulomb system with `κ = -k`. -/
theorem diracCoulomb_circular_solves {hbar c m k za : ℝ} (hHbar : 0 < hbar) (hZa : 0 < za)
    (hSub : za < k) :
    IsRadialDiracSolution hbar c m (circularEnergy c m k za) (-k)
      (radialCoulombPotential hbar c za) (circularLarge hbar c m k za)
      (circularSmall hbar c m k za) := by
  sorry

/-- The energy is the Sommerfeld value at `n = k`. -/
theorem circularEnergy_eq_diracEnergyRatio {c m k za : ℝ} (hZa : 0 < za) (hSub : za < k) :
    circularEnergy c m k za = m * c ^ 2 * diracEnergyRatio za k k := by
  sorry

end Coelestis.Relativistic
