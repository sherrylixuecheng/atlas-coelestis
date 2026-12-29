import CoelestisStatements.ContinuumMechanics.RayleighBenardModeDecay

/-!
# Vertical L² decay below the discrete Rayleigh–Bénard threshold (FL-69)

For one horizontal period with positive wavenumber spacing `step`, fix an allowed
horizontal wavenumber `k = j * step`, `j > 0`. The uniform Lyapunov estimate for
vertical sine coefficients requires the fixed-`k` neutral margin. The discrete
threshold gives this margin for every permitted `k`. The periodic result takes
a strict subcritical bound certified against all positive lattice wavenumbers,
which may lie above the continuum neutral minimum. Parseval
transfers the estimate to the complete vertical profiles.

Assume the horizontally separated linear Boussinesq equations with positive
Prandtl number, stress-free and isothermal plates, and the regularity needed to
project the equations. The result is for a fixed nonzero horizontal mode and
does not assert a rate uniform over horizontal modes.
-/

set_option autoImplicit false
open Set

namespace Coelestis.ContinuumMechanics

/-- At fixed positive horizontal wavenumber, the fundamental neutral value
suffices for exponential decay of the full vertical fields. -/
theorem rayleigh_field_l2_decay_below_fundamental (k Pr Ra : ℝ)
    (hk : 0 < k) (hPr : 0 < Pr) (hRa : Ra < (k ^ 2 + Real.pi ^ 2) ^ 3 / k ^ 2)
    (w θ wDot θDot : ℝ → ℝ → ℝ)
    (hw : ∀ t, ContDiff ℝ 2 (w t))
    (hLw : ∀ t, ContDiff ℝ 2 (rayleighBenardVertical k (w t)))
    (hθ : ∀ t, ContDiff ℝ 2 (θ t))
    (hw₀ : ∀ t, w t 0 = 0) (hw₁ : ∀ t, w t 1 = 0)
    (hLw₀ : ∀ t, rayleighBenardVertical k (w t) 0 = 0)
    (hLw₁ : ∀ t, rayleighBenardVertical k (w t) 1 = 0)
    (hθ₀ : ∀ t, θ t 0 = 0) (hθ₁ : ∀ t, θ t 1 = 0)
    (hLwJoint : Continuous (fun p : ℝ × ℝ => rayleighBenardVertical k (w p.1) p.2))
    (hθJoint : Continuous (fun p : ℝ × ℝ => θ p.1 p.2))
    (hwDotCont : ContinuousOn (fun p : ℝ × ℝ => wDot p.1 p.2) (Ioi 0 ×ˢ univ))
    (hθDotCont : ContinuousOn (fun p : ℝ × ℝ => θDot p.1 p.2) (Ioi 0 ×ˢ univ))
    (hwDot : ∀ t > 0, ∀ z, HasDerivAt (fun s => rayleighBenardVertical k (w s) z) (wDot t z) t)
    (hθDot : ∀ t > 0, ∀ z, HasDerivAt (fun s => θ s z) (θDot t z) t)
    (hMomentum : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, wDot t z =
      Pr * rayleighBenardVertical k (rayleighBenardVertical k (w t)) z - Pr * Ra * k ^ 2 * θ t z)
    (hHeat : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, θDot t z = rayleighBenardVertical k (θ t) z + w t z) :
    ∃ K > 0, ∃ c > 0, ∀ t ≥ 0,
      ∫ z in (0 : ℝ)..1, (w t z ^ 2 + θ t z ^ 2) ≤
        K * (∫ z in (0 : ℝ)..1, (w 0 z ^ 2 + θ 0 z ^ 2)) * Real.exp (-c * t) := by
  sorry

/-- Subcriticality for the discrete horizontal lattice implies exponential
vertical L² decay for each positive permitted wavenumber. -/
theorem rayleigh_periodic_field_l2_decay (step Pr Ra threshold : ℝ) (hStep : 0 < step)
    (hPr : 0 < Pr) (hRa : Ra < threshold)
    (hThreshold : ∀ j : ℕ, 0 < j →
      threshold ≤ (((j : ℝ) * step) ^ 2 + Real.pi ^ 2) ^ 3 / ((j : ℝ) * step) ^ 2)
    (j : ℕ) (hj : 0 < j) (k : ℝ) (hk : k = (j : ℝ) * step)
    (w θ wDot θDot : ℝ → ℝ → ℝ)
    (hw : ∀ t, ContDiff ℝ 2 (w t))
    (hLw : ∀ t, ContDiff ℝ 2 (rayleighBenardVertical k (w t)))
    (hθ : ∀ t, ContDiff ℝ 2 (θ t))
    (hw₀ : ∀ t, w t 0 = 0) (hw₁ : ∀ t, w t 1 = 0)
    (hLw₀ : ∀ t, rayleighBenardVertical k (w t) 0 = 0)
    (hLw₁ : ∀ t, rayleighBenardVertical k (w t) 1 = 0)
    (hθ₀ : ∀ t, θ t 0 = 0) (hθ₁ : ∀ t, θ t 1 = 0)
    (hLwJoint : Continuous (fun p : ℝ × ℝ => rayleighBenardVertical k (w p.1) p.2))
    (hθJoint : Continuous (fun p : ℝ × ℝ => θ p.1 p.2))
    (hwDotCont : ContinuousOn (fun p : ℝ × ℝ => wDot p.1 p.2) (Ioi 0 ×ˢ univ))
    (hθDotCont : ContinuousOn (fun p : ℝ × ℝ => θDot p.1 p.2) (Ioi 0 ×ˢ univ))
    (hwDot : ∀ t > 0, ∀ z, HasDerivAt (fun s => rayleighBenardVertical k (w s) z) (wDot t z) t)
    (hθDot : ∀ t > 0, ∀ z, HasDerivAt (fun s => θ s z) (θDot t z) t)
    (hMomentum : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, wDot t z =
      Pr * rayleighBenardVertical k (rayleighBenardVertical k (w t)) z - Pr * Ra * k ^ 2 * θ t z)
    (hHeat : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, θDot t z = rayleighBenardVertical k (θ t) z + w t z) :
    ∃ K > 0, ∃ c > 0, ∀ t ≥ 0,
      ∫ z in (0 : ℝ)..1, (w t z ^ 2 + θ t z ^ 2) ≤
        K * (∫ z in (0 : ℝ)..1, (w 0 z ^ 2 + θ 0 z ^ 2)) * Real.exp (-c * t) := by
  sorry

end Coelestis.ContinuumMechanics
