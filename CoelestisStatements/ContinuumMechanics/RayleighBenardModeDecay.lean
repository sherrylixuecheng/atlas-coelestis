import Mathlib
import CoelestisStatements.ContinuumMechanics.RayleighBenard
import CoelestisStatements.ContinuumMechanics.RayleighBenardSineModes
import CoelestisStatements.ContinuumMechanics.RayleighBenardSineProjection

/-!
# FL-20 · Decay of every sine mode of the initial-value problem below onset

FL-48 proves the onset criterion for normal modes `e^{σt}`. This module treats the
time-dependent (initial-value) linear problem for one horizontal wavenumber `k > 0`.

Setting. After horizontal Fourier separation and elimination of the pressure, the linearized
Boussinesq equations between stress-free isothermal plates `z = 0, 1` are, with
`L = d²/dz² − k²` (`rayleighBenardVertical k`),
* momentum: `∂ₜ(L w) = Pr L²w − Pr Ra k² θ`,
* heat: `∂ₜθ = Lθ + w`,
for `t > 0` and `0 ≤ z ≤ 1`, with `w = Lw = θ = 0` on both plates (equivalently
`w = w'' = θ = 0`). These are the time-dependent forms of the FL-48 mode equations
(`σ ↦ ∂ₜ`). The fields are given for all real `t` (values for `t < 0` play no role; extend by
the initial data). Assumptions, all explicit: `w(t)`, `Lw(t)`, `θ(t)` are `C²` in `z`;
`Lw` and `θ` are jointly continuous in `(t, z)`; the time derivatives `∂ₜ(Lw)` and `∂ₜθ`
exist for `t > 0` and are jointly continuous on `t > 0`.

Result. For `Pr > 0`, `Ra < 27π⁴/4` and every vertical mode `n ≥ 1`, the sine coefficients
`Wₙ(t) = ∫₀¹ w sin nπz`, `Θₙ(t) = ∫₀¹ θ sin nπz` obey, for some `γ > 0` and `c > 0`,
`Wₙ(t)² + γ Θₙ(t)² ≤ (Wₙ(0)² + γ Θₙ(0)²) e^{−ct}` for `t ≥ 0`; in particular both tend to `0`.

Proof sketch. Differentiate the sine coefficients under the integral (dominated by a bound
of the continuous time derivative on a compact neighbourhood). The FL-20 sine projection,
applied to `w`, `Lw` and `θ`, turns the two equations into the mode system
`Ẏ = −Pr a Y − b Θ`, `Θ̇ = −a Θ − Y` for `Y = −Wₙ`, `a = k² + n²π²`, `b = Pr Ra k²/a`.
The quadratic form `V = Y² + γΘ²` with `γ = b` if `b > 0` and `γ = Pr a² − b` otherwise has
`V̇ = 2(−Pr a Y² − (b + γ) YΘ − γ a Θ²)`, negative definite because `Ra k² < a³`
(FL-40 lower bound `27π⁴/4 ≤ a³/k²`). Then `V̇ ≤ −cV` and `V e^{ct}` is antitone.

Not covered: the decay rate uniform in `n` and the sum over modes (an `L²` decay statement
needs Parseval for the sine series), rigid plates, the sum over horizontal wavenumbers,
existence of solutions, nonlinear stability.

Catalogue: FL-20 (initial-value problem, mode-wise). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-- **FL-20 · mode-wise decay of the initial-value problem below onset.** For the linearized
free–free Boussinesq problem at horizontal wavenumber `k > 0`, `Pr > 0` and
`Ra < 27π⁴/4`, every vertical sine mode `n ≥ 1` of `w` and `θ` decays exponentially:
`Wₙ(t)² + γ Θₙ(t)² ≤ (Wₙ(0)² + γ Θₙ(0)²) e^{−ct}` for some `γ, c > 0` and all `t ≥ 0`. -/
theorem rayleigh_benard_mode_energy_decay (k Pr Ra : ℝ) (hk : 0 < k) (hPr : 0 < Pr)
    (hRa : Ra < 27 * Real.pi ^ 4 / 4)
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
    (hHeat : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, θDot t z = rayleighBenardVertical k (θ t) z + w t z)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ γ > 0, ∃ c > 0, ∀ t ≥ 0,
      rayleighSineCoefficient n (w t) ^ 2 + γ * rayleighSineCoefficient n (θ t) ^ 2 ≤
        (rayleighSineCoefficient n (w 0) ^ 2 + γ * rayleighSineCoefficient n (θ 0) ^ 2) *
          Real.exp (-c * t) := by
  sorry

/-- **FL-20 · every sine mode of the initial-value problem decays below onset.** Under the
hypotheses of `rayleigh_benard_mode_energy_decay`, the sine coefficients of `w(t)` and
`θ(t)` tend to `0` as `t → ∞`. -/
theorem rayleigh_benard_mode_tendsto_zero (k Pr Ra : ℝ) (hk : 0 < k) (hPr : 0 < Pr)
    (hRa : Ra < 27 * Real.pi ^ 4 / 4)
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
    (hHeat : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, θDot t z = rayleighBenardVertical k (θ t) z + w t z)
    (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun t => rayleighSineCoefficient n (w t)) atTop (𝓝 0) ∧
      Tendsto (fun t => rayleighSineCoefficient n (θ t)) atTop (𝓝 0) := by
  sorry

end Coelestis.ContinuumMechanics
