import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic

/-!
# Free-streaming decay is as fast as the initial velocity regularity (PL-16)

For the free Vlasov flow on the torus the Fourier coefficients satisfy
`f̂(t, k, η) = ĥ(k, η + k t)`, so the density mode is `ρ̂_k(t) = ĥ(k, k t)`. A Gevrey weight on the
data gives the matching stretched-exponential decay. The converse direction is sharp: for
`0 < σ < s` the profile `exp (-|η|^σ)` has a density mode that no bound
`C exp (-λ t^s)`, `λ > 0`, controls. Hence in the free case the regularity index of the data cannot
be lowered in a Landau-damping statement with a fixed decay index.

Setting: one Fourier mode with real frequencies; the transport formula is the definition.
Proof sketch: evaluate at `η = k t`; compare the powers `t^σ` and `t^s`.
Not covered: the interaction term and any part of the nonlinear theorem.
Catalogue id: PL-16. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Filter

namespace Coelestis.Plasma

/-- Density mode `k` of the free flow with initial Fourier coefficients `h`. -/
def freeDensityMode (h : ℝ → ℝ → ℂ) (k t : ℝ) : ℂ := h k (k * t)

/-- Gevrey decay of the data in frequency gives decay of the density mode in time. -/
theorem freeDensityMode_decay {h : ℝ → ℝ → ℂ} {C lam s k : ℝ}
    (hGevrey : ∀ η, ‖h k η‖ ≤ C * Real.exp (-lam * |η| ^ s)) (t : ℝ) :
    ‖freeDensityMode h k t‖ ≤ C * Real.exp (-lam * |k * t| ^ s) := by
  sorry

/-- Data of lower Gevrey index produce a density mode without the faster decay. -/
theorem freeDensityMode_no_faster_decay {σ s lam k : ℝ} (hσ : 0 < σ) (hs : σ < s)
    (hlam : 0 < lam) :
    ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖freeDensityMode (fun _ η => ((Real.exp (-|η| ^ σ) : ℝ) : ℂ)) k t‖ ≤
        C * Real.exp (-lam * t ^ s) := by
  sorry

end Coelestis.Plasma
