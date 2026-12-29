import CoelestisStatements.AdvancedQuantum.AharonovBohmBesselPhase
import CoelestisStatements.AdvancedQuantum.AharonovBohmAngularCrossSection

/-!
# QA-11 · Aharonov–Bohm: partial-wave phase shifts and the planar scattering amplitude

Round 7 (`AharonovBohmBesselPhase`, QA-11.5) proved that, for every real flux `α`, channel
`m ∈ ℤ` and wave number `k > 0`, the regular radial solution of the channel has the standing-wave
asymptotics `√(2/(πk)) cos(kr − φ)` with `φ = |m − α| π/2 + π/4`. This module draws the two
scattering consequences.

* **Phase shift (QA-11.6).** Subtracting QA-11.5 at flux `α` and at flux `0` gives the phase shift
  relative to the free channel, `δ_m(α) = (|m| − |m − α|) π/2` (`abPhaseShift`). In the asymptotic
  amplitudes `(A, B)` of QA-11.4, `A + iB` is the free `A₀ + iB₀` rotated by `e^{−iδ_m}`. Writing
  `A cos kr + B sin kr = ½((A − iB) e^{ikr} + (A + iB) e^{−ikr})`, the outgoing/incoming ratio
  `(A − iB)/(A + iB)` of the AB channel is `e^{2iδ_m}` times the free one, and
  `e^{2iδ_m} = exp(iπ(|m| − |m − α|))` is exactly the partial-wave character `abPlanarCharacter`
  that `AharonovBohmAbelScattering` took as a prescription. The regular solutions have the
  asymptotics `c √(2/(πk)) cos(kr − |m|π/2 − π/4 + δ_m)`, i.e. the free wave shifted by `δ_m`.
* **Planar amplitude (QA-11.7), `0 ≤ α < 1`.** With these phase shifts, the Abel-regulated
  series `Σ_{m ∈ ℤ} (e^{2iδ_m} − 1) r^{|m|} e^{imθ}` converges for `0 ≤ r < 1` to the two-ladder
  sum `abAbelPartialWaves`. For `sin(θ/2) ≠ 0` and `r → 1⁻` it tends to
  `2i sin(πα) e^{iθ}/(1 − e^{iθ})`, and `|·|²/(2πk)` tends to
  `dσ/dθ = sin²(πα) / (2πk sin²(θ/2))`. The summation and the limit are those of
  `AharonovBohmAbelScattering` (`ab_abel_partial_waves_sum`, `ab_abel_scattering_limit`) and
  `AharonovBohmAngularCrossSection` (`ab_angular_cross_section_abel_limit`), reused, not redone;
  this module supplies the partial-wave phases from the radial equation.

Setting and assumptions: `k > 0`; the regular (bounded at the origin) radial solution in each
channel, i.e. the Friedrichs-type boundary condition; the scattering amplitude is normalised as
`(2πik)^{−1/2} Σ_m (e^{2iδ_m} − 1) e^{imθ}`, so `dσ/dθ = |Σ|²/(2πk)`. Not covered: the forward
direction `θ = 0` (distributional part, see QA-57), the unregulated series (it does not converge
classically; the Abel limit is the summation used), the self-adjoint operator domain, other
boundary conditions, and the time-dependent wave-packet derivation of the cross section.

Source check: arXiv:2407.15115 (D. Fermi), HTML read 2026-12-28: Remark 4.4,
`δ_ℓ = (π/2)(|ℓ| − |ℓ + α|)` (flux sign opposite to ours), and Theorem 4.2, Eq. (4.15),
`dσ/dω = (1/(2π√λ)) sin²(πα)/sin²(ω/2)` with `λ = k²`, `ω ≠ 0`.

Catalogue ids: QA-11.6, QA-11.7 (proposed). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Complex
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- Partial-wave phase shift of channel `m` relative to the free channel:
`δ_m(α) = (|m| − |m − α|) π / 2`. -/
noncomputable def abPhaseShift (α : ℝ) (m : ℤ) : ℝ :=
  (|(m : ℝ)| - |(m : ℝ) - α|) * Real.pi / 2

/-- **QA-11.6 (phase shift).** For every real flux `α`, channel `m` and `k > 0`:
`e^{2iδ_m} = exp(iπ(|m| − |m − α|))`; the asymptotic amplitudes of the AB channel are those of
the free channel rotated by `e^{−iδ_m}`, and the outgoing/incoming ratio is multiplied by
`e^{2iδ_m}`; every regular solution behaves like the free wave shifted by `δ_m`. -/
theorem ab_phase_shift_character (α : ℝ) (m : ℤ) (k : ℝ) (hk : 0 < k) :
    cexp (2 * (abPhaseShift α m : ℂ) * I) = abPlanarCharacter α m ∧
    (∀ A B C A₀ B₀ C₀ : ℝ,
      (∀ r, 1 ≤ r → |Real.sqrt r * abBesselSeries |(m : ℝ) - α| k r -
        (A * Real.cos (k * r) + B * Real.sin (k * r))| ≤ C / r) →
      (∀ r, 1 ≤ r → |Real.sqrt r * abBesselSeries |(m : ℝ)| k r -
        (A₀ * Real.cos (k * r) + B₀ * Real.sin (k * r))| ≤ C₀ / r) →
      (A : ℂ) + B * I = cexp (-((abPhaseShift α m : ℂ) * I)) * ((A₀ : ℂ) + B₀ * I) ∧
      ((A : ℂ) - B * I) / ((A : ℂ) + B * I) =
        abPlanarCharacter α m * (((A₀ : ℂ) - B₀ * I) / ((A₀ : ℂ) + B₀ * I))) ∧
    ∀ f' : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f' r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f') r) →
      (∀ r, 0 < r → abRadialKinetic |(m : ℝ) - α| f' r = k ^ 2 * r ^ 2 * f' r) →
      (∃ C, ∀ r, 0 < r → r ≤ 1 → |f' r| ≤ C) →
      ∃ c : ℝ, (∀ r, 0 < r → f' r = c * abBesselSeries |(m : ℝ) - α| k r) ∧
        Tendsto (fun r : ℝ => Real.sqrt r * f' r - c * Real.sqrt (2 / (Real.pi * k)) *
          Real.cos (k * r - |(m : ℝ)| * Real.pi / 2 - Real.pi / 4 + abPhaseShift α m))
          atTop (𝓝 0) := by
  sorry

/-- **QA-11.7 (planar AB amplitude and cross section), `0 ≤ α < 1`.** With the phase shifts of
QA-11.6, the Abel-regulated partial-wave series `Σ_m (e^{2iδ_m} − 1) r^{|m|} e^{imθ}` has the
two-ladder sum for `0 ≤ r < 1`; away from the forward direction its Abel limit is
`2i sin(πα) e^{iθ}/(1 − e^{iθ})`, and the normalised intensity tends to
`sin²(πα) / (2πk sin²(θ/2))`. -/
theorem ab_planar_amplitude_abel {α : ℝ} (hα : 0 ≤ α) (hα₁ : α < 1) {k : ℝ} (hk : 0 < k)
    (θ : ℝ) :
    (∀ r : ℝ, 0 ≤ r → r < 1 →
      HasSum (fun m : ℤ => (cexp (2 * (abPhaseShift α m : ℂ) * I) - 1) * (r : ℂ) ^ m.natAbs *
          cexp (I * ((m : ℂ) * (θ : ℂ))))
        (abAbelPartialWaves α r (cexp (I * (θ : ℂ))))) ∧
    (Real.sin (θ / 2) ≠ 0 → ∀ r : ℕ → ℝ, (∀ n, 0 ≤ r n) → (∀ n, r n < 1) →
      Tendsto r atTop (𝓝 1) →
      Tendsto (fun n => ∑' m : ℤ, (cexp (2 * (abPhaseShift α m : ℂ) * I) - 1) *
          ((r n : ℝ) : ℂ) ^ m.natAbs * cexp (I * ((m : ℂ) * (θ : ℂ)))) atTop
        (𝓝 (2 * I * (Real.sin (Real.pi * α) : ℂ) * cexp (I * (θ : ℂ)) /
          (1 - cexp (I * (θ : ℂ))))) ∧
      Tendsto (fun n => ‖∑' m : ℤ, (cexp (2 * (abPhaseShift α m : ℂ) * I) - 1) *
          ((r n : ℝ) : ℂ) ^ m.natAbs * cexp (I * ((m : ℂ) * (θ : ℂ)))‖ ^ 2 /
          (2 * Real.pi * k)) atTop
        (𝓝 (Real.sin (Real.pi * α) ^ 2 / (2 * Real.pi * k * Real.sin (θ / 2) ^ 2)))) := by
  sorry

end Coelestis.AdvancedQuantum
