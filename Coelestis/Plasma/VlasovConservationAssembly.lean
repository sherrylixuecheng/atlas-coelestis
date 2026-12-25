import Coelestis.Plasma.VlasovPhaseSpaceConservation

/-!
# Vlasov–Poisson conservation laws in `d` dimensions: assembly (PL-05)

Theory. Vlasov (1938): along solutions of the Vlasov equation
`∂ₜf + v·∇ₓf + E·∇ᵥf = 0` the phase-space volume is preserved, so mass and every Casimir
`∫ G(f)` are conserved; for the self-consistent Vlasov–Poisson system (`E = -∇φ`,
`-Δφ = ρ - n₀`) the total kinetic plus field energy is conserved.

This module re-exposes, under one module, the results proved in
`Coelestis.Plasma.VlasovPhaseSpaceConservation`. Each theorem below is a wrapper with the
hypotheses of the original intact.

Setting: phase space `ℝᵈ × ℝᵈ` in any dimension `d`, for `C¹` solutions with compact
phase-space support (locally uniformly in time), and the periodic phase space `𝕋ᵈ × ℝᵈ`
(`1`-periodic in position, vanishing at large velocity). Unit charge and mass. On `ℝᵈ` the
field-energy and self-consistent momentum results carry explicit decay and domination
hypotheses on `φ`; on `𝕋ᵈ` no decay hypotheses are needed.

Not covered: existence, uniqueness or regularity of solutions; non-compactly supported `f` on
`ℝᵈ × ℝᵈ`; net-charge configurations on `ℝᵈ` in `d ≤ 3`, where `φ ∂φ` is not integrable;
general period lattices (only `ℤᵈ`).

Catalogue id: PL-05. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Filter
open scoped Topology

/-- PL-05.1. Phase-space transport identity for the divergence-free Vlasov field in `d` dimensions.
-/
theorem vlasov_phase_integral_hasDerivAt_anyDim {d : ℕ} (Q : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (hQ : ContDiff ℝ 1 (Function.uncurry Q))
    (hE : ∀ t, Continuous (E t))
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, Q t z = 0) (t : ℝ) :
    HasDerivAt (fun s => ∫ z, Q s z)
      (∫ z, fderiv ℝ (Function.uncurry Q) (t, z) (1, (z.2, E t z.1))) t :=
  vlasov_phase_integral_hasDerivAt (d := d) (Q := Q) (E := E) (hQ := hQ) (hE := hE) (hSupp := hSupp)
    (t := t)

/-- PL-05.2. Mass conservation for compactly supported `C¹` Vlasov solutions in `d` dimensions. -/
theorem vlasov_mass_conserved_anyDim {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hE : ∀ t, Continuous (E t))
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0) (t : ℝ) :
    ∫ z, f t z = ∫ z, f 0 z :=
  vlasov_mass_conserved (d := d) (f := f) (E := E) (hf := hf) (hE := hE) (hSupp := hSupp)
    (hVlasov := hVlasov) (t := t)

/-- PL-05.3. Casimir conservation `∫ G(f)` for `C¹` `G` with `G 0 = 0` in `d` dimensions. -/
theorem vlasov_casimir_conserved_anyDim {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (G : ℝ → ℝ) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hE : ∀ t, Continuous (E t)) (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0)
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0) (t : ℝ) :
    ∫ z, G (f t z) = ∫ z, G (f 0 z) :=
  vlasov_casimir_conserved (d := d) (f := f) (E := E) (G := G) (hf := hf) (hE := hE) (hG := hG)
    (hG0 := hG0) (hSupp := hSupp) (hVlasov := hVlasov) (t := t)

/-- PL-05.4. Weighted phase-space moment balance. -/
theorem vlasov_weighted_moment_hasDerivAt_anyDim {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (w : VlasovPhaseSpace d → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t)) (hw : ContDiff ℝ 1 w)
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0) (t : ℝ) :
    HasDerivAt (fun s => ∫ z, w z * f s z)
      (∫ z, fderiv ℝ w z (z.2, E t z.1) * f t z) t :=
  vlasov_weighted_moment_hasDerivAt (d := d) (f := f) (E := E) (w := w) (hf := hf) (hE := hE)
    (hw := hw) (hSupp := hSupp) (hVlasov := hVlasov) (t := t)

/-- PL-05.5. Momentum balance `d/dt ∫ vₖ f = ∫ Eₖ f`. -/
theorem vlasov_momentum_balance_anyDim {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (k : Fin d) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hE : ∀ t, Continuous (E t))
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0) (t : ℝ) :
    HasDerivAt (fun s => ∫ z, z.2 k * f s z) (∫ z, E t z.1 k * f t z) t :=
  vlasov_momentum_balance (d := d) (f := f) (E := E) (k := k) (hf := hf) (hE := hE) (hSupp := hSupp)
    (hVlasov := hVlasov) (t := t)

/-- PL-05.6. Kinetic-energy balance `d/dt ∫ (|v|²/2) f = ∫ (v·E) f`. -/
theorem vlasov_kinetic_energy_balance_anyDim {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hE : ∀ t, Continuous (E t))
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0) (t : ℝ) :
    HasDerivAt (fun s => ∫ z, (∑ i, z.2 i ^ 2 / 2) * f s z)
      (∫ z, (∑ i, z.2 i * E t z.1 i) * f t z) t :=
  vlasov_kinetic_energy_balance (d := d) (f := f) (E := E) (hf := hf) (hE := hE) (hSupp := hSupp)
    (hVlasov := hVlasov) (t := t)

/-- PL-05.7. Total energy conservation for `d`-dimensional Vlasov–Poisson with a static background,
under decay hypotheses. -/
theorem vlasov_poisson_energy_conserved_anyDim {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ) (n₀ : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hn₀ : Continuous n₀) (hn₀c : HasCompactSupport n₀)
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hField : ∀ t x i, E t x i = -vlasovPotDx φ i t x)
    (hPoisson : ∀ t x, -∑ i, vlasovPotDxx φ i t x = vlasovPhaseDensity f t x - n₀ x)
    (hDecayGrad : ∀ t i, Integrable fun x => vlasovPotDx φ i t x * vlasovPotDx φ i t x)
    (hDecayPot : ∀ t i, Integrable fun x => φ t x * vlasovPotDx φ i t x)
    (hDecayPotLap : ∀ t i, Integrable fun x => φ t x * vlasovPotDxx φ i t x)
    (hDecayRate : ∀ t i, Integrable fun x => vlasovPotDt φ t x * vlasovPotDx φ i t x)
    (hDecayRateLap : ∀ t i, Integrable fun x => vlasovPotDt φ t x * vlasovPotDxx φ i t x)
    (hDecayRateGrad : ∀ t i, Integrable fun x => vlasovPotDxt φ i t x * vlasovPotDx φ i t x)
    (hDominated : ∀ t₀ : ℝ, ∃ g : (Fin d → ℝ) → ℝ, Integrable g ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ x, |∑ i, vlasovPotDx φ i t x * vlasovPotDxt φ i t x| ≤ g x)
    (t : ℝ) :
    vlasovPhaseKinetic f t + vlasovFieldEnergy φ t =
      vlasovPhaseKinetic f 0 + vlasovFieldEnergy φ 0 :=
  vlasov_poisson_energy_conserved (d := d) (f := f) (E := E) (φ := φ) (n₀ := n₀) (hf := hf)
    (hφ := hφ) (hn₀ := hn₀) (hn₀c := hn₀c) (hSupp := hSupp) (hVlasov := hVlasov) (hField := hField)
    (hPoisson := hPoisson) (hDecayGrad := hDecayGrad) (hDecayPot := hDecayPot)
    (hDecayPotLap := hDecayPotLap) (hDecayRate := hDecayRate) (hDecayRateLap := hDecayRateLap)
    (hDecayRateGrad := hDecayRateGrad) (hDominated := hDominated) (t := t)

/-- PL-05.8. Self-consistent momentum balance on `ℝᵈ`, `d/dt ∫ vₖ f = -∫ ∂ₖφ n₀`, under decay
hypotheses. -/
theorem vlasov_poisson_momentum_balance_anyDim {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ) (n₀ : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hn₀ : Continuous n₀) (hn₀c : HasCompactSupport n₀)
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hField : ∀ t x i, E t x i = -vlasovPotDx φ i t x)
    (hPoisson : ∀ t x, -∑ i, vlasovPotDxx φ i t x = vlasovPhaseDensity f t x - n₀ x)
    (hDecayGrad : ∀ t i, Integrable fun x => vlasovPotDx φ i t x * vlasovPotDx φ i t x)
    (hDecayMix : ∀ t i k, Integrable fun x => vlasovPotDx φ k t x * vlasovPotDx φ i t x)
    (hDecayMixLap : ∀ t i k, Integrable fun x => vlasovPotDx φ k t x * vlasovPotDxx φ i t x)
    (hDecayHess : ∀ t i k, Integrable fun x => vlasovPotDxy φ i k t x * vlasovPotDx φ i t x)
    (k : Fin d) (t : ℝ) :
    HasDerivAt (fun s => ∫ z, z.2 k * f s z) (-∫ x, vlasovPotDx φ k t x * n₀ x) t :=
  vlasov_poisson_momentum_balance (d := d) (f := f) (E := E) (φ := φ) (n₀ := n₀) (hf := hf)
    (hφ := hφ) (hn₀ := hn₀) (hn₀c := hn₀c) (hSupp := hSupp) (hVlasov := hVlasov) (hField := hField)
    (hPoisson := hPoisson) (hDecayGrad := hDecayGrad) (hDecayMix := hDecayMix)
    (hDecayMixLap := hDecayMixLap) (hDecayHess := hDecayHess) (k := k) (t := t)

/-- PL-05.9. Total momentum conservation for Vlasov–Poisson on `ℝᵈ` without background, under decay
hypotheses. -/
theorem vlasov_poisson_momentum_conserved_anyDim {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hField : ∀ t x i, E t x i = -vlasovPotDx φ i t x)
    (hPoisson : ∀ t x, -∑ i, vlasovPotDxx φ i t x = vlasovPhaseDensity f t x)
    (hDecayGrad : ∀ t i, Integrable fun x => vlasovPotDx φ i t x * vlasovPotDx φ i t x)
    (hDecayMix : ∀ t i k, Integrable fun x => vlasovPotDx φ k t x * vlasovPotDx φ i t x)
    (hDecayMixLap : ∀ t i k, Integrable fun x => vlasovPotDx φ k t x * vlasovPotDxx φ i t x)
    (hDecayHess : ∀ t i k, Integrable fun x => vlasovPotDxy φ i k t x * vlasovPotDx φ i t x)
    (k : Fin d) (t : ℝ) :
    ∫ z, z.2 k * f t z = ∫ z, z.2 k * f 0 z :=
  vlasov_poisson_momentum_conserved (d := d) (f := f) (E := E) (φ := φ) (hf := hf) (hφ := hφ)
    (hSupp := hSupp) (hVlasov := hVlasov) (hField := hField) (hPoisson := hPoisson)
    (hDecayGrad := hDecayGrad) (hDecayMix := hDecayMix) (hDecayMixLap := hDecayMixLap)
    (hDecayHess := hDecayHess) (k := k) (t := t)

/-- PL-05.10. Phase-space transport identity on `𝕋ᵈ × ℝᵈ`. -/
theorem vlasov_torus_integral_hasDerivAt_anyDim {d : ℕ} (Q : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (hQ : ContDiff ℝ 1 (Function.uncurry Q))
    (hE : ∀ t, Continuous (E t)) (hPer : ∀ t x v i, Q t (x + Pi.single i 1, v) = Q t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → Q t (x, v) = 0) (t : ℝ) :
    HasDerivAt (fun s => ∫ z, Q s z ∂(vlasovTorusMeasure d))
      (∫ z, fderiv ℝ (Function.uncurry Q) (t, z) (1, (z.2, E t z.1))
      ∂(vlasovTorusMeasure d)) t :=
  vlasov_torus_integral_hasDerivAt (d := d) (Q := Q) (E := E) (hQ := hQ) (hE := hE) (hPer := hPer)
    (hVel := hVel) (t := t)

/-- PL-05.11. Mass conservation on `𝕋ᵈ × ℝᵈ`. -/
theorem vlasov_torus_mass_conserved_anyDim {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hE : ∀ t, Continuous (E t)) (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0) (t : ℝ) :
    ∫ z, f t z ∂(vlasovTorusMeasure d) = ∫ z, f 0 z ∂(vlasovTorusMeasure d) :=
  vlasov_torus_mass_conserved (d := d) (f := f) (E := E) (hf := hf) (hE := hE) (hPer := hPer)
    (hVel := hVel) (hVlasov := hVlasov) (t := t)

/-- PL-05.12. Casimir conservation `∫ G(f)` on `𝕋ᵈ × ℝᵈ` for `C¹` `G` with `G 0 = 0`. -/
theorem vlasov_torus_casimir_conserved_anyDim {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (G : ℝ → ℝ) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hE : ∀ t, Continuous (E t)) (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0)
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0) (t : ℝ) :
    ∫ z, G (f t z) ∂(vlasovTorusMeasure d) = ∫ z, G (f 0 z) ∂(vlasovTorusMeasure d) :=
  vlasov_torus_casimir_conserved (d := d) (f := f) (E := E) (G := G) (hf := hf) (hE := hE)
    (hG := hG) (hG0 := hG0) (hPer := hPer) (hVel := hVel) (hVlasov := hVlasov) (t := t)

/-- PL-05.13. Weighted phase-space moment balance on `𝕋ᵈ × ℝᵈ`. -/
theorem vlasov_torus_weighted_moment_hasDerivAt_anyDim {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (w : VlasovPhaseSpace d → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t)) (hw : ContDiff ℝ 1 w)
    (hwPer : ∀ x v i, w (x + Pi.single i 1, v) = w (x, v))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0) (t : ℝ) :
    HasDerivAt (fun s => ∫ z, w z * f s z ∂(vlasovTorusMeasure d))
      (∫ z, fderiv ℝ w z (z.2, E t z.1) * f t z ∂(vlasovTorusMeasure d)) t :=
  vlasov_torus_weighted_moment_hasDerivAt (d := d) (f := f) (E := E) (w := w) (hf := hf) (hE := hE)
    (hw := hw) (hwPer := hwPer) (hPer := hPer) (hVel := hVel) (hVlasov := hVlasov) (t := t)

/-- PL-05.14. Momentum balance `d/dt ∫ vₖ f = ∫ Eₖ f` on `𝕋ᵈ × ℝᵈ`. -/
theorem vlasov_torus_momentum_balance_anyDim {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (k : Fin d) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hE : ∀ t, Continuous (E t)) (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0) (t : ℝ) :
    HasDerivAt (fun s => ∫ z, z.2 k * f s z ∂(vlasovTorusMeasure d))
      (∫ z, E t z.1 k * f t z ∂(vlasovTorusMeasure d)) t :=
  vlasov_torus_momentum_balance (d := d) (f := f) (E := E) (k := k) (hf := hf) (hE := hE)
    (hPer := hPer) (hVel := hVel) (hVlasov := hVlasov) (t := t)

/-- PL-05.15. Kinetic-energy balance `d/dt ∫ (|v|²/2) f = ∫ (v·E) f` on `𝕋ᵈ × ℝᵈ`. -/
theorem vlasov_torus_kinetic_energy_balance_anyDim {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hE : ∀ t, Continuous (E t)) (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0) (t : ℝ) :
    HasDerivAt (fun s => ∫ z, (∑ i, z.2 i ^ 2 / 2) * f s z ∂(vlasovTorusMeasure d))
      (∫ z, (∑ i, z.2 i * E t z.1 i) * f t z ∂(vlasovTorusMeasure d)) t :=
  vlasov_torus_kinetic_energy_balance (d := d) (f := f) (E := E) (hf := hf) (hE := hE)
    (hPer := hPer) (hVel := hVel) (hVlasov := hVlasov) (t := t)

/-- PL-05.16. Total energy conservation for `d`-dimensional Vlasov–Poisson on `𝕋ᵈ × ℝᵈ` with a
static (e.g. uniform) background. -/
theorem vlasov_torus_poisson_energy_conserved_anyDim {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ) (n₀ : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hn₀ : Continuous n₀) (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hφPer : ∀ t x i, φ t (x + Pi.single i 1) = φ t x)
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hField : ∀ t x i, E t x i = -vlasovPotDx φ i t x)
    (hPoisson : ∀ t x, -∑ i, vlasovPotDxx φ i t x = vlasovPhaseDensity f t x - n₀ x) (t : ℝ) :
    vlasovTorusKinetic f t + vlasovTorusFieldEnergy φ t =
      vlasovTorusKinetic f 0 + vlasovTorusFieldEnergy φ 0 :=
  vlasov_torus_poisson_energy_conserved (d := d) (f := f) (E := E) (φ := φ) (n₀ := n₀) (hf := hf)
    (hφ := hφ) (hn₀ := hn₀) (hPer := hPer) (hφPer := hφPer) (hVel := hVel) (hVlasov := hVlasov)
    (hField := hField) (hPoisson := hPoisson) (t := t)

/-- PL-05.17. Self-consistent momentum balance on `𝕋ᵈ × ℝᵈ`, `d/dt Pₖ = -∫_cell ∂ₖφ n₀`. -/
theorem vlasov_torus_poisson_momentum_balance_anyDim {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ) (n₀ : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hn₀ : Continuous n₀) (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hφPer : ∀ t x i, φ t (x + Pi.single i 1) = φ t x)
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hField : ∀ t x i, E t x i = -vlasovPotDx φ i t x)
    (hPoisson : ∀ t x, -∑ i, vlasovPotDxx φ i t x = vlasovPhaseDensity f t x - n₀ x) (k : Fin d)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, z.2 k * f s z ∂(vlasovTorusMeasure d))
      (-∫ x in vlasovCell d, vlasovPotDx φ k t x * n₀ x) t :=
  vlasov_torus_poisson_momentum_balance (d := d) (f := f) (E := E) (φ := φ) (n₀ := n₀) (hf := hf)
    (hφ := hφ) (hn₀ := hn₀) (hPer := hPer) (hφPer := hφPer) (hVel := hVel) (hVlasov := hVlasov)
    (hField := hField) (hPoisson := hPoisson) (k := k) (t := t)

/-- PL-05.18. Total momentum conservation on `𝕋ᵈ × ℝᵈ` with a uniform neutralising background. -/
theorem vlasov_torus_poisson_momentum_conserved_anyDim {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ) (nbar : ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hφPer : ∀ t x i, φ t (x + Pi.single i 1) = φ t x)
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hField : ∀ t x i, E t x i = -vlasovPotDx φ i t x)
    (hPoisson : ∀ t x, -∑ i, vlasovPotDxx φ i t x = vlasovPhaseDensity f t x - nbar) (k : Fin d)
    (t : ℝ) :
    ∫ z, z.2 k * f t z ∂(vlasovTorusMeasure d) = ∫ z, z.2 k * f 0 z ∂(vlasovTorusMeasure d) :=
  vlasov_torus_poisson_momentum_conserved (d := d) (f := f) (E := E) (φ := φ) (nbar := nbar)
    (hf := hf) (hφ := hφ) (hPer := hPer) (hφPer := hφPer) (hVel := hVel) (hVlasov := hVlasov)
    (hField := hField) (hPoisson := hPoisson) (k := k) (t := t)

end Coelestis.Plasma
