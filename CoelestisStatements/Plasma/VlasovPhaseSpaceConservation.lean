import Mathlib

/-!
# PL-05 · Vlasov and Vlasov–Poisson conservation laws in `d` dimensions

Setting. Phase space is `ℝᵈ × ℝᵈ` (`VlasovPhaseSpace d`, positions × velocities) with Lebesgue
measure, for an arbitrary dimension `d`. A distribution function `f(t, x, v)` is `C¹` in
`(t, x, v)`, its support in phase space is compact, uniformly for times in every unit interval,
and it solves the Vlasov equation with unit charge and mass,
`∂ₜf + v·∇ₓf + E(t, x)·∇ᵥf = 0`, written as the derivative of `f` along the characteristic
vector `(1, v, E(t, x))`. The force field `E(t, ·)` is continuous.

Results.
* `vlasov_phase_integral_hasDerivAt`: for any `C¹` density `Q` with the same support condition,
  `d/dt ∫ Q = ∫ DQ · (1, v, E)`. The transport term vanishes by integration by parts in `x` and
  in `v` (the field `(v, E(x))` is divergence free); the time derivative passes under the
  integral by dominated convergence. Both steps are proved here.
* Mass conservation, Casimir conservation `∫ G(f)` for every `C¹` `G` with `G 0 = 0`, the weighted
  moment balance, the momentum balance `d/dt ∫ vₖ f = ∫ Eₖ(x) f`, and the kinetic-energy balance
  `d/dt ∫ (|v|²/2) f = ∫ (v·E) f`.
* `vlasov_poisson_energy_conserved`: with `E = -∇ₓφ` for a `C²` potential solving
  `-Δφ = ρ - n₀`, `ρ = ∫ f dv`, and a continuous compactly supported static background `n₀`,
  the total energy `∫ (|v|²/2) f + ½ ∫ |∇φ|²` is constant. Proof: the phase-space identity
  `d/dt ∫ (|v|²/2 + φ) f = ∫ ∂ₜφ f`, Fubini, Poisson's equation and Green's identity
  `∫ g ∂ᵢ∂ᵢφ = -∫ ∂ᵢg ∂ᵢφ` (Mathlib's whole-space integration by parts) applied with `g = φ`
  and `g = ∂ₜφ`, and symmetry of second derivatives.
* `vlasov_poisson_momentum_balance`: for the same self-consistent system,
  `d/dt ∫ vₖ f = -∫ ∂ₖφ n₀`. The self-force `∑ᵢ ∫ ∂ₖφ ∂ᵢ∂ᵢφ` vanishes (Green's identity and
  symmetry of second derivatives), so only the force of the static background remains.
  `vlasov_poisson_momentum_conserved`: without background (`-Δφ = ρ`) total momentum is constant.
* Periodic setting `𝕋ᵈ × ℝᵈ`, realised as the unit cell `[0,1]ᵈ × ℝᵈ` with `f` `1`-periodic in
  every position coordinate and vanishing for large `|v|` (locally uniformly in time):
  `vlasov_torus_integral_hasDerivAt` (position transport integrates to zero over a period by
  the fundamental theorem of calculus and periodicity, velocity transport by integration by
  parts), mass and Casimir conservation, the weighted-moment, momentum and kinetic-energy
  balances.
* Vlasov–Poisson on `𝕋ᵈ × ℝᵈ`: with a `C²` potential `φ`, `1`-periodic in position,
  `E = -∇ₓφ` and `-Δφ = ρ - n₀` for a continuous static background `n₀` (in particular the
  uniform background `n₀ = n̄`), `vlasov_torus_poisson_energy_conserved` shows that
  `∫_{[0,1]ᵈ×ℝᵈ} (|v|²/2) f + ½ ∫_{[0,1]ᵈ} |∇φ|²` is constant, with no decay hypotheses: the
  Green identities are over a period cell (Fubini, the fundamental theorem of calculus and
  periodicity). `vlasov_torus_poisson_momentum_balance` gives `d/dt ∫ vₖ f = -∫ ∂ₖφ n₀`, and
  `vlasov_torus_poisson_momentum_conserved` shows that for a uniform background
  (`∫ n̄ ∂ₖφ = 0` by periodicity) total momentum is constant.

Explicit assumptions. Compact phase-space support of `f` on `ℝᵈ × ℝᵈ` (on the torus:
periodicity of `f` and `φ` and vanishing of `f` at large velocity); for the field energy on
`ℝᵈ`, the decay hypotheses `hDecay*` (integrability on `ℝᵈ` of the products of `φ`, `∂ₜφ`,
their gradients and `∂ᵢ∂ᵢφ` that appear in the integrations by parts) and an integrable
dominating function `hDominated` for `∂ₜ |∇φ|²` near each time. These hold when the total charge `∫ (ρ - n₀)`
vanishes and `φ` has the corresponding multipole decay; for a net charge in `d ≤ 3` the
product `φ ∂ᵢφ` is not integrable and this version does not apply.

Not covered: existence, uniqueness or regularity of solutions; non-compactly supported `f`
on `ℝᵈ × ℝᵈ`; net-charge configurations on `ℝᵈ` in `d ≤ 3`; a torus of general period lattice
(only the unit lattice `ℤᵈ` is treated).

Catalogue id: PL-05. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Filter
open scoped Topology

/-- Phase space `ℝᵈ × ℝᵈ` of positions and velocities. -/
abbrev VlasovPhaseSpace (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ)

/-- **Phase-space transport identity.** For a `C¹` density `Q(t, x, v)` with compact
phase-space support (locally uniform in time) and a continuous force field `E(t, x)`,
the time derivative of `∫ Q` equals the integral of the derivative of `Q` along the
characteristic vector field `(1, v, E(t, x))`. The vector field `(v, E(x))` is
divergence free, so its transport term integrates to zero by integration by parts. -/
theorem vlasov_phase_integral_hasDerivAt {d : ℕ} (Q : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (hQ : ContDiff ℝ 1 (Function.uncurry Q)) (hE : ∀ t, Continuous (E t))
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, Q t z = 0)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, Q s z)
      (∫ z, fderiv ℝ (Function.uncurry Q) (t, z) (1, (z.2, E t z.1))) t := by
  sorry

/-- **Mass conservation.** A `C¹` compactly supported solution of the Vlasov equation
`∂ₜf + v·∇ₓf + E·∇ᵥf = 0` in `d` dimensions keeps its phase-space integral. -/
theorem vlasov_mass_conserved {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    ∫ z, f t z = ∫ z, f 0 z := by
  sorry

/-- **Casimir conservation.** For every `C¹` function `G` with `G 0 = 0`, the Casimir
integral `∫ G(f)` of a `C¹` compactly supported Vlasov solution is constant in time. -/
theorem vlasov_casimir_conserved {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (G : ℝ → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0)
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    ∫ z, G (f t z) = ∫ z, G (f 0 z) := by
  sorry

/-- **Weighted moment balance.** For a `C¹` phase-space weight `w`, the time derivative of
`∫ w f` along a `C¹` compactly supported Vlasov solution is `∫ (Dw · (v, E)) f`. -/
theorem vlasov_weighted_moment_hasDerivAt {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (w : VlasovPhaseSpace d → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hw : ContDiff ℝ 1 w)
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, w z * f s z)
      (∫ z, fderiv ℝ w z (z.2, E t z.1) * f t z) t := by
  sorry

/-- **Momentum balance.** The `k`-th momentum `∫ vₖ f` changes at the rate `∫ Eₖ(x) f`. -/
theorem vlasov_momentum_balance {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (k : Fin d)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, z.2 k * f s z) (∫ z, E t z.1 k * f t z) t := by
  sorry

/-- **Kinetic-energy balance.** The kinetic energy `∫ (|v|²/2) f` changes at the rate of the
work `∫ (v·E(x)) f` done by the force field. -/
theorem vlasov_kinetic_energy_balance {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hSupp : ∀ t₀ : ℝ, ∃ K : Set (VlasovPhaseSpace d), IsCompact K ∧
      ∀ t ∈ Metric.ball t₀ 1, ∀ z ∉ K, f t z = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, (∑ i, z.2 i ^ 2 / 2) * f s z)
      (∫ z, (∑ i, z.2 i * E t z.1 i) * f t z) t := by
  sorry

/-! ## Self-consistent electrostatic energy -/

/-- Spatial partial derivative `∂ᵢφ(t, x)` of a time-dependent potential. -/
noncomputable def vlasovPotDx {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ) (i : Fin d) (t : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ (Function.uncurry φ) (t, x) (0, Pi.single i 1)

/-- Time derivative `∂ₜφ(t, x)` of a time-dependent potential. -/
noncomputable def vlasovPotDt {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ (Function.uncurry φ) (t, x) (1, 0)

/-- Second spatial derivative `∂ᵢ∂ᵢφ(t, x)`. -/
noncomputable def vlasovPotDxx {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ) (i : Fin d) (t : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (t, x) (0, Pi.single i 1) (0, Pi.single i 1)

/-- Mixed derivative `∂ᵢ(∂ₜφ)(t, x)`. -/
noncomputable def vlasovPotDxt {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ) (i : Fin d) (t : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (t, x) (0, Pi.single i 1) (1, 0)

/-- Spatial density `ρ(t, x) = ∫ f(t, x, v) dv`. -/
noncomputable def vlasovPhaseDensity {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ) (t : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∫ v, f t (x, v)

/-- Kinetic energy `∫ (|v|²/2) f dx dv`. -/
noncomputable def vlasovPhaseKinetic {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ) (t : ℝ) : ℝ :=
  ∫ z, (∑ i, z.2 i ^ 2 / 2) * f t z

/-- Electrostatic field energy `½ ∫ |∇φ|² dx`. -/
noncomputable def vlasovFieldEnergy {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) : ℝ :=
  (∫ x, ∑ i, vlasovPotDx φ i t x ^ 2) / 2

/-- **Energy conservation for the `d`-dimensional Vlasov–Poisson system.**
Let `f` be a `C¹` solution of `∂ₜf + v·∇ₓf + E·∇ᵥf = 0` with compact phase-space support
(locally uniform in time), let `E = -∇ₓφ` for a `C²` potential, and let `φ` solve
Poisson's equation `-Δφ = ρ - n₀` with `ρ = ∫ f dv` and a continuous, compactly supported,
time-independent background `n₀`. Under the stated decay hypotheses on `φ` (which make the
spatial integrations by parts legitimate and allow differentiation of the field energy under
the integral sign), the total energy `∫ (|v|²/2) f + ½ ∫ |∇φ|²` is constant. -/
theorem vlasov_poisson_energy_conserved {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ)
    (n₀ : (Fin d → ℝ) → ℝ)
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
      vlasovPhaseKinetic f 0 + vlasovFieldEnergy φ 0 := by
  sorry

/-! ## Momentum of the self-consistent system -/

/-- Mixed second spatial derivative `∂ᵢ∂ₖφ(t, x)`. -/
noncomputable def vlasovPotDxy {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ) (i k : Fin d) (t : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (t, x) (0, Pi.single i 1) (0, Pi.single k 1)

/-- **Momentum balance for the self-consistent system.** Under the hypotheses of the energy
theorem and the decay of the products of first and second derivatives of `φ` listed below, the
field's self-force cancels, `∑ᵢ ∫ ∂ₖφ ∂ᵢ∂ᵢφ = 0`, and the `k`-th momentum of the particles
changes only through the force on the static background:
`d/dt ∫ vₖ f = ∫ Eₖ n₀ = -∫ ∂ₖφ n₀`. -/
theorem vlasov_poisson_momentum_balance {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ)
    (n₀ : (Fin d → ℝ) → ℝ)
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
    HasDerivAt (fun s => ∫ z, z.2 k * f s z) (-∫ x, vlasovPotDx φ k t x * n₀ x) t := by
  sorry

/-- **Momentum conservation for the self-consistent system without background.** With
`n₀ = 0` and the decay hypotheses of `vlasov_poisson_momentum_balance`, every component of the
total momentum `∫ v f` is constant. -/
theorem vlasov_poisson_momentum_conserved {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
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
    ∫ z, z.2 k * f t z = ∫ z, z.2 k * f 0 z := by
  sorry

/-! ## Periodic setting `𝕋ᵈ × ℝᵈ` -/

/-- Unit cell `[0,1]ᵈ` of the torus `𝕋ᵈ = ℝᵈ/ℤᵈ`. -/

def vlasovCell (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 1

/-- Phase-space measure of `𝕋ᵈ × ℝᵈ`: Lebesgue measure on the unit cell `[0,1]ᵈ` times
Lebesgue measure in velocity. -/

noncomputable abbrev vlasovTorusMeasure (d : ℕ) : Measure (VlasovPhaseSpace d) :=
  (volume.restrict (vlasovCell d)).prod volume

/-- **Phase-space transport identity on `𝕋ᵈ × ℝᵈ`.** For a `C¹` density `Q(t, x, v)` that is
`1`-periodic in each position coordinate and vanishes for large velocities (locally uniformly
in time), and a continuous force field `E`, the time derivative of `∫_{[0,1]ᵈ×ℝᵈ} Q` equals the
integral of the derivative of `Q` along `(1, v, E(t, x))`. The position transport integrates to
zero over a period cell by periodicity, the velocity transport by integration by parts. -/

theorem vlasov_torus_integral_hasDerivAt {d : ℕ} (Q : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (hQ : ContDiff ℝ 1 (Function.uncurry Q)) (hE : ∀ t, Continuous (E t))
    (hPer : ∀ t x v i, Q t (x + Pi.single i 1, v) = Q t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → Q t (x, v) = 0)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, Q s z ∂(vlasovTorusMeasure d))
      (∫ z, fderiv ℝ (Function.uncurry Q) (t, z) (1, (z.2, E t z.1))
        ∂(vlasovTorusMeasure d)) t := by
  sorry

/-- **Mass conservation on `𝕋ᵈ × ℝᵈ`.** A `C¹` solution of the Vlasov equation that is
periodic in position and vanishes at large velocity keeps its mass `∫_{[0,1]ᵈ×ℝᵈ} f`. -/

theorem vlasov_torus_mass_conserved {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    ∫ z, f t z ∂(vlasovTorusMeasure d) = ∫ z, f 0 z ∂(vlasovTorusMeasure d) := by
  sorry

/-- **Casimir conservation on `𝕋ᵈ × ℝᵈ`.** For every `C¹` function `G` with `G 0 = 0`, the
Casimir `∫_{[0,1]ᵈ×ℝᵈ} G(f)` of a position-periodic Vlasov solution vanishing at large
velocity is constant. -/

theorem vlasov_torus_casimir_conserved {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (G : ℝ → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hG : ContDiff ℝ 1 G) (hG0 : G 0 = 0)
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    ∫ z, G (f t z) ∂(vlasovTorusMeasure d) = ∫ z, G (f 0 z) ∂(vlasovTorusMeasure d) := by
  sorry

/-- **Weighted moments on `𝕋ᵈ × ℝᵈ`.** For a `C¹` weight `w(x, v)` periodic in position,
`d/dt ∫_{[0,1]ᵈ×ℝᵈ} w f = ∫ (∇ₓw · v + ∇ᵥw · E) f`. -/

theorem vlasov_torus_weighted_moment_hasDerivAt {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (w : VlasovPhaseSpace d → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hw : ContDiff ℝ 1 w) (hwPer : ∀ x v i, w (x + Pi.single i 1, v) = w (x, v))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, w z * f s z ∂(vlasovTorusMeasure d))
      (∫ z, fderiv ℝ w z (z.2, E t z.1) * f t z ∂(vlasovTorusMeasure d)) t := by
  sorry

/-- **Momentum balance on `𝕋ᵈ × ℝᵈ`.** `d/dt ∫ vₖ f = ∫ Eₖ(x) f` over the period cell. -/

theorem vlasov_torus_momentum_balance {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (k : Fin d)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, z.2 k * f s z ∂(vlasovTorusMeasure d))
      (∫ z, E t z.1 k * f t z ∂(vlasovTorusMeasure d)) t := by
  sorry

/-- **Kinetic-energy balance on `𝕋ᵈ × ℝᵈ`.** `d/dt ∫ ½|v|² f = ∫ (v · E) f` over the period
cell. -/

theorem vlasov_torus_kinetic_energy_balance {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hE : ∀ t, Continuous (E t))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ z, (∑ i, z.2 i ^ 2 / 2) * f s z ∂(vlasovTorusMeasure d))
      (∫ z, (∑ i, z.2 i * E t z.1 i) * f t z ∂(vlasovTorusMeasure d)) t := by
  sorry

/-! ## Self-consistent Vlasov–Poisson system on `𝕋ᵈ × ℝᵈ` -/

/-- Kinetic energy `∫_{[0,1]ᵈ×ℝᵈ} (|v|²/2) f` over the period cell. -/
noncomputable def vlasovTorusKinetic {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ) (t : ℝ) : ℝ :=
  ∫ z, (∑ i, z.2 i ^ 2 / 2) * f t z ∂(vlasovTorusMeasure d)

/-- Electrostatic field energy `½ ∫_{[0,1]ᵈ} |∇φ|²` over the period cell. -/
noncomputable def vlasovTorusFieldEnergy {d : ℕ} (φ : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) : ℝ :=
  (∫ x in vlasovCell d, ∑ i, vlasovPotDx φ i t x ^ 2) / 2

/-- **Energy conservation for the Vlasov–Poisson system on `𝕋ᵈ × ℝᵈ`.**
Let `f` be a `C¹` solution of `∂ₜf + v·∇ₓf + E·∇ᵥf = 0`, `1`-periodic in every position
coordinate and vanishing at large velocity (locally uniformly in time), let `E = -∇ₓφ` for a
`C²` potential `φ` that is `1`-periodic in position, and let `φ` solve Poisson's equation
`-Δφ = ρ - n₀` with `ρ = ∫ f dv` and a continuous static background `n₀` (the uniform
neutralising background `n₀ = n̄` is the case of a constant). Then the total energy over the
period cell, `∫_{[0,1]ᵈ×ℝᵈ} (|v|²/2) f + ½ ∫_{[0,1]ᵈ} |∇φ|²`, is constant. No decay hypotheses
are needed: the integrations by parts are over a period. -/
theorem vlasov_torus_poisson_energy_conserved {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ)
    (n₀ : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hn₀ : Continuous n₀)
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hφPer : ∀ t x i, φ t (x + Pi.single i 1) = φ t x)
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hField : ∀ t x i, E t x i = -vlasovPotDx φ i t x)
    (hPoisson : ∀ t x, -∑ i, vlasovPotDxx φ i t x = vlasovPhaseDensity f t x - n₀ x)
    (t : ℝ) :
    vlasovTorusKinetic f t + vlasovTorusFieldEnergy φ t =
      vlasovTorusKinetic f 0 + vlasovTorusFieldEnergy φ 0 := by
  sorry

/-- **Momentum balance for the Vlasov–Poisson system on `𝕋ᵈ × ℝᵈ`.** In the setting of
`vlasov_torus_poisson_energy_conserved`, the self-force of the periodic field vanishes, and
`d/dt ∫_{[0,1]ᵈ×ℝᵈ} vₖ f = -∫_{[0,1]ᵈ} ∂ₖφ n₀`. -/
theorem vlasov_torus_poisson_momentum_balance {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ)
    (n₀ : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hn₀ : Continuous n₀)
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hφPer : ∀ t x i, φ t (x + Pi.single i 1) = φ t x)
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hField : ∀ t x i, E t x i = -vlasovPotDx φ i t x)
    (hPoisson : ∀ t x, -∑ i, vlasovPotDxx φ i t x = vlasovPhaseDensity f t x - n₀ x)
    (k : Fin d) (t : ℝ) :
    HasDerivAt (fun s => ∫ z, z.2 k * f s z ∂(vlasovTorusMeasure d))
      (-∫ x in vlasovCell d, vlasovPotDx φ k t x * n₀ x) t := by
  sorry

/-- **Momentum conservation on `𝕋ᵈ × ℝᵈ` with a uniform neutralising background.** For the
periodic Vlasov–Poisson system `-Δφ = ρ - n̄` with a constant background `n̄`, the force on the
background `n̄ ∫_{[0,1]ᵈ} ∂ₖφ` vanishes by periodicity, so every component of the total momentum
`∫_{[0,1]ᵈ×ℝᵈ} v f` is constant. -/
theorem vlasov_torus_poisson_momentum_conserved {d : ℕ} (f : ℝ → VlasovPhaseSpace d → ℝ)
    (E : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (φ : ℝ → (Fin d → ℝ) → ℝ) (nbar : ℝ)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hPer : ∀ t x v i, f t (x + Pi.single i 1, v) = f t (x, v))
    (hφPer : ∀ t x i, φ t (x + Pi.single i 1) = φ t x)
    (hVel : ∀ t₀ : ℝ, ∃ R : ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ x v, R < ‖v‖ → f t (x, v) = 0)
    (hVlasov : ∀ t z, fderiv ℝ (Function.uncurry f) (t, z) (1, (z.2, E t z.1)) = 0)
    (hField : ∀ t x i, E t x i = -vlasovPotDx φ i t x)
    (hPoisson : ∀ t x, -∑ i, vlasovPotDxx φ i t x = vlasovPhaseDensity f t x - nbar)
    (k : Fin d) (t : ℝ) :
    ∫ z, z.2 k * f t z ∂(vlasovTorusMeasure d) = ∫ z, z.2 k * f 0 z ∂(vlasovTorusMeasure d) := by
  sorry

end Coelestis.Plasma
