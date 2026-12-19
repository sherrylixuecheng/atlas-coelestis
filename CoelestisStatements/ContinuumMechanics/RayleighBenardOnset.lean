import CoelestisStatements.ContinuumMechanics.RayleighBenard
import CoelestisStatements.ContinuumMechanics.RayleighBenardGrowth
import CoelestisStatements.ContinuumMechanics.RayleighBenardSineModes
import CoelestisStatements.ContinuumMechanics.RayleighBenardDynamicProfiles

/-!
# FL-20 · Rayleigh–Bénard onset for free-free plates: assembly

Setting: the linearized Boussinesq equations about the conduction state between
stress-free, isothermal plates at z = 0 and z = 1 (nondimensional), after
horizontal Fourier separation with wavenumber k and pressure elimination, in
the vertical normal-mode form of `RayleighBenardDynamicProfiles`. With
L = d²/dz² − k² acting on real and imaginary parts (`rayleighComplexVertical`),
a normal mode with complex growth rate σ is a pair of complex profiles (w, θ) with

  Pr L²w − σ Lw = Pr Ra k² θ,   σ θ − Lθ = w,

w = θ = Lw = 0 at both plates, w not identically zero on [0, 1], and the real
and imaginary parts of w, θ and Lw of class C². `RayleighBenardNondecayingMode`
bundles exactly these hypotheses of `rayleigh_benard_nondamped_vertical_profile`
together with Re σ ≥ 0.

What this module proves:
* `rayleigh_benard_growing_sine_mode`: the σ ≠ 0 analogue of
  `rayleigh_benard_sine_mode_iff`. For q = k² + π² and a real σ ≥ 0 with
  (σ + q)(σ + Pr q) q = Pr Ra k², the profiles w = sin(πz),
  θ = sin(πz)/(σ + q) form a nondecaying normal mode.
* `rayleigh_benard_onset` (headline): for Pr > 0,
  a nondecaying normal mode exists for some wavenumber k > 0 iff
  Ra ≥ 27π⁴/4; every nondecaying normal mode has Im σ = 0 (exchange of
  stabilities); for Ra ≥ 27π⁴/4 such a mode exists at k_c = π/√2 with a real
  growth rate σ ≥ 0; and the stationary neutral curve (k² + n²π²)³/k² is
  bounded below by 27π⁴/4 for every k > 0 and n ≥ 1, with equality at
  k = k_c, n = 1.

Assumptions: Pr > 0 is an explicit hypothesis (it is a hypothesis of the
FL-20 drafts). Modes are the C² normal modes described above; no other
smoothness class is considered.

Proof sketch: necessity is `rayleigh_benard_nondamped_vertical_profile`
(sine completeness and projection to the characteristic polynomial, then
FL-46.1 and the FL-40 lower bound). Sufficiency takes k = k_c, where
q³/k² = 27π⁴/4 (FL-40.3); FL-46.2 gives a real root σ ≥ 0 of the
characteristic equation, and the realization lemma turns it into a mode.
The realization lemma computes L sin(πz) = −q sin(πz) and checks the two
equations, the plate conditions and the regularity directly.

Not covered: the initial-value problem (growth of arbitrary perturbations, as
opposed to normal modes); rigid (no-slip) plates; nonlinear stability of the
conduction state below onset. Catalogue id: FL-20.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- A nondecaying vertical normal mode of the separated free-free problem: Re σ ≥ 0
and exactly the hypotheses of `rayleigh_benard_nondamped_vertical_profile`. -/
def RayleighBenardNondecayingMode (k Pr Ra : ℝ) (σ : ℂ) (w θ : ℝ → ℂ) : Prop :=
  0 ≤ σ.re ∧
  ContDiff ℝ 2 (fun z => (w z).re) ∧ ContDiff ℝ 2 (fun z => (w z).im) ∧
  ContDiff ℝ 2 (fun z => (θ z).re) ∧ ContDiff ℝ 2 (fun z => (θ z).im) ∧
  ContDiff ℝ 2 (fun z => (rayleighComplexVertical k w z).re) ∧
  ContDiff ℝ 2 (fun z => (rayleighComplexVertical k w z).im) ∧
  w 0 = 0 ∧ w 1 = 0 ∧ θ 0 = 0 ∧ θ 1 = 0 ∧
  rayleighComplexVertical k w 0 = 0 ∧ rayleighComplexVertical k w 1 = 0 ∧
  (∃ z ∈ Set.Icc (0 : ℝ) 1, w z ≠ 0) ∧
  (∀ z, (Pr : ℂ) * rayleighComplexVertical k (rayleighComplexVertical k w) z -
      σ * rayleighComplexVertical k w z = ((Pr * Ra * k ^ 2 : ℝ) : ℂ) * θ z) ∧
  (∀ z, σ * θ z - rayleighComplexVertical k θ z = w z)

/-- Growing-mode realization (the σ ≠ 0 analogue of `rayleigh_benard_sine_mode_iff`):
a real root σ ≥ 0 of (σ + q)(σ + Pr q) q = Pr Ra k² with q = k² + π² is the growth rate
of the normal mode w = sin(πz), θ = sin(πz)/(σ + q). -/
theorem rayleigh_benard_growing_sine_mode (k Pr Ra σ : ℝ) (hσ : 0 ≤ σ)
    (hdisp : (σ + (k ^ 2 + Real.pi ^ 2)) * (σ + Pr * (k ^ 2 + Real.pi ^ 2)) *
      (k ^ 2 + Real.pi ^ 2) = Pr * Ra * k ^ 2) :
    RayleighBenardNondecayingMode k Pr Ra (σ : ℂ)
      (fun z => (rayleighBenardSine 1 1 z : ℂ))
      (fun z => (rayleighBenardSine 1 (1 / (σ + (k ^ 2 + Real.pi ^ 2))) z : ℂ)) := by
  sorry

/-- FL-20 headline. For Pr > 0: a nondecaying normal mode exists for some horizontal
wavenumber iff Ra ≥ 27π⁴/4; every nondecaying mode is non-oscillatory; above
threshold a mode with real growth rate σ ≥ 0 exists at k_c = π/√2; and 27π⁴/4 is the
minimum of the stationary neutral curve, attained at k_c in the fundamental mode. -/
theorem rayleigh_benard_onset (Pr Ra : ℝ) (hPr : 0 < Pr) :
    ((∃ k : ℝ, 0 < k ∧ ∃ (σ : ℂ) (w θ : ℝ → ℂ),
        RayleighBenardNondecayingMode k Pr Ra σ w θ) ↔ 27 * Real.pi ^ 4 / 4 ≤ Ra) ∧
    (∀ (k : ℝ) (σ : ℂ) (w θ : ℝ → ℂ), 0 < k →
        RayleighBenardNondecayingMode k Pr Ra σ w θ → σ.im = 0) ∧
    (27 * Real.pi ^ 4 / 4 ≤ Ra → ∃ σ : ℝ, 0 ≤ σ ∧ ∃ w θ : ℝ → ℂ,
        RayleighBenardNondecayingMode (Real.pi / Real.sqrt 2) Pr Ra (σ : ℂ) w θ) ∧
    ((∀ (k : ℝ) (n : ℕ), 0 < k → 1 ≤ n →
        27 * Real.pi ^ 4 / 4 ≤ (k ^ 2 + ((n : ℝ) * Real.pi) ^ 2) ^ 3 / k ^ 2) ∧
      ((Real.pi / Real.sqrt 2) ^ 2 + ((1 : ℝ) * Real.pi) ^ 2) ^ 3 /
        (Real.pi / Real.sqrt 2) ^ 2 = 27 * Real.pi ^ 4 / 4) := by
  sorry

end Coelestis.ContinuumMechanics
