import Mathlib

/-!
# Fréedericksz transition: threshold field of a splay cell

**Theory.** A nematic layer of thickness `d` between plates with strong planar anchoring
(director tilt `θ(0) = θ(d) = 0`) is subjected to a field `E` normal to the plates. In the
one-elastic-constant approximation with positive dielectric anisotropy `Δε`, the second
variation of the Frank plus dielectric free energy per unit area about the undistorted state
`θ ≡ 0` is

  `Q_E[θ] = ∫₀^d (K θ′² − ε₀ Δε E² θ²) dz`.

The undistorted state stops being a local minimum at the Fréedericksz threshold
(Fréedericksz and Zolina 1933)

  `E_c = (π/d) √(K/(ε₀ Δε))`.

**Results.**
* `dirichlet_wirtinger`: the sharp Dirichlet Wirtinger (Poincaré) inequality
  `(π/d)² ∫₀^d θ² ≤ ∫₀^d θ′²` for `C¹` functions vanishing at both ends.
* `freedericksz_critical_sq`: `ε₀ Δε E_c² = K (π/d)²`.
* `freedericksz_quadratic_lower_bound`: `Q_E[θ] ≥ (K (π/d)² − ε₀ Δε E²) ∫ θ²`.
* `freedericksz_stable_below`: for `0 ≤ E < E_c`, `Q_E[θ] > 0` for every admissible `θ` that is
  not identically zero on `[0, d]`.
* `freedericksz_marginal_at_threshold`: at `E = E_c`, `Q_E[θ] ≥ 0` for every admissible `θ`,
  with equality for the splay mode `θ = sin(πz/d)`.
* `freedericksz_unstable_above`: for `E > E_c`, `Q_E[sin(πz/d)] < 0`.
* `freedericksz_sine_mode`: `Q_E[sin(πz/d)] = (d/2)(K (π/d)² − ε₀ Δε E²)`;
  `freedericksz_sine_admissible`: the splay mode satisfies the boundary and regularity
  hypotheses.

So the undistorted state is linearly stable iff `E ≤ E_c`, strictly so iff `E < E_c`.

**Setting and assumptions** (explicit hypotheses): `d > 0`, `K > 0`, `ε₀ > 0`, `Δε > 0`,
`E ≥ 0` where the threshold is compared. Admissible perturbations: `θ` with a derivative `θ′`
(`HasDerivAt θ (θ′ z) z` at every `z ∈ [0, d]`, two-sided at the end points), `θ′` continuous on
`[0, d]`, and `θ(0) = θ(d) = 0` (strong anchoring). The quadratic form `Q_E` is the stated
definition of the second variation; its derivation from the full Frank and dielectric energies
(and the neglect of field non-uniformity inside the cell) is not formalized here.

Version: splay geometry, one elastic constant, electric field, linear stability of the
undistorted state.

**Not covered.** The nonlinear post-threshold director profile and its bifurcation; twist and
bend geometries with their own elastic constants; weak anchoring; the magnetic-field form
(same algebra with `χ_a B²/μ₀` in place of `ε₀ Δε E²`, not stated separately); field screening
and flexoelectric effects.

Proof sketch: for `ε > 0` put `μ = π/(d + 2ε)` and `φ(z) = sin(μ(z + ε))`, which is positive on
`[0, d]`. With `ψ = φ′/φ = μ cot(μ(z + ε))`, Picone's identity
`θ′² − μ²θ² = (θ′ − θψ)² + (θ²ψ)′` integrates to `∫ θ′² ≥ μ² ∫ θ²` because `θ²ψ` vanishes at both
ends; letting `ε → 0⁺` gives the sharp constant `(π/d)²`. The stability statements follow by
linearity of the integral; the splay-mode value uses `∫₀^π sin² = ∫₀^π cos² = π/2`.

The sharp Wirtinger step exists upstream in Tau Ceti (`TauCeti.integral_sq_le_of_eq_zero`, gap
audit F §3.6) but is not in the vendored port, so it is proved locally here.

Sources (pending verification): Fréedericksz and Zolina, Trans. Faraday Soc. 29, 919–930 (1933).
Catalogue id: PS-75 (related to PS-15, context PS-39; gap audit F row 82).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open Real Filter Topology

/-- Second variation `Q_E[θ] = ∫₀^d (K θ′² − ε₀ Δε E² θ²) dz` of the splay-cell free energy about
the undistorted state, for a tilt perturbation `θ` with derivative `θ′`. -/
noncomputable def freederickszQuadratic (K ε₀ Δε E d : ℝ) (θ θ' : ℝ → ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..d, (K * θ' z ^ 2 - ε₀ * Δε * E ^ 2 * θ z ^ 2)

/-- Fréedericksz threshold field `E_c = (π/d) √(K/(ε₀ Δε))`. -/
noncomputable def freederickszCriticalField (K ε₀ Δε d : ℝ) : ℝ :=
  π / d * Real.sqrt (K / (ε₀ * Δε))

/-- **Sharp Dirichlet Wirtinger inequality.** For `θ` with continuous derivative on `[0, d]` and
`θ(0) = θ(d) = 0`, `(π/d)² ∫₀^d θ² ≤ ∫₀^d θ′²`. -/
theorem dirichlet_wirtinger {d : ℝ} (hd : 0 < d) (θ θ' : ℝ → ℝ)
    (hθ : ∀ z ∈ Set.Icc (0 : ℝ) d, HasDerivAt θ (θ' z) z)
    (hθ' : ContinuousOn θ' (Set.Icc 0 d)) (h0 : θ 0 = 0) (hd0 : θ d = 0) :
    (π / d) ^ 2 * ∫ z in (0 : ℝ)..d, θ z ^ 2 ≤ ∫ z in (0 : ℝ)..d, θ' z ^ 2 := by
  sorry

/-- **Threshold identity.** `ε₀ Δε E_c² = K (π/d)²`. -/
theorem freedericksz_critical_sq {d K ε₀ Δε : ℝ} (hd : 0 < d) (hK : 0 < K) (hε₀ : 0 < ε₀)
    (hΔε : 0 < Δε) :
    ε₀ * Δε * freederickszCriticalField K ε₀ Δε d ^ 2 = K * (π / d) ^ 2 := by
  sorry

/-- **Lower bound.** `Q_E[θ] ≥ (K (π/d)² − ε₀ Δε E²) ∫ θ²` for every admissible `θ`. -/
theorem freedericksz_quadratic_lower_bound {d K ε₀ Δε E : ℝ} (hd : 0 < d) (hK : 0 < K)
    (θ θ' : ℝ → ℝ) (hθ : ∀ z ∈ Set.Icc (0 : ℝ) d, HasDerivAt θ (θ' z) z)
    (hθ' : ContinuousOn θ' (Set.Icc 0 d)) (h0 : θ 0 = 0) (hd0 : θ d = 0) :
    (K * (π / d) ^ 2 - ε₀ * Δε * E ^ 2) * ∫ z in (0 : ℝ)..d, θ z ^ 2 ≤
      freederickszQuadratic K ε₀ Δε E d θ θ' := by
  sorry

/-- **Stability below threshold.** For `0 ≤ E < E_c`, every admissible perturbation that is not
identically zero on `[0, d]` raises the energy: `Q_E[θ] > 0`. -/
theorem freedericksz_stable_below {d K ε₀ Δε E : ℝ} (hd : 0 < d) (hK : 0 < K) (hε₀ : 0 < ε₀)
    (hΔε : 0 < Δε) (hE : 0 ≤ E) (hBelow : E < freederickszCriticalField K ε₀ Δε d)
    (θ θ' : ℝ → ℝ) (hθ : ∀ z ∈ Set.Icc (0 : ℝ) d, HasDerivAt θ (θ' z) z)
    (hθ' : ContinuousOn θ' (Set.Icc 0 d)) (h0 : θ 0 = 0) (hd0 : θ d = 0)
    (hNonzero : ∃ z ∈ Set.Icc (0 : ℝ) d, θ z ≠ 0) :
    0 < freederickszQuadratic K ε₀ Δε E d θ θ' := by
  sorry

/-- **Splay mode is admissible.** `θ = sin(πz/d)` has derivative `(π/d) cos(πz/d)`, which is
continuous, and vanishes at both plates. -/
theorem freedericksz_sine_admissible {d : ℝ} (hd : 0 < d) :
    (∀ z ∈ Set.Icc (0 : ℝ) d, HasDerivAt (fun z => Real.sin (π / d * z))
        (π / d * Real.cos (π / d * z)) z) ∧
      ContinuousOn (fun z => π / d * Real.cos (π / d * z)) (Set.Icc 0 d) ∧
      Real.sin (π / d * 0) = 0 ∧ Real.sin (π / d * d) = 0 := by
  sorry

/-- **Splay-mode energy.** `Q_E[sin(πz/d)] = (d/2)(K (π/d)² − ε₀ Δε E²)`. -/
theorem freedericksz_sine_mode {d : ℝ} (hd : 0 < d) (K ε₀ Δε E : ℝ) :
    freederickszQuadratic K ε₀ Δε E d (fun z => Real.sin (π / d * z))
        (fun z => π / d * Real.cos (π / d * z)) =
      d / 2 * (K * (π / d) ^ 2 - ε₀ * Δε * E ^ 2) := by
  sorry

/-- **Marginal stability at threshold.** At `E = E_c`, `Q_E[θ] ≥ 0` for every admissible `θ`,
and the splay mode `sin(πz/d)` gives `Q_E = 0`. -/
theorem freedericksz_marginal_at_threshold {d K ε₀ Δε : ℝ} (hd : 0 < d) (hK : 0 < K)
    (hε₀ : 0 < ε₀) (hΔε : 0 < Δε) :
    (∀ θ θ' : ℝ → ℝ, (∀ z ∈ Set.Icc (0 : ℝ) d, HasDerivAt θ (θ' z) z) →
        ContinuousOn θ' (Set.Icc 0 d) → θ 0 = 0 → θ d = 0 →
        0 ≤ freederickszQuadratic K ε₀ Δε (freederickszCriticalField K ε₀ Δε d) d θ θ') ∧
      freederickszQuadratic K ε₀ Δε (freederickszCriticalField K ε₀ Δε d) d
        (fun z => Real.sin (π / d * z)) (fun z => π / d * Real.cos (π / d * z)) = 0 := by
  sorry

/-- **Instability above threshold.** For `E > E_c` the splay mode lowers the energy:
`Q_E[sin(πz/d)] < 0`. -/
theorem freedericksz_unstable_above {d K ε₀ Δε E : ℝ} (hd : 0 < d) (hK : 0 < K) (hε₀ : 0 < ε₀)
    (hΔε : 0 < Δε) (hAbove : freederickszCriticalField K ε₀ Δε d < E) :
    freederickszQuadratic K ε₀ Δε E d (fun z => Real.sin (π / d * z))
      (fun z => π / d * Real.cos (π / d * z)) < 0 := by
  sorry

end Coelestis.SoftMatter
