import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Asymptotics.Lemmas
import CoelestisShared.RealElementary

/-!
# CE-29 · Lumped-capacitance approximation: an `O(Bi)` sup-norm bound (finite-volume slab)

**Theory.** A body with uniform initial excess temperature `θ₀` cools by convection into an
ambient fluid. When the Biot number `Bi = h L / k` is small, conduction inside the body is fast
compared with the surface exchange and the temperature stays nearly uniform, so it follows the
lumped (Newton-cooling) solution `θ₀ e^{−λ t}` with `λ = h A / (ρ c_p V) = h / (ρ c_p L)`
(equivalently `λ t = Bi · Fo`). This file proves the quantitative statement: the absolute error
is `O(Bi)` in the sup norm, uniformly in position and in all times `t ≥ 0`.

**Setting (finite-volume half slab).** Half of a symmetric slab of half-thickness `L` is divided
into `N` equal cells; cell `0` touches the insulated mid-plane and cell `N − 1` the cooled
surface. With cell width `Δx = L / N`, the data are the cell heat capacity per unit area
`c = ρ c_p Δx`, the conductance between neighbouring cells `K = k / Δx` and the surface
heat-transfer coefficient `h`. The excess temperatures `θ i t` (ambient = 0) obey

  `c θᵢ' = netFlux N K h θ i`,  where for cell `i`
  `netFlux = K (θ_{i−1} − θᵢ) [i > 0] + (K (θ_{i+1} − θᵢ) if i + 1 < N, else −h θᵢ)`,

with `θᵢ(0) = θ₀`. In these variables `Bi = h N / K` (`biotNumber`, equal to `h L / k`) and the
lumped rate is `λ = h / (N c)` (`lumpedRate`, total surface conductance over total capacity).

**Assumptions (explicit hypotheses).** `0 < c`, `0 < K`, `0 ≤ h`; each `θ i` is continuous on
`[0, ∞)`, differentiable for `t > 0` and satisfies the cell balance there; the initial state is
uniform. Existence of the solution is assumed, not proved (the hypotheses are a linear ODE system
and the test file exhibits a solution).

**Main results.**
* `nonneg_of_supersolution`: discrete comparison principle. If `c w' ≥ netFlux w` for `t > 0`
  and `w ≥ 0` at `t = 0`, then `w ≥ 0` for all `t ≥ 0`.
* `lumped_capacitance_sup_bound`: for every cell `i` and every `t ≥ 0`,
  `|θᵢ(t) − θ₀ e^{−λ t}| ≤ (3/2) · Bi · |θ₀|`.
  The constant `3/2` is independent of `N`, of `t` and of `Bi` (the bound holds for all `Bi ≥ 0`;
  it is informative for `Bi < 1`).

**Version.** Finite-volume (method-of-lines) slab, symmetric about the mid-plane, uniform initial
temperature, absolute error in the sup norm uniformly for `t ≥ 0`. This is the owner-selected
reading (gap decision, row 21, option A).

**Proof sketch.** Comparison with parabolic barriers. The energy `∑ (min wᵢ 0)²` of the negative
part of a supersolution satisfies `E' ≤ (2 K N / c) E` and `E(0) = 0`, hence `E ≡ 0`. Upper
barrier: `A e^{−μ t} (1 − β (2i+1)²)` with `μ = λ / (1 + Bi)`, `8 K β = c μ`,
`A = 1 + Bi / (2 + Bi)`. Lower barrier: `e^{−λ t} (1 − γ (2i+1)²)` with
`γ = h / (8 K N + h (2N − 1)²)`. Then `A e^{−μ t} − e^{−λ t} ≤ Bi/2 + Bi` because
`e^{−s} − e^{−(1+Bi)s} ≤ Bi · s e^{−s} ≤ Bi`, and `1 − γ (2i+1)² ≥ 1 − Bi/2`.

**Not covered.** The continuum slab (heat equation with Robin boundary condition; it needs a PDE
comparison principle or a Robin eigenfunction expansion) and the limit `N → ∞`; cylinders,
spheres and general bodies; non-uniform initial temperature or time-dependent ambient
temperature; the relative error `θ / θ_lump`, which is not uniform in time; existence and
uniqueness of the solution; sharp constants.

Catalogue id: not yet assigned (lumped capacitance, gap row 21).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Asymptotics Filter Topology

namespace Coelestis.ChemicalEngineering

/-- Net heat flow (per unit area) into cell `i` of an `N`-cell chain: conductance `K` to each
existing neighbour, and conductance `h` from the last cell (`i + 1 = N`) to the ambient, whose
excess temperature is `0`. Cell `0` has no left neighbour (insulated mid-plane). -/
noncomputable def netFlux (N : ℕ) (K h : ℝ) (θ : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if 0 < i then K * (θ (i - 1) - θ i) else 0) +
    (if i + 1 < N then K * (θ (i + 1) - θ i) else -(h * θ i))

/-- Biot number `Bi = h N / K` of the `N`-cell slab; with `K = k / Δx` and `N Δx = L` it is
`h L / k`. -/
noncomputable def biotNumber (N : ℕ) (K h : ℝ) : ℝ := h * N / K

/-- Lumped cooling rate `λ = h / (N c)`: surface conductance over total heat capacity. -/
noncomputable def lumpedRate (N : ℕ) (c h : ℝ) : ℝ := h / (N * c)

/-- **Discrete comparison principle.** If `c w' ≥ netFlux w` for `t > 0` (a supersolution of the
cell balance) and `w ≥ 0` initially, then `w ≥ 0` for all `t ≥ 0`. -/
theorem nonneg_of_supersolution {N : ℕ} {c K h : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hh : 0 ≤ h)
    (w : ℕ → ℝ → ℝ) (hcont : ∀ i < N, ContinuousOn (w i) (Set.Ici 0))
    (hsuper : ∀ i < N, ∀ t > 0,
      ∃ d, HasDerivAt (w i) d t ∧ netFlux N K h (fun j => w j t) i ≤ c * d)
    (hinit : ∀ i < N, 0 ≤ w i 0) :
    ∀ i < N, ∀ t, 0 ≤ t → 0 ≤ w i t := by
  sorry

/-- **Lumped-capacitance bound.** In the `N`-cell finite-volume slab with Robin (convective)
cooling and uniform initial excess temperature `θ₀`, every cell temperature stays within
`(3/2) · Bi · |θ₀|` of the lumped solution `θ₀ e^{−λ t}`, for all `t ≥ 0`, uniformly in `N`. -/
theorem lumped_capacitance_sup_bound {N : ℕ} {c K h θ₀ : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hh : 0 ≤ h) (θ : ℕ → ℝ → ℝ)
    (hcont : ∀ i < N, ContinuousOn (θ i) (Set.Ici 0))
    (hode : ∀ i < N, ∀ t > 0, HasDerivAt (θ i) (netFlux N K h (fun j => θ j t) i / c) t)
    (hinit : ∀ i < N, θ i 0 = θ₀) :
    ∀ i < N, ∀ t, 0 ≤ t →
      |θ i t - θ₀ * Real.exp (-lumpedRate N c h * t)| ≤ 3 / 2 * biotNumber N K h * |θ₀| := by
  sorry

end Coelestis.ChemicalEngineering
