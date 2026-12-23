import Mathlib

/-!
# Fick's second law on a slab: existence for square-integrable initial data (CE-06 extension)

Theory: Fick's second law `∂ₜc = D ∂ₓ²c` on the slab `0 ≤ x ≤ L`, with the faces held at
constant concentrations `c(t, 0) = c_left`, `c(t, L) = c_right` for `t > 0`, and an initial
profile `c_init` that is only square integrable. There is a classical solution for `t > 0`
that attains `c_init` in the `L²(0, L)` sense as `t → 0⁺`.

Setting and assumptions: one spatial dimension, one species. Slab thickness `L > 0` and
constant diffusivity `D > 0` are explicit hypotheses; the wall concentrations are arbitrary
reals. The initial profile satisfies `MemLp c_init 2 (volume.restrict (Ioc 0 L))`; no
continuity, no endpoint values and no compatibility with the wall concentrations are assumed
(for example a constant `c_init` different from the wall values, the classical desorption or
absorption problem, is allowed).

Version: the regularity notion is that of the vendored PDEAtlas theorem. On `t > 0` the
solution `c` is jointly continuous, differentiable in `x` twice and in `t` once at every point,
`c_x`, `c_xx`, `c_t` are jointly continuous, and `c_t = D c_xx` holds at every `x` (the formula
extends to all real `x`; the physical slab is `[0, L]`). The face values hold for every
`t > 0`. The initial condition holds only as `∫₀ᴸ (c(t, x) - c_init(x))² dx → 0` as
`t → 0⁺`; no pointwise value at `t = 0` is claimed.

Proof sketch: subtract the steady linear profile `c_left + (c_right - c_left) x / L` (CE-06.5)
and rescale `y = x / L`. The data `g(y) = c_init(L y) - (c_left + (c_right - c_left) y)` lie in
`L²(0, 1)`. The vendored theorem `HeatEquation.exists_classical_intervalHeatSolution_of_memLp`
(`PDE.Parabolic.Heat.Spectral.L2Cauchy`) gives a classical solution `u` of `u_s = u_yy` with
zero ends and an `L²` trajectory tending to `g`. Then
`c(t, x) = c_left + (c_right - c_left) x / L + u(D t / L², x / L)`. The `L²` norm square is the
integral of the square (upstream `MeasureTheory.Lp.norm_sq_eq_integral_sq`), and `x = L y`
turns the unit-interval `L²` error into the slab one.

Not covered: uniqueness (no upstream result; DD-27 proves it only for `C²` compatible data and
solutions continuous up to `t = 0`), pointwise or uniform attainment of the initial data,
time-dependent face values, flux (Neumann) faces, concentration-dependent `D`, sources.

Catalogue id: CE-28 (derived entry depending on CE-06). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open MeasureTheory Set Filter
open scoped Topology NNReal

/-- **Existence for `L²` initial data.** On the slab `[0, L]` with `L > 0`, constant
diffusivity `D > 0`, constant face concentrations `cLeft`, `cRight` and a square-integrable
initial profile `cInit`, Fick's second law `c_t = D c_xx` has a solution that is classical for
`t > 0` (jointly continuous with jointly continuous `c_x`, `c_xx`, `c_t`), takes the face values
for every `t > 0`, and tends to `cInit` in `L²(0, L)` as `t → 0⁺`. -/
theorem fick_slab_exists_of_memLp {L D : ℝ} (hL : 0 < L) (hD : 0 < D) (cLeft cRight : ℝ)
    (cInit : ℝ → ℝ) (hInit : MemLp cInit 2 (volume.restrict (Ioc 0 L))) :
    ∃ c : ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ => c p.1 p.2) {p | 0 < p.1} ∧
      (∀ t, 0 < t → ∀ x, DifferentiableAt ℝ (c t) x ∧ DifferentiableAt ℝ (deriv (c t)) x ∧
        DifferentiableAt ℝ (fun s => c s x) t) ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (c p.1) p.2) {p | 0 < p.1} ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (c p.1)) p.2) {p | 0 < p.1} ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun s => c s p.2) p.1) {p | 0 < p.1} ∧
      (∀ t, 0 < t → ∀ x, deriv (fun s => c s x) t = D * deriv (deriv (c t)) x) ∧
      (∀ t, 0 < t → c t 0 = cLeft ∧ c t L = cRight) ∧
      Tendsto (fun t => ∫ x in (0 : ℝ)..L, (c t x - cInit x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  sorry

end Coelestis.ChemicalEngineering
