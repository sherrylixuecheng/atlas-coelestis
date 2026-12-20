import Mathlib

/-!
# Uniqueness for the planar Poisson–Boltzmann equation (EC-08 extension)

**Theory.** For a planar symmetric `z:z` electrolyte the dimensionless potential
`ψ = z e φ / (k_B T)` obeys the Poisson–Boltzmann (Gouy–Chapman) equation `ψ'' = κ² sinh ψ`,
with `κ` the inverse Debye length. The boundary-value problem has at most one solution: on a slab
`[0, L]` with prescribed potentials at both walls, and on the half-line `[0, ∞)` with a prescribed
wall potential and a bulk where potential and field vanish.

**Setting.** Real functions `ψ` and `dψ` on `ℝ`; the equation is written as two first-order
derivative statements, `ψ' = dψ` and `dψ' = κ² sinh ψ`, required at every point of the closed
domain (`HasDerivAt`, two-sided, also at `x = 0` and `x = L`). No `C²` regularity beyond these
derivatives is assumed, and the sign of `κ` is irrelevant (only `κ² ≥ 0` enters), so `κ` is an
arbitrary real parameter.

**Assumptions** (explicit hypotheses):
* slab: both solutions satisfy the equation on `Icc 0 L` and agree at `0` and at `L`;
* half-line: both satisfy the equation on `Ici 0`, agree at `0`, and `ψᵢ → 0`, `dψᵢ → 0` as
  `x → ∞` (zero bulk potential and vanishing field far from the wall).

**Results.**
* `planarPB_unique_interval`: two slab solutions with equal boundary values coincide on `[0, L]`.
* `planarPB_unique_halfLine`: two half-line solutions with equal wall potential and decay
  coincide on `[0, ∞)`.

**Proof sketch.** Put `w = ψ₁ - ψ₂`. Since `sinh` is increasing,
`w w'' = κ² w (sinh ψ₁ - sinh ψ₂) ≥ 0`, so `F = w w'` has `F' = w'² + w w'' ≥ 0` and is monotone.
On the slab `F(L) = 0`; on the half-line `F → 0` at infinity. Either way `F ≤ 0`, so `w²`
(derivative `2F`) is antitone; it vanishes at `0` and is nonnegative, hence `w = 0`.

**Not covered.** Existence of solutions (an explicit half-line profile is EC-24), Neumann
(surface-charge) or Robin boundary data, asymmetric electrolytes, curved (cylindrical or
spherical) geometries, the half-line problem without the field-decay hypothesis, and the
three-dimensional nonlinear PB equation.

Catalogue: extension of EC-08 (uniqueness under boundary data). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

/-- Uniqueness on a slab: two solutions of `ψ'' = κ² sinh ψ` on `[0, L]` with the same wall
potentials at `0` and at `L` coincide on `[0, L]`. -/
theorem planarPB_unique_interval (κ L : ℝ) (ψ₁ ψ₂ dψ₁ dψ₂ : ℝ → ℝ)
    (hψ₁ : ∀ x ∈ Set.Icc 0 L, HasDerivAt ψ₁ (dψ₁ x) x)
    (hψ₂ : ∀ x ∈ Set.Icc 0 L, HasDerivAt ψ₂ (dψ₂ x) x)
    (hPB₁ : ∀ x ∈ Set.Icc 0 L, HasDerivAt dψ₁ (κ ^ 2 * Real.sinh (ψ₁ x)) x)
    (hPB₂ : ∀ x ∈ Set.Icc 0 L, HasDerivAt dψ₂ (κ ^ 2 * Real.sinh (ψ₂ x)) x)
    (hLeft : ψ₁ 0 = ψ₂ 0) (hRight : ψ₁ L = ψ₂ L) :
    ∀ x ∈ Set.Icc 0 L, ψ₁ x = ψ₂ x := by
  sorry

/-- Uniqueness on the half-line: two solutions of `ψ'' = κ² sinh ψ` on `[0, ∞)` with the same
wall potential and with potential and field tending to zero in the bulk coincide on `[0, ∞)`. -/
theorem planarPB_unique_halfLine (κ : ℝ) (ψ₁ ψ₂ dψ₁ dψ₂ : ℝ → ℝ)
    (hψ₁ : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt ψ₁ (dψ₁ x) x)
    (hψ₂ : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt ψ₂ (dψ₂ x) x)
    (hPB₁ : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt dψ₁ (κ ^ 2 * Real.sinh (ψ₁ x)) x)
    (hPB₂ : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt dψ₂ (κ ^ 2 * Real.sinh (ψ₂ x)) x)
    (hWall : ψ₁ 0 = ψ₂ 0)
    (hBulk₁ : Filter.Tendsto ψ₁ Filter.atTop (nhds 0))
    (hBulk₂ : Filter.Tendsto ψ₂ Filter.atTop (nhds 0))
    (hField₁ : Filter.Tendsto dψ₁ Filter.atTop (nhds 0))
    (hField₂ : Filter.Tendsto dψ₂ Filter.atTop (nhds 0)) :
    ∀ x ∈ Set.Ici (0 : ℝ), ψ₁ x = ψ₂ x := by
  sorry

end Coelestis.Electrochemistry
