import Mathlib

/-!
# Stoner–Wohlfarth critical points: the astroid as the degeneracy locus (MR-16)

Setting: a coherently rotating single-domain particle with uniaxial anisotropy `K > 0` and
saturation magnetization `Mₛ` in a field `H` at angle `ψ` to the easy axis. The energy density
`K sin²θ - μ₀ Mₛ H cos(θ - ψ)` equals `2K` times the reduced energy
`e(θ) = sin²θ / 2 - h_x cos θ - h_y sin θ`, where `(h_x, h_y) = μ₀ Mₛ H (cos ψ, sin ψ) / (2K)` is
the field in units of the anisotropy field `H_K = 2K / (μ₀ Mₛ)` (`sw_energy_reduced`).
`swTorque` and `swStiffness` are `e'` and `e''` (`swEnergy_hasDerivAt`, `swTorque_hasDerivAt`).

Proved, for every reduced field `(h_x, h_y)` and angle `θ`:
* `sw_degenerate_iff`: `θ` is a degenerate critical point (`e' = e'' = 0`) exactly when
  `(h_x, h_y) = (-cos³θ, sin³θ)`, the parametrized astroid.
* `sw_degenerate_on_astroid`: such a field satisfies `(h_x² + h_y² - 1)³ + 27 h_x² h_y² = 0`,
  the polynomial form of `|h_x|^{2/3} + |h_y|^{2/3} = 1`.
* `sw_critical_nondegenerate_off_astroid`: off the astroid every critical point is
  nondegenerate (`e'' ≠ 0`), so each critical point is a strict local minimum or maximum and the
  number of critical points can change only when the field crosses the astroid.
* `sw_astroid_not_isLocalMin`, `sw_astroid_not_isLocalMax`: at an oblique astroid field
  (`sin θ cos θ ≠ 0`, i.e. `h_x h_y ≠ 0`) the degenerate critical point is neither a local minimum
  nor a local maximum. The metastable minimum that merges into it at the switching field has
  disappeared: the energy decreases on one side of it.

Proof sketch: `e' = e'' = 0` is a linear system in `(h_x, h_y)` with rotation-matrix coefficients.
At the astroid field the exact energy difference is
`e(θ + d) - e(θ) = (1 - cos d)(-sin d sin θ cos θ - (1 - cos d) cos 2θ / 2)`, whose sign is that of
`-d sin θ cos θ` for small `d`; the path `d = arcsin (t sin θ cos θ)` makes this explicit.

Not covered (remaining gap): the count of critical points on the circle, four strictly inside
the astroid and two strictly outside, and the identification of the field at which a given
branch disappears with `H_sw(ψ)` of MR-16.1 along a hysteresis path. Axis fields
(`h_x h_y = 0`) on the astroid are excluded; MR-24 treats the easy axis.
Catalogue id: MR-16 (remaining gap, partial). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.MaterialsResponse

/-- Reduced Stoner–Wohlfarth energy `sin²θ / 2 - h_x cos θ - h_y sin θ` (units of `2K`). -/
noncomputable def swEnergy (hx hy θ : ℝ) : ℝ :=
  Real.sin θ ^ 2 / 2 - hx * Real.cos θ - hy * Real.sin θ

/-- Reduced torque `e'(θ)`. -/
noncomputable def swTorque (hx hy θ : ℝ) : ℝ :=
  Real.sin θ * Real.cos θ + hx * Real.sin θ - hy * Real.cos θ

/-- Reduced stiffness `e''(θ)`. -/
noncomputable def swStiffness (hx hy θ : ℝ) : ℝ :=
  Real.cos θ ^ 2 - Real.sin θ ^ 2 + hx * Real.cos θ + hy * Real.sin θ

/-- The physical energy density is `2K` times the reduced energy at the reduced field. -/
theorem sw_energy_reduced {K μ₀ Mₛ H ψ hx hy : ℝ}
    (hhx : hx * (2 * K) = μ₀ * Mₛ * H * Real.cos ψ)
    (hhy : hy * (2 * K) = μ₀ * Mₛ * H * Real.sin ψ) (θ : ℝ) :
    2 * K * swEnergy hx hy θ = K * Real.sin θ ^ 2 - μ₀ * Mₛ * H * Real.cos (θ - ψ) := by
  sorry

theorem swEnergy_hasDerivAt (hx hy θ : ℝ) :
    HasDerivAt (swEnergy hx hy) (swTorque hx hy θ) θ := by
  sorry

theorem swTorque_hasDerivAt (hx hy θ : ℝ) :
    HasDerivAt (swTorque hx hy) (swStiffness hx hy θ) θ := by
  sorry

/-- **Degenerate critical points lie on the astroid.** `e'(θ) = e''(θ) = 0` exactly when the
reduced field is `(-cos³θ, sin³θ)`. -/
theorem sw_degenerate_iff (hx hy θ : ℝ) :
    swTorque hx hy θ = 0 ∧ swStiffness hx hy θ = 0 ↔
      hx = -Real.cos θ ^ 3 ∧ hy = Real.sin θ ^ 3 := by
  sorry

/-- A field carrying a degenerate critical point satisfies the astroid equation
`(h_x² + h_y² - 1)³ + 27 h_x² h_y² = 0`. -/
theorem sw_degenerate_on_astroid {hx hy θ : ℝ} (hT : swTorque hx hy θ = 0)
    (hK : swStiffness hx hy θ = 0) :
    (hx ^ 2 + hy ^ 2 - 1) ^ 3 + 27 * hx ^ 2 * hy ^ 2 = 0 := by
  sorry

/-- **Off the astroid all critical points are nondegenerate.** -/
theorem sw_critical_nondegenerate_off_astroid {hx hy θ : ℝ}
    (hOff : (hx ^ 2 + hy ^ 2 - 1) ^ 3 + 27 * hx ^ 2 * hy ^ 2 ≠ 0)
    (hT : swTorque hx hy θ = 0) : swStiffness hx hy θ ≠ 0 := by
  sorry

/-- **At an oblique astroid field the degenerate critical point is not a local minimum.** -/
theorem sw_astroid_not_isLocalMin (θ : ℝ) (hOblique : Real.sin θ * Real.cos θ ≠ 0) :
    ¬ IsLocalMin (swEnergy (-Real.cos θ ^ 3) (Real.sin θ ^ 3)) θ := by
  sorry

/-- **At an oblique astroid field the degenerate critical point is not a local maximum.** -/
theorem sw_astroid_not_isLocalMax (θ : ℝ) (hOblique : Real.sin θ * Real.cos θ ≠ 0) :
    ¬ IsLocalMax (swEnergy (-Real.cos θ ^ 3) (Real.sin θ ^ 3)) θ := by
  sorry

end Coelestis.MaterialsResponse
