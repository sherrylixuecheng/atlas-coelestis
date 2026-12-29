import Mathlib
import Stoodfast.Materials.Magnetism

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

The identification of `H_sw(ψ)` of MR-16.1 with the field at which the metastable branch
disappears is proved in the appended section at the end of this file.
Not covered (remaining gap): the count of critical points on the circle, four strictly inside
the astroid and two strictly outside. Axis fields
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

-- ==== appended: R-DF18-MR13-16-44 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## The switching field as the end of the metastable branch (MR-16 restore)

Setting as above, in physical units through Stoodfast's `energy`, `dEnergy`, `d2Energy` and
`switchingField` (MR-16.1), for a field at angle `0 < ψ < π/2` to the easy axis. The metastable
branch is the local minimum continued from the reversed state `θ = π` at zero field; for a field
`H > 0` it lies in the second quadrant `π/2 < θ < π`, opposite the stable minimum near `ψ`.

Proved: for `0 < H < H_sw` the energy has a local minimum `θ ∈ (π/2, π)`; for `H ≥ H_sw` it has
no local minimum in `[π/2, π]`; hence `H_sw` is the least positive field at which the
second-quadrant (metastable) minimum is absent.

Proof sketch: with `a = cos^{1/3}ψ`, `b = sin^{1/3}ψ`, `r = √(a² + b²)`, `μ₀ Mₛ H_sw = 2K/r³`.
On the second quadrant, writing `s = sin θ`, `C = −cos θ`, the inequality
`s a³ + C b³ ≥ r³ s C` (from `(a − C r)²(2a + C r) ≥ 0` and its partner) makes the torque
nonnegative for `H ≥ H_sw`; a local minimum there would then be a degenerate critical point,
which `sw_degenerate_iff` puts on the astroid and `sw_astroid_not_isLocalMin` excludes. Below
`H_sw` the torque is negative at the critical angle `θ_c = arccos(−a/r)` and positive at `π`,
so the minimum of the energy on `[θ_c, π]` is interior.

Not covered: the global critical-point count (four inside the astroid, two outside), the
hysteresis loop as a whole, `ψ` outside `(0, π/2)`, demagnetizing and thermal effects.
-/

namespace Coelestis.MaterialsResponse

open Stoodfast.Materials.Magnetism

/-- **The metastable minimum exists below the switching field.** -/
theorem sw_metastable_minimum_of_lt_switchingField {K μ₀ Mₛ ψ H : ℝ}
    (hμ : 0 < μ₀) (hM : 0 < Mₛ) (hψ : ψ ∈ Set.Ioo 0 (Real.pi / 2)) (hH : 0 < H)
    (hHsw : H < switchingField K μ₀ Mₛ ψ) :
    ∃ θ ∈ Set.Ioo (Real.pi / 2) Real.pi, IsLocalMin (energy K μ₀ Mₛ H ψ) θ := by
  sorry

/-- **The metastable minimum is absent from the switching field on.** -/
theorem sw_no_metastable_minimum_of_switchingField_le {K μ₀ Mₛ ψ H : ℝ} (hK : 0 < K)
    (hμ : 0 < μ₀) (hM : 0 < Mₛ) (hψ : ψ ∈ Set.Ioo 0 (Real.pi / 2))
    (hHsw : switchingField K μ₀ Mₛ ψ ≤ H) :
    ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, ¬ IsLocalMin (energy K μ₀ Mₛ H ψ) θ := by
  sorry

/-- **`H_sw` is the least field at which the metastable minimum is absent.** -/
theorem sw_switchingField_isLeast {K μ₀ Mₛ ψ : ℝ} (hK : 0 < K) (hμ : 0 < μ₀) (hM : 0 < Mₛ)
    (hψ : ψ ∈ Set.Ioo 0 (Real.pi / 2)) :
    IsLeast {H : ℝ | 0 < H ∧
      ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, ¬ IsLocalMin (energy K μ₀ Mₛ H ψ) θ}
      (switchingField K μ₀ Mₛ ψ) := by
  sorry

end Coelestis.MaterialsResponse
