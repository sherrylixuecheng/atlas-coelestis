import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# MK-09 · Curvature-driven interface motion: a shrinking circular or spherical grain (statement)

**Theory.** Mullins (1956): an idealized grain boundary with isotropic energy `γ > 0` and
mobility `M > 0` moves along its normal, towards its centre of curvature, with speed
`v = M γ κ`, where `κ` is the curvature (the driving pressure is the capillary pressure `γ κ`).
The law is a model input here (`interfaceVelocity M γ κ`), not derived.

**Setting.** A round grain, i.e. a circle (`k = 1`) or a sphere (`k = 2`) of radius `R(t) > 0`
isolated in a matrix; more generally a round `k`-sphere in `ℝ^(k+1)`. Its curvature, taken as the
*sum* of the `k` principal curvatures, is `κ = k / R` (`roundCurvature k R`): `κ = 1/R` for a
circle, `κ = 2/R` for a sphere. (With the convention "mean curvature = average of principal
curvatures" the sphere law reads `v = 2 M γ H`, the same equation.) The interface moves inwards,
so `dR/dt = −M γ k / R`, with `R(0) = R₀ > 0`.

**Statements.**
1. *Explicit solution* (MK-09.1–MK-09.5): `R(t) = √(R₀² − 2 k M γ t)` (`shrinkingRadius`) has
   `R(0) = R₀`, is positive and solves the law for every `t` before the vanishing time
   `t_v = R₀² / (2 k M γ)` (`vanishingTime`), and `R(t_v) = 0`, `R(t) → 0` as `t → t_v⁻`.
2. *Law and uniqueness* (MK-09.6, MK-09.7): any `R` continuous on `[0, T]`, positive and solving
   the law on `(0, T)`, with `R(0) = R₀`, satisfies `R(t)² = R₀² − 2 k M γ t` on `[0, T]`; if it is
   positive on `[0, T]` it equals `shrinkingRadius` there.
3. *Finite lifetime* (MK-09.8): a solution positive on `[0, T]` has `T < t_v`; no grain survives
   up to `t_v`.
4. *Circle* (MK-09.9–MK-09.11): `R² = R₀² − 2 M γ t`, `t_v = R₀² / (2 M γ)`, and the area decreases
   linearly, `π R(t)² = π R₀² − 2 π M γ t` (the `n = 0` case of the von Neumann–Mullins rate).
5. *Sphere* (MK-09.12, MK-09.13): `R² = R₀² − 4 M γ t`, `t_v = R₀² / (4 M γ)`.

**Proof sketch.** Chain rule for `√`. The law `R² − R₀² = −2kMγ t` is the parabolic law of MK-07
(`grain_radius_sq_linear`) with the geometric constant `α = −k` (a pressure that shrinks the grain);
it is proved there by the mean value theorem applied to `R(t)² + 2kMγ t`, with no
Picard–Lindelöf argument.

**Not covered.** Derivation of `v = M γ κ` from boundary energy and the curvature of a circle or
sphere from differential geometry (both are inputs, via the definitions); non-round shapes
(curve-shortening flow, Gage–Hamilton–Grayson); anisotropic `γ` or `M`; triple junctions
(MK-08); the solution past the vanishing time; solute drag and pinning.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Microstructure/CurvatureDrivenMotion.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id MK-09
(propositions MK-09.1 to MK-09.13).
-/

namespace Coelestis.Microstructure

open Real Set Filter Topology

/-- Mullins' curvature-driven motion law: normal speed `v = M γ κ` of an interface with mobility
`M`, energy `γ` and curvature `κ` (model input). -/
def interfaceVelocity (M γ κ : ℝ) : ℝ := M * γ * κ
/-- Curvature (sum of the `k` principal curvatures) of a round `k`-sphere of radius `R`:
`k / R`; `1/R` for a circle, `2/R` for a sphere. -/
noncomputable def roundCurvature (k : ℕ) (R : ℝ) : ℝ := k / R
/-- The shrinking radius `R(t) = √(R₀² − 2 k M γ t)` of a round grain. -/
noncomputable def shrinkingRadius (k : ℕ) (M γ R₀ t : ℝ) : ℝ :=
  Real.sqrt (R₀ ^ 2 - 2 * k * M * γ * t)
/-- The vanishing time `t_v = R₀² / (2 k M γ)` of a round grain. -/
noncomputable def vanishingTime (k : ℕ) (M γ R₀ : ℝ) : ℝ := R₀ ^ 2 / (2 * k * M * γ)

/-- **Initial value (MK-09.1).** `R(0) = R₀` for `R₀ > 0`. -/
theorem shrinkingRadius_zero {R₀ : ℝ} (k : ℕ) (M γ : ℝ) (hR₀ : 0 < R₀) :
    shrinkingRadius k M γ R₀ 0 = R₀ := by
  sorry

/-- **Positivity (MK-09.2).** The radius is positive before the vanishing time. -/
theorem shrinkingRadius_pos {k : ℕ} {M γ R₀ t : ℝ} (hk : 0 < k) (hM : 0 < M) (hγ : 0 < γ)
    (ht : t < vanishingTime k M γ R₀) : 0 < shrinkingRadius k M γ R₀ t := by
  sorry

/-- **Existence (MK-09.3).** Before the vanishing time the explicit radius solves the
curvature-driven law `dR/dt = −M γ κ` with `κ = k / R`. -/
theorem shrinkingRadius_hasDerivAt {k : ℕ} {M γ R₀ t : ℝ} (hk : 0 < k) (hM : 0 < M)
    (hγ : 0 < γ) (ht : t < vanishingTime k M γ R₀) :
    HasDerivAt (shrinkingRadius k M γ R₀)
      (-interfaceVelocity M γ (roundCurvature k (shrinkingRadius k M γ R₀ t))) t := by
  sorry

/-- **Extinction (MK-09.4).** The radius is zero at the vanishing time. -/
theorem shrinkingRadius_vanishingTime {k : ℕ} {M γ : ℝ} (R₀ : ℝ) (hk : 0 < k) (hM : 0 < M)
    (hγ : 0 < γ) : shrinkingRadius k M γ R₀ (vanishingTime k M γ R₀) = 0 := by
  sorry

/-- **Extinction is continuous (MK-09.5).** `R(t) → 0` as `t → t_v⁻`. -/
theorem shrinkingRadius_tendsto_zero {k : ℕ} {M γ : ℝ} (R₀ : ℝ) (hk : 0 < k) (hM : 0 < M)
    (hγ : 0 < γ) :
    Tendsto (shrinkingRadius k M γ R₀) (𝓝[<] vanishingTime k M γ R₀) (𝓝 0) := by
  sorry

/-- **Shrinkage law (MK-09.6).** Any solution of `dR/dt = −M γ k / R` on `(0, T)`, positive there,
continuous on `[0, T]` with `R(0) = R₀`, satisfies `R(t)² − R₀² = −2 k M γ t` on `[0, T]`. -/
theorem radius_sq_linear {k : ℕ} {M γ R₀ T : ℝ} (R : ℝ → ℝ)
    (hcont : ContinuousOn R (Icc 0 T))
    (hpos : ∀ t ∈ Ioo 0 T, 0 < R t)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt R (-interfaceVelocity M γ (roundCurvature k (R t))) t)
    (hinit : R 0 = R₀) :
    ∀ t ∈ Icc 0 T, R t ^ 2 - R₀ ^ 2 = -(2 * k * M * γ * t) := by
  sorry

/-- **Uniqueness (MK-09.7).** A solution that is positive on `[0, T]` equals the explicit
shrinking radius there. -/
theorem radius_eq_shrinkingRadius {k : ℕ} {M γ R₀ T : ℝ} (R : ℝ → ℝ)
    (hcont : ContinuousOn R (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, 0 < R t)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt R (-interfaceVelocity M γ (roundCurvature k (R t))) t)
    (hinit : R 0 = R₀) :
    ∀ t ∈ Icc 0 T, R t = shrinkingRadius k M γ R₀ t := by
  sorry

/-- **Finite lifetime (MK-09.8).** If a solution stays positive on `[0, T]`, then `T` is before the
vanishing time `R₀² / (2 k M γ)`. -/
theorem lifetime_lt_vanishingTime {k : ℕ} {M γ R₀ T : ℝ} (hk : 0 < k) (hM : 0 < M) (hγ : 0 < γ)
    (R : ℝ → ℝ) (hT : 0 ≤ T)
    (hcont : ContinuousOn R (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, 0 < R t)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt R (-interfaceVelocity M γ (roundCurvature k (R t))) t)
    (hinit : R 0 = R₀) :
    T < vanishingTime k M γ R₀ := by
  sorry

/-- **Circle (MK-09.9).** For a circular grain (`κ = 1/R`): `R(t)² = R₀² − 2 M γ t`. -/
theorem circle_radius_sq {M γ R₀ T : ℝ} (R : ℝ → ℝ)
    (hcont : ContinuousOn R (Icc 0 T))
    (hpos : ∀ t ∈ Ioo 0 T, 0 < R t)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt R (-interfaceVelocity M γ (1 / R t)) t)
    (hinit : R 0 = R₀) :
    ∀ t ∈ Icc 0 T, R t ^ 2 = R₀ ^ 2 - 2 * M * γ * t := by
  sorry

/-- **Circle vanishing time (MK-09.10).** `t_v = R₀² / (2 M γ)`. -/
theorem circle_vanishingTime (M γ R₀ : ℝ) : vanishingTime 1 M γ R₀ = R₀ ^ 2 / (2 * M * γ) := by
  sorry

/-- **Circle area (MK-09.11).** The area of a circular grain decreases linearly:
`π R(t)² = π R₀² − 2 π M γ t`. -/
theorem circle_area_linear {M γ R₀ T : ℝ} (R : ℝ → ℝ)
    (hcont : ContinuousOn R (Icc 0 T))
    (hpos : ∀ t ∈ Ioo 0 T, 0 < R t)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt R (-interfaceVelocity M γ (1 / R t)) t)
    (hinit : R 0 = R₀) :
    ∀ t ∈ Icc 0 T, π * R t ^ 2 = π * R₀ ^ 2 - 2 * π * M * γ * t := by
  sorry

/-- **Sphere (MK-09.12).** For a spherical grain (`κ = 2/R`): `R(t)² = R₀² − 4 M γ t`. -/
theorem sphere_radius_sq {M γ R₀ T : ℝ} (R : ℝ → ℝ)
    (hcont : ContinuousOn R (Icc 0 T))
    (hpos : ∀ t ∈ Ioo 0 T, 0 < R t)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt R (-interfaceVelocity M γ (2 / R t)) t)
    (hinit : R 0 = R₀) :
    ∀ t ∈ Icc 0 T, R t ^ 2 = R₀ ^ 2 - 4 * M * γ * t := by
  sorry

/-- **Sphere vanishing time (MK-09.13).** `t_v = R₀² / (4 M γ)`. -/
theorem sphere_vanishingTime (M γ R₀ : ℝ) : vanishingTime 2 M γ R₀ = R₀ ^ 2 / (4 * M * γ) := by
  sorry

end Coelestis.Microstructure
