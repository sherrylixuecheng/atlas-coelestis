import Coelestis.Astrophysics.TOVReducedEquations
import GravityInLean.RoundSpacetime
import Mathlib

/-!
# AC-10 · Radial Einstein equations and the TOV system

In static spherical areal coordinates, use the diagonal metric
`−A dt² + B dr² + r²(dθ² + sin²θ dφ²)`. GravityInLean derives
the Christoffel and Ricci tensors from that metric. We take the Ricci
trace and calculate the temporal and radial mixed Einstein components;
all second derivatives cancel there. With the two perfect-fluid source
components, the mass aspect and logarithmic lapse satisfy the usual
radial equations. The local pressure conservation equation supplies
TOV via the existing Atlas reduction. Regularity at the center and
the construction of global stellar solutions are separate.
-/

set_option autoImplicit false
namespace Coelestis.Astrophysics

open GravityInLean
open scoped BigOperators

/-- Mixed diagonal Einstein component of the round static areal chart. -/
noncomputable def tovEinsteinMixedDiag (A B : ℝ → ℝ) (x : Coords 4) (i : Fin 4) : ℝ :=
  let R := ricci (christoffel (roundG A B) (roundGinv A B))
  roundGinv A B i i x * R i i x -
    (∑ j, roundGinv A B j j x * R j j x) / 2

/-- The temporal and radial Einstein components computed from the metric. -/
theorem tov_einstein_mixed_components (A B : ℝ → ℝ) (x : Coords 4)
    (h : Regular A B x) :
    let r := x 1
    tovEinsteinMixedDiag A B x 0 = -(1 - (B r)⁻¹) / r ^ 2 -
        deriv B r / (r * B r ^ 2) ∧
      tovEinsteinMixedDiag A B x 1 = -(1 - (B r)⁻¹) / r ^ 2 +
        deriv A r / (r * A r * B r) := by
  have hr := h.r_ne
  have hs := h.sin_ne
  have ha := h.A_ne
  have hb := h.B_ne
  constructor <;>
    simp only [tovEinsteinMixedDiag, christoffel_round_eq, Fin.sum_univ_four] <;>
    simp only [ricci_roundΓ_tt h, ricci_roundΓ_rr h, ricci_roundΓ_θθ h, ricci_roundΓ_φφ h] <;>
    norm_num [roundGinv, diag, roundDiag, sep, gr, gθ, negF, sqF, constOne, sin2,
      ricciTT, ricciRR, ricciAng] <;>
    field_simp [hr, hs, ha, hb] <;> ring

/-- The areal mass function is inferred from the radial metric coefficient. -/
noncomputable def tovMetricMass (B : ℝ → ℝ) (r : ℝ) : ℝ :=
  r / 2 * (1 - (B r)⁻¹)

/-- The two perfect-fluid Einstein source components imply mass balance and the lapse equation. -/
theorem tov_radial_einstein_of_metric (A B : ℝ → ℝ) (x : Coords 4)
    (h : Regular A B x) (ρ p : ℝ)
    (hEnergy : tovEinsteinMixedDiag A B x 0 = -8 * Real.pi * ρ)
    (hPressure : tovEinsteinMixedDiag A B x 1 = 8 * Real.pi * p) :
    let r := x 1
    HasDerivAt (tovMetricMass B) (4 * Real.pi * r ^ 2 * ρ) r ∧
      r * (r - 2 * tovMetricMass B r) * (deriv A r / (2 * A r)) =
        tovMetricMass B r + 4 * Real.pi * r ^ 3 * p := by
  dsimp only
  let r := x 1
  have hr : r ≠ 0 := h.r_ne
  have ha : A r ≠ 0 := h.A_ne
  have hb : B r ≠ 0 := h.B_ne
  obtain ⟨hG0, hG1⟩ := tov_einstein_mixed_components A B x h
  have h0 := hG0.symm.trans hEnergy
  have h1 := hG1.symm.trans hPressure
  constructor
  · have hd := ((hasDerivAt_id' r).div_const 2).mul
      (((h.diffB.hasDerivAt.inv hb).neg).const_add 1)
    refine (show HasDerivAt (tovMetricMass B)
        ((1 - (B r)⁻¹) * (1 / 2) + r / 2 * (deriv B r / B r ^ 2)) r by
      convert hd using 1
      · funext s
        simp [tovMetricMass, sub_eq_add_neg]
      · simp [sub_eq_add_neg] <;> ring).congr_deriv ?_
    calc
      _ = -(r ^ 2) / 2 * (-(1 - (B r)⁻¹) / r ^ 2 -
          deriv B r / (r * B r ^ 2)) := by field_simp [hr, hb] <;> ring
      _ = _ := by rw [h0]; ring
  · calc
      _ = tovMetricMass B r + r ^ 3 / 2 * (-(1 - (B r)⁻¹) / r ^ 2 +
          deriv A r / (r * A r * B r)) := by
        unfold tovMetricMass
        dsimp only [r] at hr ha hb ⊢
        field_simp [hr, ha, hb] <;> ring
      _ = _ := by rw [h1]; ring

/-- The local pressure equation in a static perfect fluid from its metric and conservation. -/
theorem tov_pressure_of_metric (A B pressure : ℝ → ℝ) (x : Coords 4)
    (h : Regular A B x) (ρ : ℝ)
    (hRadius : 0 < x 1) (hRadialMetric : 0 < B (x 1))
    (hEnergy : tovEinsteinMixedDiag A B x 0 = -8 * Real.pi * ρ)
    (hPressure : tovEinsteinMixedDiag A B x 1 = 8 * Real.pi * pressure (x 1))
    (hConserve : HasDerivAt pressure
      (-(ρ + pressure (x 1)) * (deriv A (x 1) / (2 * A (x 1)))) (x 1)) :
    let r := x 1
    HasDerivAt (tovMetricMass B) (4 * Real.pi * r ^ 2 * ρ) r ∧
      HasDerivAt pressure
        (-(ρ + pressure r) * (tovMetricMass B r + 4 * Real.pi * r ^ 3 * pressure r) /
          (r * (r - 2 * tovMetricMass B r))) r := by
  have hGap : x 1 - 2 * tovMetricMass B (x 1) = x 1 / B (x 1) := by
    unfold tovMetricMass
    rw [div_eq_mul_inv]
    ring
  have hHorizon : 2 * tovMetricMass B (x 1) < x 1 := by
    apply sub_pos.mp
    rw [hGap]
    exact div_pos hRadius hRadialMetric
  obtain ⟨hMass, hLapse⟩ := tov_radial_einstein_of_metric A B x h ρ
    (pressure (x 1)) hEnergy hPressure
  exact tov_of_radial_einstein_and_conservation _ _ hRadius hHorizon hMass hLapse hConserve

end Coelestis.Astrophysics
