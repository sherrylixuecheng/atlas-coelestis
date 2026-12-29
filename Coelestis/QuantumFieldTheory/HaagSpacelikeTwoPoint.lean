import Coelestis.SpecialRelativity.VelocityAddition
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# QF-08 · From equal-time scalar two-point values to spacelike differences

In units with light speed one, translation invariance has already reduced
a scalar two-point kernel to a function of the separation. Covariance
under the standard longitudinal boosts is supplied for every direction.
For a spacelike separation `(t,x)`, the boost of speed `t/‖x‖` along
`x/‖x‖` puts it at equal time and keeps its spatial separation nonzero.
Thus off-diagonal equal-time agreement gives agreement at every spacelike
separation and under integration against tests supported there.

This pointwise version leaves the passage from operator-valued
distributions to kernels, analytic continuation to other separations
and the Jost–Schroer theorem open. For the role of spacelike values in
Haag's theorem, see Greenberg, Phys. Rev. 115, 706 (1959), section 2,
DOI 10.1103/PhysRev.115.706.
-/

set_option autoImplicit false

open Matrix MeasureTheory
open Coelestis.SpecialRelativity
open LorentzGroup

namespace Coelestis.QuantumFieldTheory

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- Scalar invariance under boosts along each unit spatial direction. -/
def HaagLongitudinalBoostInvariant (W : ℝ × S → ℂ) : Prop :=
  ∀ (n : S), ‖n‖ = 1 → ∀ (β : ℝ), |β| < 1 → ∀ (t r : ℝ),
    let z := boostMatrix β *ᵥ ![t, r]
    W (t, r • n) = W (z 0, z 1 • n)

theorem haag_spacelike_two_point_from_equal_time (W₁ W₂ : ℝ × S → ℂ)
    (h₁ : HaagLongitudinalBoostInvariant W₁) (h₂ : HaagLongitudinalBoostInvariant W₂)
    (hequal : ∀ x : S, x ≠ 0 → W₁ (0, x) = W₂ (0, x))
    (t : ℝ) (x : S) (hspace : |t| < ‖x‖) :
    W₁ (t, x) = W₂ (t, x) := by
  let r := ‖x‖
  have hr : 0 < r := (abs_nonneg t).trans_lt hspace
  let n : S := r⁻¹ • x
  have hn : ‖n‖ = 1 := by
    rw [show n = r⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hrn : r • n = x := by rw [show n = r⁻¹ • x from rfl, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let β := t / r
  have hβ : |β| < 1 := by
    change |t / r| < 1
    rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr, one_mul]
    exact hspace
  have ht : t = β * r := (div_mul_cancel₀ t hr.ne').symm
  have hdet : 0 < 1 - β ^ 2 := by
    have hsquare : β ^ 2 < (1 : ℝ) ^ 2 := sq_lt_sq' (abs_lt.mp hβ).1 (abs_lt.mp hβ).2
    linarith
  have hγ : 0 < γ β := by
    unfold γ
    exact one_div_pos.mpr (Real.sqrt_pos.2 hdet)
  let z := boostMatrix β *ᵥ ![t, r]
  have hzero : z 0 = 0 := by
    simp [z, boostMatrix, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination γ β * ht
  have hposition : z 1 = γ β * (1 - β ^ 2) * r := by
    simp [z, boostMatrix, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination -(γ β * β) * ht
  have hnonzero : z 1 • n ≠ 0 := by
    apply smul_ne_zero
    · rw [hposition]
      exact (mul_pos (mul_pos hγ hdet) hr).ne'
    · exact fun hz => by simp [hz] at hn
  have hb₁ : W₁ (t, r • n) = W₁ (z 0, z 1 • n) := h₁ n hn β hβ t r
  have hb₂ : W₂ (t, r • n) = W₂ (z 0, z 1 • n) := h₂ n hn β hβ t r
  rw [hrn, hzero] at hb₁ hb₂
  exact hb₁.trans ((hequal _ hnonzero).trans hb₂.symm)

theorem haag_spacelike_two_point_pairing [MeasurableSpace S] (μ : Measure (ℝ × S))
    (W₁ W₂ f : ℝ × S → ℂ)
    (h₁ : HaagLongitudinalBoostInvariant W₁) (h₂ : HaagLongitudinalBoostInvariant W₂)
    (hequal : ∀ x : S, x ≠ 0 → W₁ (0, x) = W₂ (0, x))
    (hSupport : ∀ z, f z ≠ 0 → |z.1| < ‖z.2‖) :
    (∫ z, f z * W₁ z ∂μ) = ∫ z, f z * W₂ z ∂μ := by
  apply integral_congr_ae
  apply ae_of_all μ
  intro z
  by_cases hz : f z = 0
  · simp only [hz, zero_mul]
  · change f z * W₁ (z.1, z.2) = f z * W₂ (z.1, z.2)
    rw [haag_spacelike_two_point_from_equal_time W₁ W₂ h₁ h₂ hequal z.1 z.2 (hSupport z hz)]

end Coelestis.QuantumFieldTheory
