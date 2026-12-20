import Mathlib

/-!
# QF-25 · Positive-energy weight of a two-component Dirac mode

The two-level Hamiltonian has diagonal entries p and −p and off-diagonal
entries M, both real. For nonzero energy its positive-band projector is
(1 + H / √(p² + M²)) / 2. At positive late-time kinetic momentum the
instantaneous positive-energy weight approaches the upper-component
occupation, with a uniform error bound for a unit spinor. This identifies
the outgoing occupation measured in the energy basis. The incoming
scattering solution and its connection amplitude remain separate.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Expectation of the positive-energy spectral projector in the two-component spinor. -/
noncomputable def schwingerPositiveEnergyWeight (p M : ℝ) (u v : ℂ) : ℝ :=
  let E := Real.sqrt (p ^ 2 + M ^ 2)
  ((1 + p / E) * Complex.normSq u + (1 - p / E) * Complex.normSq v) / 2 +
    (M / E) * (starRingEnd ℂ u * v).re

/-- The energy-basis and upper-component probabilities have uniformly vanishing difference. -/
theorem schwinger_positive_energy_weight_error (p M : ℝ) (hp : 0 < p) (u v : ℂ)
    (hNorm : Complex.normSq u + Complex.normSq v = 1) :
    |schwingerPositiveEnergyWeight p M u v - Complex.normSq u| ≤ 2 * |M| / p := by
  let E := Real.sqrt (p ^ 2 + M ^ 2)
  have hE : 0 < E := Real.sqrt_pos.2 (by positivity)
  have hEsq : E ^ 2 = p ^ 2 + M ^ 2 := Real.sq_sqrt (by positivity)
  have hpE : p ≤ E := by nlinarith [sq_nonneg M]
  have hEM : E ≤ p + |M| := by
    have hSq : E ^ 2 ≤ (p + |M|) ^ 2 := by
      nlinarith [sq_abs M, mul_nonneg hp.le (abs_nonneg M)]
    exact (sq_le_sq₀ hE.le (by positivity)).1 hSq
  have hRatio : |p / E - 1| ≤ |M| / p := by
    rw [← div_self hE.ne', ← sub_div, abs_div, abs_of_pos hE, abs_of_nonpos (sub_nonpos.mpr hpE)]
    calc
      -(p - E) / E ≤ |M| / E :=
        div_le_div_of_nonneg_right (by linarith) hE.le
      _ ≤ |M| / p := div_le_div_of_nonneg_left (abs_nonneg _) hp hpE
  have hMassRatio : |M / E| ≤ |M| / p := by
    rw [abs_div, abs_of_pos hE]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hp hpE
  have hDiff : |Complex.normSq u - Complex.normSq v| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Complex.normSq_nonneg u], by linarith [Complex.normSq_nonneg v]⟩
  have hCross : |(starRingEnd ℂ u * v).re| ≤ 1 := by
    rw [Complex.normSq_apply, Complex.normSq_apply] at hNorm
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (u.re + v.re), sq_nonneg (u.im + v.im),
      sq_nonneg (u.re - v.re), sq_nonneg (u.im - v.im)]
  have hDiffFormula :
      schwingerPositiveEnergyWeight p M u v - Complex.normSq u =
        (p / E - 1) * (Complex.normSq u - Complex.normSq v) / 2 +
          (M / E) * (starRingEnd ℂ u * v).re := by
    unfold schwingerPositiveEnergyWeight
    change ((1 + p / E) * Complex.normSq u + (1 - p / E) * Complex.normSq v) / 2 +
      M / E * (starRingEnd ℂ u * v).re - Complex.normSq u = _
    ring
  rw [hDiffFormula]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul]
  have hDiag : |p / E - 1| * |Complex.normSq u - Complex.normSq v| ≤ |M| / p := by
    simpa using mul_le_mul hRatio hDiff (abs_nonneg _) (div_nonneg (abs_nonneg _) hp.le)
  have hOff : |M / E| * |(starRingEnd ℂ u * v).re| ≤ |M| / p := by
    simpa using mul_le_mul hMassRatio hCross (abs_nonneg _) (div_nonneg (abs_nonneg _) hp.le)
  calc
    _ ≤ (|M| / p) / 2 + |M| / p :=
      add_le_add (div_le_div_of_nonneg_right hDiag (by norm_num)) hOff
    _ ≤ |M| / p + |M| / p := by
      linarith only [div_nonneg (abs_nonneg M) hp.le]
    _ = _ := by ring

/-- A limit of the upper-component probability is also the outgoing positive-energy limit. -/
theorem schwinger_positive_energy_weight_tendsto (b k M : ℝ) (hb : 0 < b) (u v : ℝ → ℂ)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1) (n : ℝ)
    (hUpper : Tendsto (fun t => Complex.normSq (u t)) atTop (𝓝 n)) :
    Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t))
      atTop (𝓝 n) := by
  have hp : Tendsto (fun t : ℝ => k + b * t) atTop atTop :=
    tendsto_atTop_add_const_left _ k (tendsto_id.const_mul_atTop hb)
  have hSmall :
      Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t) -
        Complex.normSq (u t)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop hp :
      Tendsto (fun t => 2 * |M| / (k + b * t)) atTop (𝓝 0))
    filter_upwards [hp.eventually_gt_atTop 0] with t ht
    rw [Real.norm_eq_abs]
    exact schwinger_positive_energy_weight_error (k + b * t) M ht (u t) (v t) (hNorm t)
  simpa only [zero_add, sub_add_cancel] using hSmall.add hUpper

end Coelestis.QuantumFieldTheory
