import Coelestis.DFT.HarrimanCumulativePhase

/-!
# Tests for DF-18 · the identity on the unit interval

Original phase overlap test: Claude Opus 5.6.
Orbital overlap and amplitude tests: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace CoelestisTest.DFT

open Coelestis.DFT

open MeasureTheory Set
open scoped ENNReal

/-- For the uniform density on `(0,1]` the cumulative function is the identity and the phases
are the Fourier modes. -/
example (k l : ℤ) :
    (∫ x in Ioc (0 : ℝ) 1, star (cumulativePhase id k x) * cumulativePhase id l x) =
      if k = l then 1 else 0 :=
  cumulativePhase_overlap (volume.restrict (Ioc (0 : ℝ) 1)) id aemeasurable_id Measure.map_id k l

/-- With twice Lebesgue measure and two modes, the density factor is one half.
The weighted measure is Lebesgue measure, so the identity phase meets the uniformity hypothesis. -/
example (k l : ℤ) :
    let μ : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (Ioc (0 : ℝ) 1)
    let φ := fun j x => (Real.sqrt (1 / 2) : ℂ) * cumulativePhase id j x
    (∫ x, star (φ k x) * φ l x ∂μ) = if k = l then 1 else 0 := by
  intro μ φ
  have hWeight : (μ.withDensity fun _ => ENNReal.ofReal (1 / 2)) =
      volume.restrict (Ioc (0 : ℝ) 1) := by
    rw [withDensity_const, show μ = (2 : ℝ≥0∞) • volume.restrict (Ioc (0 : ℝ) 1) from rfl,
      smul_smul, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat, one_div, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_smul]
  have hUniform : (μ.withDensity fun _ => ENNReal.ofReal (1 / 2)).map id =
      volume.restrict (Ioc (0 : ℝ) 1) := by rw [hWeight, Measure.map_id]
  exact cumulativePhase_orbital_overlap μ id (fun _ => 1) 2 (by decide)
    (fun _ => zero_le_one) aemeasurable_const aemeasurable_id hUniform k l

/-- At phase zero the two modes each have amplitude two when the density is eight. -/
example (k : ℤ) : (Real.sqrt (8 / 2) : ℂ) * cumulativePhase (fun _ : ℝ => 0) k 0 = 2 := by
  rw [show (8 / 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  simp [cumulativePhase]

end CoelestisTest.DFT
