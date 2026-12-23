import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-!
# EA-35 · Arctangent core of the Peierls–Nabarro equation

For core width `w > 0` and Burgers magnitude `b > 0`, the displacement is
`b/2 + (b/π) arctan(x/w)`. Its derivative is a Lorentzian. The elastic
operator is the Cauchy principal value with kernel `1/(x-y)`, written
by subtracting the density at `x` before integration over a symmetric
cutoff interval. Evaluating that integral and the sinusoidal restoring
traction gives the continuum force balance with positive elastic
coefficient and the corresponding matched traction amplitude. Lattice
sampling and the Peierls stress are outside the scope of this result.

The elastic coefficient `K` multiplies `∫ (ρ(y) − ρ(x))/(x − y) dy` with no `1/(2π)`:
it absorbs the textbook factor, so `K = K_std/(2π)` (for an edge dislocation
`K = μ/(2π(1−ν))`, for a screw `K = μ/(2π)`). The width `w` is a free parameter, not
tied to the interplanar spacing.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.Elasticity

/-- The disregistry of an arctangent dislocation core. -/
noncomputable def pnDisregistry (b w x : ℝ) : ℝ :=
  b / 2 + b / Real.pi * Real.arctan (x / w)

/-- Density of Burgers vector along the slip plane. -/
noncomputable def pnDensity (b w x : ℝ) : ℝ :=
  b / Real.pi * (w / (w ^ 2 + x ^ 2))

/-- Singularity-subtracted Cauchy principal value through cutoff `R`. -/
noncomputable def pnCutoffTraction (b w x R : ℝ) : ℝ :=
  ∫ y : ℝ in -R..R, (pnDensity b w y - pnDensity b w x) / (x - y)

/-- The arctangent core differentiates to the Lorentzian density. -/
theorem pnDisregistry_hasDerivAt (b w x : ℝ) (hw : 0 < w) :
    HasDerivAt (pnDisregistry b w) (pnDensity b w x) x := by
  have h := (((Real.hasDerivAt_arctan (x / w)).comp x
    ((hasDerivAt_id x).div_const w)).const_mul (b / Real.pi)).const_add (b / 2)
  refine h.congr_deriv ?_
  simp only [pnDensity]
  field_simp [hw.ne', Real.pi_ne_zero, show 0 < w ^ 2 + x ^ 2 by positivity]

/-- Explicit evaluation of the principal-value elastic traction for the arctangent core. -/
theorem pnCutoffTraction_tendsto (b w x : ℝ) (hw : 0 < w) :
    Tendsto (pnCutoffTraction b w x) atTop (𝓝 (b * x / (w ^ 2 + x ^ 2))) := by
  have hden (y : ℝ) : 0 < w ^ 2 + y ^ 2 := by positivity
  have hcut (R : ℝ) : pnCutoffTraction b w x R =
      b / Real.pi / (w ^ 2 + x ^ 2) *
        (x * (Real.arctan (R / w) - Real.arctan (-R / w))) := by
    unfold pnCutoffTraction
    calc
      _ = ∫ y : ℝ in -R..R, b / Real.pi / (w ^ 2 + x ^ 2) *
          (x * (w / (w ^ 2 + y ^ 2)) + w * (y / (w ^ 2 + y ^ 2))) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [volume.ae_ne x] with y hy _
        unfold pnDensity
        field_simp [(hden x).ne', (hden y).ne', sub_ne_zero.mpr hy.symm, Real.pi_ne_zero]
        ring
      _ = _ := by
        have hd : Continuous (fun y : ℝ => w ^ 2 + y ^ 2) := by fun_prop
        have hwcont : Continuous (fun y : ℝ => w / (w ^ 2 + y ^ 2)) :=
          (continuous_const : Continuous (fun _ : ℝ => w)).div hd
          fun y => (hden y).ne'
        have hycont : Continuous (fun y : ℝ => y / (w ^ 2 + y ^ 2)) :=
          continuous_id.div hd fun y => (hden y).ne'
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
            ((hwcont.const_mul x).intervalIntegrable _ _)
            ((hycont.const_mul w).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_div_sq_add_sq, integral_id_div_sq_add_sq hw.ne']
        simp
  have harc : Tendsto (fun R : ℝ => Real.arctan (R / w)) atTop (𝓝 (Real.pi / 2)) := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        (tendsto_id.const_mul_atTop (inv_pos.mpr hw))
  have hlim := (((harc.add harc).const_mul x).const_mul
    (b / Real.pi / (w ^ 2 + x ^ 2)))
  have hvalue :
      b / Real.pi / (w ^ 2 + x ^ 2) * (x * (Real.pi / 2 + Real.pi / 2)) =
        b * x / (w ^ 2 + x ^ 2) := by
    field_simp [Real.pi_ne_zero, (hden x).ne']
    ring
  rw [funext hcut]
  simpa only [hvalue, neg_div, Real.arctan_neg, sub_neg_eq_add] using hlim

/-- Elastic and sinusoidal restoring tractions balance at the matched amplitude. -/
theorem pnArctan_force_balance (b w K x : ℝ) (hb : 0 < b) (hw : 0 < w) :
    Tendsto (fun R => K * pnCutoffTraction b w x R) atTop
      (𝓝 (-(K * b / (2 * w)) * Real.sin (2 * Real.pi * pnDisregistry b w x / b))) := by
  have hlim := (pnCutoffTraction_tendsto b w x hw).const_mul K
  convert hlim using 2
  have hphase : 2 * Real.pi * pnDisregistry b w x / b =
      2 * Real.arctan (x / w) + Real.pi := by
    unfold pnDisregistry
    field_simp [hb.ne', Real.pi_ne_zero]
    ring
  rw [hphase, Real.sin_add_pi, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have ht : 0 < 1 + (x / w) ^ 2 := by positivity
  have hs := Real.sq_sqrt ht.le
  have hsin : 2 * (x / w / Real.sqrt (1 + (x / w) ^ 2)) *
      (1 / Real.sqrt (1 + (x / w) ^ 2)) = 2 * (x / w) / (1 + (x / w) ^ 2) := by
    rw [mul_assoc, div_mul_div_comm, mul_one, ← pow_two, hs]
    ring
  rw [hsin]
  field_simp [hw.ne', ht.ne', show 0 < w ^ 2 + x ^ 2 by positivity]

end Coelestis.Elasticity
