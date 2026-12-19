import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Coelestis.ContinuumMechanics.RayleighInflectionIdentity

/-!
# FL-10 · Rayleigh's inflection point criterion for a classical normal mode

For a finite planar channel, take a real base velocity with continuous curvature
and a twice differentiable complex mode obeying the Rayleigh equation and
homogeneous Dirichlet wall conditions. For a nonreal phase speed, the imaginary
Wronskian derivative is the curvature-weighted squared amplitude times the
imaginary part of the speed. The walls kill its boundary term. FL-38.1 then
forces a zero of the base curvature for a nontrivial mode. This starts from
the Rayleigh equation rather than deriving it from the Euler equations.
-/

namespace Coelestis.ContinuumMechanics

open Set

/-- The Rayleigh equation gives a zero weighted-curvature integral for nonreal
phase speed and a mode vanishing at both channel walls. -/
theorem rayleigh_imaginary_identity_of_normal_mode {a b cr ci k : ℝ}
    (hab : a < b) (hci : ci ≠ 0) (U curv : ℝ → ℝ) (φ ψ χ : ℝ → ℂ)
    (hU : ContinuousOn U (Icc a b)) (hcurv : ContinuousOn curv (Icc a b))
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (ψ x) x)
    (hψ : ∀ x ∈ Icc a b, HasDerivAt ψ (χ x) x)
    (hwallA : φ a = 0) (hwallB : φ b = 0)
    (hmodeEq : ∀ x ∈ Icc a b, χ x =
      (k ^ 2 : ℝ) * φ x + (curv x : ℂ) * φ x / (⟨U x - cr, -ci⟩ : ℂ)) :
    (∫ x in a..b, curv x * (‖φ x‖ ^ 2 / ((U x - cr) ^ 2 + ci ^ 2))) = 0 := by
  let weight (x : ℝ) := curv x * (‖φ x‖ ^ 2 / ((U x - cr) ^ 2 + ci ^ 2))
  let wronskian (x : ℝ) := (ψ x).im * (φ x).re - (ψ x).re * (φ x).im
  have hden (x : ℝ) : (U x - cr) ^ 2 + ci ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hci)).ne'
  have hφcont : ContinuousOn φ (Icc a b) :=
    fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hweight : ContinuousOn weight (Icc a b) :=
    hcurv.mul ((hφcont.norm.pow 2).div
      (((hU.sub continuousOn_const).pow 2).add continuousOn_const) (fun x _ => hden x))
  have hwronskian (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt wronskian (ci * weight x) x := by
    have hφre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hφ x hx)
    have hφim := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hφ x hx)
    have hψre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hψ x hx)
    have hψim := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hψ x hx)
    have hd := (hψim.mul hφre).sub (hψre.mul hφim)
    simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply] at hd
    convert hd using 1
    rw [hmodeEq x hx]
    simp only [weight, Complex.sq_norm, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.div_re, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.normSq_apply]
    ring
  have hproduct : ContinuousOn (fun x => ci * weight x) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact continuousOn_const.mul hweight
  have hFTC : (∫ x in a..b, ci * weight x) = wronskian b - wronskian a := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (f := wronskian) (f' := fun x => ci * weight x)
    (fun x hx => hwronskian x (by simpa only [uIcc_of_le hab.le] using hx))
    hproduct.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hFTC
  simpa [wronskian, hwallA, hwallB, hci, weight] using hFTC

/-- A nontrivial Rayleigh normal mode with nonreal phase speed requires an
interior zero of the base velocity's second derivative. -/
theorem rayleigh_inflection_of_normal_mode {a b cr ci k : ℝ}
    (hab : a < b) (hci : ci ≠ 0) (U U' curv : ℝ → ℝ) (φ ψ χ : ℝ → ℂ)
    (hU : ∀ x ∈ Icc a b, HasDerivAt U (U' x) x)
    (hU' : ∀ x ∈ Icc a b, HasDerivAt U' (curv x) x)
    (hcurv : ContinuousOn curv (Icc a b))
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (ψ x) x)
    (hψ : ∀ x ∈ Icc a b, HasDerivAt ψ (χ x) x)
    (hwallA : φ a = 0) (hwallB : φ b = 0)
    (hmodeEq : ∀ x ∈ Icc a b, χ x =
      (k ^ 2 : ℝ) * φ x + (curv x : ℂ) * φ x / (⟨U x - cr, -ci⟩ : ℂ))
    (hmode : ∃ x ∈ Ioo a b, φ x ≠ 0) :
    ∃ x ∈ Ioo a b, deriv U' x = 0 := by
  have hUcont : ContinuousOn U (Icc a b) :=
    fun x hx => (hU x hx).continuousAt.continuousWithinAt
  have hφcont : ContinuousOn φ (Icc a b) :=
    fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hzero⟩ := rayleigh_inflection_of_imaginary_identity hab hci
    U curv φ hUcont hcurv hφcont hwallB hmode
    (rayleigh_imaginary_identity_of_normal_mode hab hci U curv φ ψ χ
      hUcont hcurv hφ hψ hwallA hwallB hmodeEq)
  exact ⟨x, hx, (hU' x (Ioo_subset_Icc_self hx)).deriv.trans hzero⟩

end Coelestis.ContinuumMechanics
