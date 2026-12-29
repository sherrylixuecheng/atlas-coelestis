import Coelestis.ChemicalEngineering.TaylorArisTransport
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Tests for the Taylor–Aris moment equations from the transport equation (CE-12)

Witness: the axial heat kernel `c(t, x, s) = exp(-x² / (4 t)) / √(4 π t)` with `a = 2`, `D = 1`,
`U = 0` (so `κ = 1` and the flow vanishes). It is an exact classical solution of the transport
equation, independent of `s`, with the impermeable wall, locally uniform Gaussian axial decay and
unit mass `∫ c dx = 1`, so every hypothesis of `TaylorArisAxialSolution` holds together with the
uniform-release condition. Known answer: the variance growth rate is `2 (D + 0) = 2`.

A witness with `U ≠ 0` would need an explicit solution of the sheared problem (a series in the
radial eigenfunctions) and is not constructed here.
-/

set_option autoImplicit false

open Filter Set Function MeasureTheory Real
open scoped Topology

namespace Coelestis.ChemicalEngineering

namespace TaylorArisTransportTest

/-- The axial heat kernel `exp(-x²/(4t))/√(4πt)` (independent of `s`). -/
noncomputable def hk (t x _s : ℝ) : ℝ := exp (-x ^ 2 / (4 * t) - log (4 * π * t) / 2)
/-- Its `x`-derivative. -/
noncomputable def hkx (t x s : ℝ) : ℝ := -(x / (2 * t)) * hk t x s
/-- Its second `x`-derivative, which is also its `t`-derivative. -/
noncomputable def hkxx (t x s : ℝ) : ℝ := (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * hk t x s
/-- The zero function. -/
def hz (_ _ _ : ℝ) : ℝ := 0

private lemma hk_hasDerivAt_x {t : ℝ} (ht : 0 < t) (x s : ℝ) :
    HasDerivAt (fun y => hk t y s) (hkx t x s) x := by
  show HasDerivAt (fun y => exp (-y ^ 2 / (4 * t) - log (4 * π * t) / 2)) (hkx t x s) x
  have hd := (((hasDerivAt_pow 2 x).neg.div_const (4 * t)).sub_const
    (log (4 * π * t) / 2)).exp
  convert hd using 1
  have : t ≠ 0 := ht.ne'
  simp only [hkx, hk, Pi.neg_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  set E := exp (-x ^ 2 / (4 * t) - log (4 * π * t) / 2)
  field_simp
  ring

private lemma hk_hasDerivAt_xx {t : ℝ} (ht : 0 < t) (x s : ℝ) :
    HasDerivAt (fun y => hkx t y s) (hkxx t x s) x := by
  show HasDerivAt (fun y => -(y / (2 * t)) * hk t y s) (hkxx t x s) x
  have hd := ((hasDerivAt_id' x).div_const (2 * t)).neg.mul (hk_hasDerivAt_x ht x s)
  convert hd using 1
  have : t ≠ 0 := ht.ne'
  simp only [hkxx, hkx, Pi.neg_apply]
  set E := hk t x s
  field_simp
  ring

private lemma hk_hasDerivAt_t {t : ℝ} (ht : 0 < t) (x s : ℝ) :
    HasDerivAt (fun τ => hk τ x s) (hkxx t x s) t := by
  show HasDerivAt (fun τ => exp (-x ^ 2 / (4 * τ) - log (4 * π * τ) / 2)) (hkxx t x s) t
  have h4 : (4 : ℝ) * t ≠ 0 := by positivity
  have hl : 4 * π * t ≠ 0 := by positivity
  have hd := (((hasDerivAt_const t (-x ^ 2)).div ((hasDerivAt_id' t).const_mul 4) h4).sub
    ((((hasDerivAt_id' t).const_mul (4 * π)).log hl).div_const 2)).exp
  convert hd using 1
  have : t ≠ 0 := ht.ne'
  have : π ≠ 0 := pi_ne_zero
  simp only [hkxx, hk, Pi.sub_apply, Pi.div_apply]
  set E := exp (-x ^ 2 / (4 * t) - log (4 * π * t) / 2)
  field_simp
  ring

private lemma hk_pos (t x s : ℝ) : 0 < hk t x s := exp_pos _

/-- Unit mass of the heat kernel (uniform release). -/
lemma hk_mass {t : ℝ} (ht : 0 < t) (s : ℝ) : ∫ x, hk t x s = 1 := by
  have hy : 0 < 4 * π * t := by positivity
  have hfun : (fun x => hk t x s) =
      fun x => exp (-(1 / (4 * t)) * x ^ 2) / exp (log (4 * π * t) / 2) :=
    funext fun x => by
      rw [hk, exp_sub]
      congr 2
      field_simp
  have hE : exp (log (4 * π * t) / 2) = √(4 * π * t) := by
    rw [← sqrt_sq (exp_pos _).le, sq, ← exp_add,
      show log (4 * π * t) / 2 + log (4 * π * t) / 2 = log (4 * π * t) by ring, exp_log hy]
  rw [hfun, MeasureTheory.integral_div, integral_gaussian, hE,
    show π / (1 / (4 * t)) = 4 * π * t by field_simp]
  exact div_self (sqrt_pos.2 hy).ne'

private lemma gaussian_poly_integrable {b : ℝ} (hb : 0 < b) :
    Integrable fun x : ℝ => (1 + x ^ 2) ^ 2 * exp (-b * x ^ 2) := by
  have i0 := integrable_exp_neg_mul_sq hb
  have i2 := integrable_rpow_mul_exp_neg_mul_sq hb (s := ((2 : ℕ) : ℝ)) (by norm_num)
  have i4 := integrable_rpow_mul_exp_neg_mul_sq hb (s := ((4 : ℕ) : ℝ)) (by norm_num)
  simp only [rpow_natCast] at i2 i4
  refine ((i0.add (i2.const_mul 2)).add i4).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply]
  ring

/-- The heat kernel satisfies every hypothesis of `TaylorArisAxialSolution` with `a = 2`,
`D = 1`, `U = 0`. -/
lemma witness : TaylorArisAxialSolution (4 * 1 / 2 ^ 2) 1
    (fun s => 0 + taylorArisShear 0 s) hk hkxx hkx hkxx hz hz where
  hasDerivAt_t := fun t ht x s _ => hk_hasDerivAt_t ht x s
  hasDerivAt_x := fun t ht x s _ => hk_hasDerivAt_x ht x s
  hasDerivAt_xx := fun t ht x s _ => hk_hasDerivAt_xx ht x s
  hasDerivAt_s := fun t _ x s _ => hasDerivAt_const s (hk t x s)
  hasDerivAt_flux := fun t _ x s _ => by simpa [hz] using hasDerivAt_const s (0 : ℝ)
  cont := fun x q hq => by
    have hq1 : 0 < q.1 := hq.1
    have h4 : 4 * q.1 ≠ 0 := by positivity
    have hl : 4 * π * q.1 ≠ 0 := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    simp only [hk]
    fun_prop (disch := assumption)
  cont_t := fun x q hq => by
    have hq1 : 0 < q.1 := hq.1
    have h4 : 4 * q.1 ≠ 0 := by positivity
    have h4' : 4 * q.1 ^ 2 ≠ 0 := by positivity
    have h2 : 2 * q.1 ≠ 0 := by positivity
    have hl : 4 * π * q.1 ≠ 0 := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    simp only [hkxx, hk]
    fun_prop (disch := assumption)
  cont_s := fun t _ x => continuousOn_const
  meas_t := fun t _ s _ => by
    apply Continuous.measurable
    simp only [hkxx, hk]
    fun_prop
  meas_s := fun _ _ _ _ => measurable_const
  meas_flux := fun _ _ _ _ => measurable_const
  pde := fun t _ x s _ => by simp [taylorArisShear, hz]
  wall := fun _ _ _ => rfl
  envelope := fun T₁ T₂ hT₁ => by
    set M := max T₁ T₂
    set A := 1 / T₁
    set L := log (4 * π * T₁) / 2
    have hM : 0 < M := lt_of_lt_of_le hT₁ (le_max_left _ _)
    have hb : 0 < 1 / (4 * M) := by positivity
    have hA : 0 ≤ A := by positivity
    refine ⟨fun x => (1 + A) ^ 2 * ((1 + x ^ 2) ^ 2 * exp (-(1 / (4 * M)) * x ^ 2) / exp L),
      ((gaussian_poly_integrable hb).div_const _).const_mul _, fun t ht x => ⟨fun s _ => ?_,
      fun s _ => by simp only [hz, abs_zero, mul_zero]; positivity⟩⟩
    have ht0 : 0 < t := lt_of_lt_of_le hT₁ ht.1
    have htM : t ≤ M := ht.2.trans (le_max_right _ _)
    set w := 1 / t with hw_def
    have hw0 : 0 < w := by positivity
    have hwA : w ≤ A := one_div_le_one_div_of_le hT₁ ht.1
    have hH := hk_pos t x s
    -- pointwise Gaussian bound on the kernel
    have hHle : hk t x s ≤ exp (-(1 / (4 * M)) * x ^ 2) / exp L := by
      rw [← exp_sub, hk]
      apply exp_le_exp.2
      have h1 : x ^ 2 / (4 * M) ≤ x ^ 2 / (4 * t) :=
        div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
      have h2 : log (4 * π * T₁) ≤ log (4 * π * t) :=
        log_le_log (by positivity) (by nlinarith [pi_pos, ht.1])
      have e1 : -(1 / (4 * M)) * x ^ 2 = -(x ^ 2 / (4 * M)) := by ring
      have e2 : -x ^ 2 / (4 * t) = -(x ^ 2 / (4 * t)) := by ring
      rw [e1, e2]
      simp only [L]
      linarith
    have hx : |hkx t x s| = |x| * w / 2 * hk t x s := by
      rw [hkx, abs_mul, abs_neg, abs_of_pos hH, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * t)]
      simp only [hw_def]
      field_simp
    have hxx : |hkxx t x s| ≤ (x ^ 2 * w ^ 2 / 4 + w / 2) * hk t x s := by
      rw [hkxx, abs_mul, abs_of_pos hH]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (le_of_eq ?_)) hH.le
      rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
      simp only [hw_def]
      field_simp
    have hxa : |x| ≤ 1 + x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x, sq_nonneg (|x| - 1)]
    have k1 : x ^ 2 * w ^ 2 ≤ x ^ 2 * A ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0.le hwA 2) (sq_nonneg x)
    have k2 : |x| * w ≤ (1 + x ^ 2) * A :=
      mul_le_mul hxa hwA hw0.le (by positivity)
    have hpoly : 1 + 2 * (x ^ 2 * w ^ 2 / 4 + w / 2) + |x| * w / 2 ≤ (1 + x ^ 2) * (1 + A) ^ 2 := by
      nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) hA, mul_nonneg (sq_nonneg x) (sq_nonneg A)]
    have hsum : |hk t x s| + |hkxx t x s| + |hkx t x s| + |hkxx t x s| + |hz t x s| ≤
        (1 + x ^ 2) * (1 + A) ^ 2 * hk t x s := by
      rw [abs_of_pos hH, hx, hz, abs_zero]
      nlinarith [hxx, hpoly, hH]
    have hw2 : 0 ≤ 1 + x ^ 2 := by positivity
    calc (1 + x ^ 2) * (|hk t x s| + |hkxx t x s| + |hkx t x s| + |hkxx t x s| + |hz t x s|)
        ≤ (1 + x ^ 2) * ((1 + x ^ 2) * (1 + A) ^ 2 * hk t x s) :=
          mul_le_mul_of_nonneg_left hsum hw2
      _ ≤ (1 + x ^ 2) * ((1 + x ^ 2) * (1 + A) ^ 2 *
            (exp (-(1 / (4 * M)) * x ^ 2) / exp L)) := by
          gcongr
      _ = (1 + A) ^ 2 * ((1 + x ^ 2) ^ 2 * exp (-(1 / (4 * M)) * x ^ 2) / exp L) := by ring

/-- Known answer: for the heat kernel (no flow, `D = 1`) the axial variance grows at rate
`2 (D + a² U² / (48 D)) = 2`. -/
example : Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, ∫ x, x ^ 2 * hk t x s) -
    (∫ s in (0 : ℝ)..1, ∫ x, x * hk t x s) ^ 2) atTop (𝓝 2) := by
  have h := taylor_aris_variance_rate_of_transport (a := 2) (D := 1) (U := 0) (by norm_num)
    one_pos witness fun t ht s _ => hk_mass ht s
  convert h using 2
  norm_num

/-- The zeroth moment of the witness solves the source-free radial equation. -/
example : TaylorArisRadialMoment (4 * 1 / 2 ^ 2) (fun _ _ => 0) (fun t s => ∫ x, hk t x s)
    (fun t s => ∫ x, hkxx t x s) (fun t s => ∫ x, hz t x s) :=
  taylor_aris_zeroth_moment_equation witness

end TaylorArisTransportTest

end Coelestis.ChemicalEngineering
