import Mathlib

/-!
# NE-18 · Lower bounds near an exponential tilt for arbitrary real laws

Apply Mathlib's tilted-measure formulas to the actual law, which may have
atoms or a continuous component. Chebyshev under the tilted law and an
pointwise upper bound on the likelihood ratio give a finite window
bound by monotonicity of the integral on the window. The i.i.d. moment
generating function factors into a power, giving cumulant and derivative
scaling for the sum.
This step concerns interior tilt centers; arbitrary slopes of the rate
function, especially at a finite MGF endpoint, require more arguments.
-/

set_option autoImplicit false
open Set Filter Topology
open MeasureTheory ProbabilityTheory
namespace Coelestis.Nonequilibrium

/-- A non-asymptotic lower bound. Only the tilted measure must have unit
mass, so the input may also be an unnormalized bounded restriction. -/
theorem cramer_tilted_measure_window {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ] (X : Ω → ℝ) (hx : Measurable X)
    (t d : ℝ) (ht : t ∈ interior (integrableExpSet X μ)) (hd : 0 < d) :
    1 - iteratedDeriv 2 (cgf X μ) t / d^2 ≤
      Real.exp (t * deriv (cgf X μ) t - cgf X μ t + |t| * d) *
        μ.real {w | |X w - deriv (cgf X μ) t| < d} := by
  let ν := μ.tilted (fun w => t * X w)
  have htInt : Integrable (fun w => Real.exp (t * X w)) μ := interior_subset ht
  let : IsProbabilityMeasure ν := isProbabilityMeasure_tilted htInt
  let a := deriv (cgf X μ) t
  let B := {w | |X w - a| < d}
  let logCap := t * a - cgf X μ t + |t| * d
  let density := fun w => Real.exp (t * X w - cgf X μ t)
  have hB : MeasurableSet B := measurableSet_lt (hx.sub_const a).abs measurable_const
  have hmean : (∫ w, X w ∂ν) = a := integral_tilted_mul_self ht
  have hvar : variance X ν = iteratedDeriv 2 (cgf X μ) t := variance_tilted_mul ht
  have hLp : MemLp X 2 ν := memLp_tilted_mul ht 2
  have htail : ν.real Bᶜ ≤ variance X ν / d^2 := by
    have hraw := meas_ge_le_variance_div_sq hLp hd
    rw [hmean] at hraw
    have hcompl : Bᶜ = {w | d ≤ |X w - a|} := by
      ext w
      change (¬ |X w - a| < d) ↔ d ≤ |X w - a|
      exact not_lt
    rw [hcompl]
    apply (ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg X ν) (sq_nonneg d)) hraw)
  have hwindow : 1 - iteratedDeriv 2 (cgf X μ) t / d^2 ≤ ν.real B := by
    rw [probReal_compl_eq_one_sub hB, hvar] at htail
    linarith
  have hmass : ν.real B = ∫ w in B, density w ∂μ := by
    unfold Measure.real ν density
    rw [tilted_mul_apply_eq_ofReal_integral_cgf B htInt,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)]
  have hDensityInt : Integrable density μ := by
    simpa only [density, sub_eq_add_neg, Real.exp_add] using
      htInt.mul_const (Real.exp (-cgf X μ t))
  have hpoint (w : Ω) (hw : w ∈ B) : density w ≤ Real.exp logCap := by
    change |X w - a| < d at hw
    have hscale := mul_le_mul_of_nonneg_left hw.le (abs_nonneg t)
    have hcost : t * (X w - a) ≤ |t| * d :=
      (le_abs_self _).trans (by simpa only [abs_mul] using hscale)
    apply Real.exp_le_exp.mpr
    dsimp [density, logCap]
    linarith
  calc
    _ ≤ ν.real B := hwindow
    _ = ∫ w in B, density w ∂μ := hmass
    _ ≤ ∫ _ in B, Real.exp logCap ∂μ :=
      setIntegral_mono_on hDensityInt.integrableOn (integrable_const _).integrableOn hB hpoint
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- For sums with cumulant nΛ, dividing the window radius and centered
variance by the sample size gives the 1/n correction. -/
theorem cramer_sum_tilt_window {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ] (S : Ω → ℝ) (hs : Measurable S)
    (t δ : ℝ) (ht : t ∈ interior (integrableExpSet S μ)) (hd : 0 < δ)
    (n : ℕ) (hn : 0 < n) (a v Λ : ℝ)
    (ha : deriv (cgf S μ) t = n * a) (hv : iteratedDeriv 2 (cgf S μ) t = n * v)
    (hc : cgf S μ t = n * Λ) :
    1 - v / ((n : ℝ) * δ^2) ≤
      Real.exp ((n : ℝ) * (t * a - Λ + |t| * δ)) *
        μ.real {w | |S w / (n : ℝ) - a| < δ} := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hset :
      {w | |S w - (n : ℝ) * a| < (n : ℝ) * δ} =
        {w | |S w / (n : ℝ) - a| < δ} := by
    ext w
    change |S w - (n : ℝ) * a| < (n : ℝ) * δ ↔ |S w / (n : ℝ) - a| < δ
    have hcenter : S w - (n : ℝ) * a = (n : ℝ) * (S w / n - a) := by
      field_simp
    rw [hcenter, abs_mul, abs_of_pos hp, mul_lt_mul_iff_right₀ hp]
  have hvariance : (n : ℝ) * v / (n * δ)^2 = v / ((n : ℝ) * δ^2) := by
    field_simp
  have hexponent : t * ((n : ℝ) * a) - n * Λ + |t| * (n * δ) =
      (n : ℝ) * (t * a - Λ + |t| * δ) := by ring
  have hbound := cramer_tilted_measure_window μ S hs t ((n : ℝ) * δ) ht (mul_pos hp hd)
  simpa only [ha, hv, hc, hset, hvariance, hexponent] using hbound

/-- For i.i.d. observations all three scaling identities follow from
independence in a neighborhood of the tilt, without a finite support law. -/
theorem cramer_iid_tilt_window {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (Y : Ω → ℝ) (hy : ∀ i, IdentDistrib (X i) Y μ μ)
    (t δ : ℝ) (ht : t ∈ interior (integrableExpSet Y μ)) (hd : 0 < δ)
    (n : ℕ) (hn : 0 < n) :
    let a := deriv (cgf Y μ) t
    let v := iteratedDeriv 2 (cgf Y μ) t
    1 - v / ((n : ℝ) * δ^2) ≤
      Real.exp ((n : ℝ) * (t * a - cgf Y μ t + |t| * δ)) *
        μ.real {w | |(∑ i ∈ Finset.range n, X i w) / (n : ℝ) - a| < δ} := by
  let S := ∑ i ∈ Finset.range n, X i
  have hm : Measurable S := by
    have happly : S = fun w => ∑ i ∈ Finset.range n, X i w :=
      funext fun w => Finset.sum_apply w _ _
    rw [happly]
    exact Finset.measurable_sum (Finset.range n) (fun i _ => hx i)
  have hdomain : integrableExpSet Y μ ⊆ integrableExpSet S μ := by
    intro u hu
    apply hi.integrable_exp_mul_sum hx
    intro i _
    exact ((hy i).comp (measurable_const_mul u).exp).integrable_iff.mpr hu
  have htilt : t ∈ interior (integrableExpSet S μ) := interior_mono hdomain ht
  have hCgf : cgf S μ = fun u => (n : ℝ) * cgf Y μ u := by
    funext u
    have hproduct :
        (∏ i ∈ Finset.range n, mgf (X i) μ u) = mgf Y μ u ^ n := by
      simpa only [Finset.card_range] using
        Finset.prod_eq_pow_card (fun i (_ : i ∈ Finset.range n) =>
          mgf_congr_of_identDistrib (X i) Y (hy i) u)
    simp only [S, cgf, hi.mgf_sum hx, hproduct, Real.log_pow]
  have hfirst : deriv (cgf S μ) t = n * deriv (cgf Y μ) t := by
    rw [hCgf, deriv_const_mul_field]
  have hsecond : iteratedDeriv 2 (cgf S μ) t = n * iteratedDeriv 2 (cgf Y μ) t := by
    rw [hCgf, iteratedDeriv_const_mul_field]
  simpa only [S, Finset.sum_apply] using cramer_sum_tilt_window μ S hm t δ htilt hd n hn
    (deriv (cgf Y μ) t) (iteratedDeriv 2 (cgf Y μ) t) (cgf Y μ t)
    hfirst hsecond (congrFun hCgf t)

end Coelestis.Nonequilibrium
