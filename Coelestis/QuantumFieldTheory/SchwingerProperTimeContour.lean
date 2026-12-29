import Coelestis.ExcitedStates.LandauZenerExact
import Coelestis.QuantumFieldTheory.SchwingerSwitchedTransverseAssembly
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Causal pole contributions to the spinor Schwinger rate

In 3+1 dimensions with positive field scale `b = |eE|` and mass `m`,
take the vacuum- and charge-subtracted one-loop proper-time integrand
from Dunne, arXiv:hep-th/0406216, Eq. (1.23), with its time variable
rescaled by `b`. Integrate along the positive real axis with clockwise
upper semicircles at the positive poles. The real-axis segments have
zero imaginary part, and the derivative of the sine denominator
determines the limit of each arc. Shrink the arcs at fixed pole count,
then remove the pole-count cutoff. Match twice this imaginary part to
a cofinal diagonal of switched finite-box vacuum-persistence products.
The prepared Dirac modes come from the global Landau–Zener initial-value
solution at an exact negative-energy spinor.

The proper-time representation and the causal contour are physical
inputs. Constructing the operator determinant, taking a limit of the
real part and proving regulator-independent joint convergence are
outside this result. Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

/-- Renormalized spinor one-loop integrand in dimensionful proper time. -/
noncomputable def schwingerProperTimeKernel (b m : ℝ) (z : ℂ) : ℂ :=
  -(Complex.exp (-(m : ℂ) ^ 2 * z) / (8 * (Real.pi : ℂ) ^ 2 * z ^ 3)) *
    ((b : ℂ) * z * Complex.cos ((b : ℂ) * z) / Complex.sin ((b : ℂ) * z) -
      1 + ((b : ℂ) * z) ^ 2 / 3)

/-- Positive pole with zero-based index `n`. -/
noncomputable def schwingerProperTimePole (b : ℝ) (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * Real.pi / b

/-- Integral on the upper arc from `p - r` to `p + r`. The integrand
contains the derivative of the parametrized path. -/
noncomputable def schwingerProperTimeUpperArc (b m p r : ℝ) : ℂ :=
  ∫ θ in Real.pi..0,
    ((circleMap (p : ℂ) r θ - (p : ℂ)) *
      schwingerProperTimeKernel b m (circleMap (p : ℂ) r θ)) * Complex.I

/-- Finite contour from `δ` through the first `N` poles, ending half a
pole spacing past the last pole. For the contour interpretation,
`0 < δ ≤ π/(2b)` and `0 < r < π/(2b)`. -/
noncomputable def schwingerProperTimeContour (b m δ r : ℝ) (N : ℕ) : ℂ :=
  let h := Real.pi / (2 * b)
  let K := schwingerProperTimeKernel b m
  (∫ x in δ..h, K (x : ℂ)) +
    ∑ n ∈ Finset.range N,
      let p := schwingerProperTimePole b n
      (∫ x in p - h..p - r, K (x : ℂ)) + schwingerProperTimeUpperArc b m p r +
        (∫ x in p + r..p + h, K (x : ℂ))

/-- Twice the imaginary part under the ordered causal contour prescription.
The positive-field limit assertions below certify the
use of `limUnder` at each stage. -/
noncomputable def schwingerCausalProperTimeDecay (b m δ : ℝ) : ℝ :=
  limUnder atTop (fun N : ℕ => limUnder (𝓝[>] (0 : ℝ))
    (fun r => 2 * (schwingerProperTimeContour b m δ r N).im))

/-- The simple-pole coefficient follows from differentiating the sine
denominator. The vacuum and charge subtractions contribute zero. -/
theorem schwinger_proper_time_residue (b m : ℝ) (hb : 0 < b) (n : ℕ) :
    let p := schwingerProperTimePole b n
    Tendsto (fun z : ℂ => (z - (p : ℂ)) * schwingerProperTimeKernel b m z)
      (𝓝[≠] (p : ℂ)) (𝓝 ((-(Real.exp (-m ^ 2 * p) / (8 * Real.pi ^ 2 * p ^ 2)) : ℝ) : ℂ)) := by
  dsimp only
  let p := schwingerProperTimePole b n
  let c : ℂ := (p : ℂ)
  let B : ℂ := (b : ℂ)
  let C : ℂ := (Real.pi : ℂ)
  let D (z : ℂ) := Complex.sin (B * z) / (z - c)
  let A (z : ℂ) := B * z * Complex.cos (B * z)
  let P (z : ℂ) := (B * z) ^ 2 / 3 - 1
  let F (z : ℂ) := -(Complex.exp (-(m : ℂ) ^ 2 * z) / (8 * C ^ 2 * z ^ 3))
  have hp : 0 < p := by dsimp [p, schwingerProperTimePole]; positivity
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hB : B ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hC : C ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hBc : B * c = ((n + 1 : ℝ) * Real.pi : ℝ) := by
    change (b : ℂ) * ((schwingerProperTimePole b n : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul]
    congr 1
    dsimp [schwingerProperTimePole]
    field_simp [hb.ne'] <;> ring
  have hSin : Complex.sin (B * c) = 0 := by
    rw [hBc, ← Complex.ofReal_sin]
    simpa only [Nat.cast_add, Nat.cast_one, Complex.ofReal_zero] using
      congrArg Complex.ofReal (Real.sin_nat_mul_pi (n + 1))
  have hCos : Complex.cos (B * c) ≠ 0 := by
    intro h
    have hIdentity := Complex.sin_sq_add_cos_sq (B * c)
    simp [hSin, h] at hIdentity
  have hD : Tendsto D (𝓝[≠] c) (𝓝 (Complex.cos (B * c) * B)) := by
    have hl : HasDerivAt (fun z : ℂ => B * z) B c := by
      simpa only [mul_one] using (hasDerivAt_id' c).const_mul B
    have hSlope : slope (fun z : ℂ => Complex.sin (B * z)) c = D := by
      funext z
      simp only [slope_def_field, D, hSin, sub_zero]
    rw [← hSlope]
    exact hl.csin.tendsto_slope
  have hA : Tendsto A (𝓝[≠] c) (𝓝 (A c)) :=
    (((continuous_const.mul continuous_id).mul
      (Complex.continuous_cos.comp (continuous_const.mul continuous_id))).tendsto c).mono_left
      nhdsWithin_le_nhds
  have hRatio : Tendsto (fun z => A z / D z) (𝓝[≠] c) (𝓝 c) := by
    have he : A c / (Complex.cos (B * c) * B) = c := by
      dsimp [A]
      field_simp [hB, hCos] <;> ring
    have h : Tendsto (A / D) (𝓝[≠] c) (𝓝 c) := by
      simpa only [he] using hA.div hD (mul_ne_zero hCos hB)
    exact h.congr (fun z : ℂ => show (A / D) z = A z / D z from rfl)
  have hRegular : Tendsto (fun z => (z - c) * P z) (𝓝[≠] c) (𝓝 0) := by
    have hContinuous : Continuous (fun z => (z - c) * P z) := by dsimp [P]; fun_prop
    simpa only [sub_self, zero_mul] using (hContinuous.tendsto c).mono_left nhdsWithin_le_nhds
  have hF : Tendsto F (𝓝[≠] c) (𝓝 (F c)) := by
    have hNum : Continuous (fun z : ℂ => Complex.exp (-(m : ℂ) ^ 2 * z)) :=
      Complex.continuous_exp.comp (continuous_const.mul continuous_id)
    have hDen : Continuous (fun z : ℂ => 8 * C ^ 2 * z ^ 3) :=
      continuous_const.mul (continuous_id.pow 3)
    have hCont : ContinuousAt F c :=
      (hNum.continuousAt.div hDen.continuousAt
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hC)) (pow_ne_zero _ hc))).neg
    exact hCont.tendsto.mono_left nhdsWithin_le_nhds
  have hValue : F c * (c + 0) =
      ((-(Real.exp (-m ^ 2 * p) / (8 * Real.pi ^ 2 * p ^ 2)) : ℝ) : ℂ) := by
    rw [add_zero]
    push_cast
    dsimp only [F, c, C]
    field_simp [hc, hC] <;> ring
  change Tendsto (fun z : ℂ => (z - c) * schwingerProperTimeKernel b m z) _
    (𝓝 ((-(Real.exp (-m ^ 2 * p) / (8 * Real.pi ^ 2 * p ^ 2)) : ℝ) : ℂ))
  rw [← hValue]
  apply (hF.mul (hRatio.add hRegular)).congr'
  exact Filter.Eventually.of_forall fun z => by
    change F z * (A z / D z + (z - c) * P z) =
      (z - c) * schwingerProperTimeKernel b m z
    rw [show A z / D z = A z * (z - c) / Complex.sin (B * z) by
      dsimp only [D]
      rw [div_div_eq_mul_div]]
    change F z * (A z * (z - c) / Complex.sin (B * z) + (z - c) * P z) =
      (z - c) * (F z * (A z / Complex.sin (B * z) - 1 + (B * z) ^ 2 / 3))
    dsimp only [P]
    simp only [div_eq_mul_inv]
    ring

private theorem schwinger_interval_uniform_constant_limit {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (F : ι → ℝ → ℂ) (a b : ℝ) (v : ℂ)
    (hMeas : ∀ i, Measurable (F i))
    (hUniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x, dist (F i x) v < ε) :
    Tendsto (fun i => ∫ x in a..b, F i x) l (𝓝 (∫ _x in a..b, v)) := by
  have hFMeas : ∀ᶠ i in l, AEStronglyMeasurable (F i) (volume.restrict (Set.uIoc a b)) :=
    Filter.Eventually.of_forall fun i => (hMeas i).aestronglyMeasurable
  have hBound : ∀ᶠ i in l, ∀ᵐ x : ℝ ∂volume, x ∈ Set.uIoc a b → ‖F i x‖ ≤ ‖v‖ + 1 := by
    refine (hUniform 1 zero_lt_one).mono (fun i hi => ?_)
    refine ae_of_all (volume : Measure ℝ) (fun x _ => ?_)
    have hDist : ‖F i x - v‖ < 1 := by
      rw [← dist_eq_norm]
      exact hi x
    have hTriangle := norm_add_le v (F i x - v)
    rw [add_comm v, sub_add_cancel] at hTriangle
    linarith only [hTriangle, hDist]
  have hPoint : ∀ᵐ x : ℝ ∂volume, x ∈ Set.uIoc a b →
      Tendsto (fun i => F i x) l (𝓝 v) := by
    refine ae_of_all (volume : Measure ℝ) (fun x _ => ?_)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (hUniform ε hε).mono (fun i hi => hi x)
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun _ => v) (a := a) (b := b) (μ := volume)
    (fun _ : ℝ => ‖v‖ + 1) hFMeas hBound intervalIntegrable_const hPoint

private theorem schwinger_proper_time_arc_limit (b m : ℝ) (hb : 0 < b) (n : ℕ) :
    let p := schwingerProperTimePole b n
    Tendsto (fun r => (schwingerProperTimeUpperArc b m p r).im) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.pi * (Real.exp (-m ^ 2 * p) / (8 * Real.pi ^ 2 * p ^ 2)))) := by
  let p := schwingerProperTimePole b n
  let R := Real.exp (-m ^ 2 * p) / (8 * Real.pi ^ 2 * p ^ 2)
  let c := (p : ℂ)
  let F (r θ : ℝ) := ((circleMap c r θ - c) *
    schwingerProperTimeKernel b m (circleMap c r θ)) * Complex.I
  let value : ℂ := -(R : ℂ) * Complex.I
  have hUniform (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ θ, dist (F r θ) value < ε := by
    obtain ⟨d, hd, hNear⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (schwinger_proper_time_residue b m hb n) ε hε
    have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < d := by
      refine Metric.mem_nhdsWithin_iff.mpr ⟨d, hd, ?_⟩
      intro r hr
      have hrd := Metric.mem_ball.mp hr.1
      rw [Real.dist_eq, sub_zero] at hrd
      exact ⟨Set.mem_Ioi.mp hr.2, (le_abs_self r).trans_lt hrd⟩
    filter_upwards [hr] with r hr
    intro θ
    have hdist : dist (circleMap c r θ) c = r :=
      Metric.mem_sphere.mp (circleMap_mem_sphere c hr.1.le θ)
    have hne : circleMap c r θ ∈ ({c} : Set ℂ)ᶜ := by
      have h : circleMap c r θ ≠ c := by
        intro he
        rw [he, dist_self] at hdist
        exact hr.1.ne' hdist.symm
      simpa using h
    have h := hNear hne (hdist.trans_lt hr.2)
    change dist (((circleMap c r θ - c) *
      schwingerProperTimeKernel b m (circleMap c r θ)) * Complex.I)
      (-(R : ℂ) * Complex.I) < ε
    rw [dist_eq_norm, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← dist_eq_norm]
    simpa only [Complex.ofReal_neg, R] using h
  have hMeasK : Measurable (schwingerProperTimeKernel b m) := by
    let g (z : ℂ) := (b : ℂ) * z
    have hg : Measurable g := measurable_const.mul measurable_id
    have hExp : Measurable (fun z : ℂ => Complex.exp (-(m : ℂ) ^ 2 * z)) :=
      (measurable_const.mul measurable_id).cexp
    have hDen : Measurable (fun z : ℂ => 8 * (Real.pi : ℂ) ^ 2 * z ^ 3) :=
      measurable_const.mul (measurable_id.pow_const _)
    exact ((hExp.div hDen).neg).mul
      ((((hg.mul hg.ccos).div hg.csin).sub measurable_const).add
        ((hg.pow_const _).div measurable_const))
  have hMeas (r : ℝ) : Measurable (F r) :=
    (((measurable_circleMap c r).sub measurable_const).mul
      (hMeasK.comp (measurable_circleMap c r))).mul measurable_const
  have hInt : Tendsto (fun r => ∫ θ in Real.pi..0, F r θ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ _θ in Real.pi..0, value)) :=
    schwinger_interval_uniform_constant_limit F Real.pi 0 value hMeas hUniform
  have hValue : (∫ _θ in Real.pi..0, value).im = Real.pi * R := by
    rw [intervalIntegral.integral_const]
    simp [value, Complex.mul_im, Complex.real_smul]
  simpa only [Function.comp_def, schwingerProperTimeUpperArc, F, hValue, R] using
    (Complex.continuous_im.tendsto _).comp hInt

private theorem schwinger_proper_time_real_segment (b m a d : ℝ) :
    (∫ x in a..d, schwingerProperTimeKernel b m (x : ℂ)).im = 0 := by
  let g (x : ℝ) := -(Real.exp (-m ^ 2 * x) / (8 * Real.pi ^ 2 * x ^ 3)) *
    (b * x * Real.cos (b * x) / Real.sin (b * x) - 1 + (b * x) ^ 2 / 3)
  have hg (x : ℝ) : schwingerProperTimeKernel b m (x : ℂ) = (g x : ℂ) := by
    dsimp only [schwingerProperTimeKernel, g]
    push_cast <;> rfl
  simp_rw [hg]
  rw [intervalIntegral.integral_ofReal, Complex.ofReal_im]

/-- Shrinking the common indentation radius at fixed pole count gives
the partial Schwinger series for twice the contour's imaginary part. -/
theorem schwinger_proper_time_cutoff_imaginary (b m δ : ℝ) (hb : 0 < b) (N : ℕ) :
    Tendsto (fun r => 2 * (schwingerProperTimeContour b m δ r N).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 (b ^ 2 / (4 * Real.pi ^ 3) * ∑ n ∈ Finset.range N,
        Real.exp (-(n + 1 : ℝ) * Real.pi * m ^ 2 / b) / (n + 1 : ℝ) ^ 2)) := by
  let term (n : ℕ) := Real.exp (-(n + 1 : ℝ) * Real.pi * m ^ 2 / b) / (n + 1 : ℝ) ^ 2
  have hArc (n : ℕ) : Tendsto (fun r =>
      2 * (schwingerProperTimeUpperArc b m (schwingerProperTimePole b n) r).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (b ^ 2 / (4 * Real.pi ^ 3) * term n)) := by
    have h := (schwinger_proper_time_arc_limit b m hb n).const_mul 2
    have hn : 0 < (n + 1 : ℝ) := by positivity
    have hExp : -m ^ 2 * schwingerProperTimePole b n =
        -(n + 1 : ℝ) * Real.pi * m ^ 2 / b := by
      dsimp only [schwingerProperTimePole]
      ring
    have hEq : (2 : ℝ) * (Real.pi * (Real.exp (-m ^ 2 * schwingerProperTimePole b n) /
        (8 * Real.pi ^ 2 * schwingerProperTimePole b n ^ 2))) =
        b ^ 2 / (4 * Real.pi ^ 3) * term n := by
      rw [hExp]
      dsimp only [schwingerProperTimePole, term]
      field_simp [hb.ne', hn.ne', Real.pi_ne_zero] <;> ring
    exact hEq ▸ h
  have hSum : Tendsto (fun r => ∑ n ∈ Finset.range N,
      2 * (schwingerProperTimeUpperArc b m (schwingerProperTimePole b n) r).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ n ∈ Finset.range N, b ^ 2 / (4 * Real.pi ^ 3) * term n)) :=
    tendsto_finsetSum (Finset.range N) (fun n _ => hArc n)
  have hTarget : (∑ n ∈ Finset.range N, b ^ 2 / (4 * Real.pi ^ 3) * term n) =
      b ^ 2 / (4 * Real.pi ^ 3) * ∑ n ∈ Finset.range N, term n := by
    rw [Finset.mul_sum]
  rw [hTarget] at hSum
  apply hSum.congr'
  exact Filter.Eventually.of_forall fun r => by
    simp only [schwingerProperTimeContour, Complex.add_im, Complex.im_sum,
      schwinger_proper_time_real_segment, zero_add, add_zero, Finset.mul_sum]

/-- The pole-count limit exists and gives the stated causal imaginary
action density, with the normalized spinor Schwinger coefficient. -/
theorem schwinger_causal_proper_time_decay (b m δ : ℝ) (hb : 0 < b) :
    Tendsto (fun N : ℕ => limUnder (𝓝[>] (0 : ℝ))
      (fun r => 2 * (schwingerProperTimeContour b m δ r N).im))
      atTop (𝓝 (schwingerCausalProperTimeDecay b m δ)) ∧
    schwingerCausalProperTimeDecay b m δ =
      b ^ 2 / (4 * Real.pi ^ 3) * ∑' n : ℕ,
        Real.exp (-(n + 1 : ℝ) * Real.pi * m ^ 2 / b) / (n + 1 : ℝ) ^ 2 := by
  let term (n : ℕ) := Real.exp (-(n + 1 : ℝ) * Real.pi * m ^ 2 / b) / (n + 1 : ℝ) ^ 2
  have hTerm : Summable term := by
    have hBase : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    refine .of_nonneg_of_le (g := term) (f := fun n : ℕ => 1 / (n + 1 : ℝ) ^ 2)
      (fun n => by dsimp [term]; positivity) (fun n => ?_) ?_
    · dsimp [term]
      gcongr
      apply Real.exp_le_one_iff.mpr
      have hn : 0 ≤ (n + 1 : ℝ) := by positivity
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) Real.pi_pos.le)
          (sq_nonneg m)) hb.le
    · simpa using (summable_nat_add_iff 1).2 hBase
  have hFinite (N : ℕ) : limUnder (𝓝[>] (0 : ℝ))
      (fun r => 2 * (schwingerProperTimeContour b m δ r N).im) =
      b ^ 2 / (4 * Real.pi ^ 3) * ∑ n ∈ Finset.range N, term n :=
    (schwinger_proper_time_cutoff_imaginary b m δ hb N).limUnder_eq
  have h := hTerm.hasSum.tendsto_sum_nat.const_mul (b ^ 2 / (4 * Real.pi ^ 3))
  have hLimit : Tendsto (fun N : ℕ => limUnder (𝓝[>] (0 : ℝ))
      (fun r => 2 * (schwingerProperTimeContour b m δ r N).im)) atTop
      (𝓝 (b ^ 2 / (4 * Real.pi ^ 3) * ∑' n, term n)) :=
    h.congr' (Filter.Eventually.of_forall fun N => (hFinite N).symm)
  have hValue : schwingerCausalProperTimeDecay b m δ =
      b ^ 2 / (4 * Real.pi ^ 3) * ∑' n, term n := hLimit.limUnder_eq
  exact ⟨hValue.symm ▸ hLimit, hValue⟩

open Coelestis.ExcitedStates

/-- Exact negative-band preparation has a global normalized Dirac
solution for every longitudinal momentum and positive transverse mass. -/
theorem schwinger_switched_prepared_mode (b k M : ℝ) (hb : 0 < b) (hM : 0 < M) :
    ∃ u v : ℝ → ℂ, IsSchwingerDiracMode b k M u v ∧
      (∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1) ∧
      schwingerPositiveEnergyWeight k M (u 0) (v 0) = 0 := by
  let E := Real.sqrt (k ^ 2 + M ^ 2)
  let d := Real.sqrt (M ^ 2 + (E + k) ^ 2)
  let x : ℝ := M / d
  let y : ℝ := -(E + k) / d
  have hE0 : 0 < k ^ 2 + M ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg k) (sq_pos_of_pos hM)
  have hd0 : 0 < M ^ 2 + (E + k) ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hM) (sq_nonneg _)
  have hE : 0 < E := Real.sqrt_pos.2 hE0
  have hd : 0 < d := Real.sqrt_pos.2 hd0
  have hEsq : E ^ 2 = k ^ 2 + M ^ 2 := Real.sq_sqrt hE0.le
  have hdsq : d ^ 2 = M ^ 2 + (E + k) ^ 2 := Real.sq_sqrt hd0.le
  have hUnit : Complex.normSq (x : ℂ) + Complex.normSq (y : ℂ) = 1 := by
    simp only [Complex.normSq_ofReal, x, y]
    calc
      _ = (M ^ 2 + (E + k) ^ 2) / d ^ 2 := by field_simp [hd.ne'] <;> ring
      _ = 1 := by rw [← hdsq, div_self (pow_ne_zero _ hd.ne')]
  have hZero : schwingerPositiveEnergyWeight k M (x : ℂ) (y : ℂ) = 0 := by
    have hFactor : (E - k) * (E + k) = M ^ 2 := by nlinarith only [hEsq]
    have hNum : (E + k) * M ^ 2 + (E - k) * (E + k) ^ 2 -
        2 * M ^ 2 * (E + k) = 0 := by
      calc
        _ = (E + k) * ((E - k) * (E + k) - M ^ 2) := by ring
        _ = 0 := by rw [hFactor, sub_self, mul_zero]
    have hCross : (starRingEnd ℂ (x : ℂ) * (y : ℂ)).re = x * y := by
      rw [show starRingEnd ℂ (x : ℂ) = (x : ℂ) from Complex.conj_ofReal x,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    change ((1 + k / E) * Complex.normSq (x : ℂ) +
      (1 - k / E) * Complex.normSq (y : ℂ)) / 2 +
        (M / E) * (starRingEnd ℂ (x : ℂ) * (y : ℂ)).re = 0
    rw [hCross]
    simp only [Complex.normSq_ofReal, x, y]
    rw [show 1 + k / E = (E + k) / E by field_simp [hE.ne'],
      show 1 - k / E = (E - k) / E by field_simp [hE.ne']]
    calc
      _ = ((E + k) * M ^ 2 + (E - k) * (E + k) ^ 2 -
          2 * M ^ 2 * (E + k)) / (2 * E * d ^ 2) := by
        field_simp [hE.ne', hd.ne'] <;> ring
      _ = 0 := by rw [hNum, zero_div]
  obtain ⟨f, g, hSol, hf, hg⟩ :=
    landauZener_exists_solution (hbar := 1) (alpha := 2 * b) (V := M)
      one_ne_zero (by positivity) (k / b) (x : ℂ) (y : ℂ)
  let u (t : ℝ) := f (t + k / b)
  let v (t : ℝ) := g (t + k / b)
  have hMode : IsSchwingerDiracMode b k M u v := by
    intro t
    have hShift : HasDerivAt (fun s : ℝ => s + k / b) 1 t :=
      (hasDerivAt_id t).add_const (k / b)
    have hMomentum : (↑(2 * b) : ℂ) * (↑(t + k / b) : ℂ) / 2 = ↑(k + b * t) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div]
      congr 1
      field_simp [hb.ne'] <;> ring
    obtain ⟨hF, hG⟩ := hSol (t + k / b)
    simpa only [u, v, Function.comp_def, one_smul, Complex.ofReal_one, div_one, hMomentum]
      using And.intro (hF.scomp t hShift) (hG.scomp t hShift)
  refine ⟨u, v, hMode, fun t => ?_, ?_⟩
  · have h := landauZener_norm_conserved hSol (k / b) (t + k / b)
    simpa only [u, v, Complex.sq_norm, hf, hg, hUnit] using h
  · simpa only [u, v, zero_add, hf, hg] using hZero

/-- Choose global Dirac modes in the exact negative-energy state at pulse
start. The normalized finite switched products of those modes along a
cofinal diagonal have the same log loss as twice the causal imaginary
action density. -/
theorem schwinger_switched_transverse_proper_time (b m δ : ℝ) (hb : 0 < b) (hm : 0 < m)
    (mesh : ℕ → Finset (ℤ × ℤ)) (L T r : ℕ → ℕ → ℝ) (Npos Nneg : ℕ → ℕ → ℕ)
    (hL : ∀ n s, 0 < L n s) (hT : ∀ n s, 0 < T n s)
    (hr : ∀ n s, 0 < r n s) (hWidth : ∀ n s, 2 * r n s ≤ T n s)
    (hSchedules : ∀ n, Tendsto (L n) atTop atTop ∧ Tendsto (T n) atTop atTop ∧
      Tendsto (r n) atTop atTop ∧ Tendsto (fun s => r n s / T n s) atTop (𝓝 0) ∧
      Tendsto (fun s => (b * r n s) ^ 2 / T n s) atTop (𝓝 0) ∧
      Tendsto (fun s => L n s * T n s) atTop atTop)
    (hMesh : Tendsto (fun n => schwingerTransverseMeshReference b m n (mesh n)) atTop
      (𝓝 (b ^ 2 / (4 * Real.pi ^ 3) * ∑' j : ℕ,
        Real.exp (-(j + 1 : ℝ) * Real.pi * m ^ 2 / b) / (j + 1 : ℝ) ^ 2))) :
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n s (k : ℤ) => (2 * Real.pi / L n s) * (k : ℝ)
    (∀ n s j, j ∈ mesh n → 2 * M n j ≤ b * r n s) →
    ∃ (u v : ℕ → ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ) (stage : ℕ → ℕ),
      (∀ n s j k, IsSchwingerDiracMode b (p n s k) (M n j) (u n s j k) (v n s j k) ∧
        (∀ t, Complex.normSq (u n s j k t) + Complex.normSq (v n s j k t) = 1) ∧
        schwingerPositiveEnergyWeight (p n s k) (M n j) (u n s j k 0) (v n s j k 0) = 0) ∧
      Tendsto stage atTop atTop ∧
      Tendsto (fun n => L n (stage n)) atTop atTop ∧
      Tendsto (fun n => T n (stage n)) atTop atTop ∧
      Tendsto (fun n => r n (stage n)) atTop atTop ∧
      Tendsto (fun n => schwingerSwitchedMeshRate b m (L n (stage n)) (T n (stage n)) (r n (stage n))
        (Npos n (stage n)) (Nneg n (stage n)) n (mesh n) (u n (stage n)) (v n (stage n))) atTop
        (𝓝 (schwingerCausalProperTimeDecay b m δ)) := by
  dsimp only
  intro hGap
  let M (n : ℕ) (j : ℤ × ℤ) := Real.sqrt (m ^ 2 +
    (schwingerTransverseCellPoint n j).1 ^ 2 + (schwingerTransverseCellPoint n j).2 ^ 2)
  let p (n s : ℕ) (k : ℤ) := (2 * Real.pi / L n s) * (k : ℝ)
  have hPrepared (n s : ℕ) (j : ℤ × ℤ) (k : ℤ) :
      ∃ u v : ℝ → ℂ, IsSchwingerDiracMode b (p n s k) (M n j) u v ∧
        (∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1) ∧
        schwingerPositiveEnergyWeight (p n s k) (M n j) (u 0) (v 0) = 0 :=
    schwinger_switched_prepared_mode b (p n s k) (M n j) hb (by dsimp [M]; positivity)
  choose u v hu using hPrepared
  have hDiagonal := schwinger_switched_transverse_product_diagonal b m hb hm mesh L T r Npos Nneg u v
    hL hT hr hWidth hSchedules hMesh
  obtain ⟨stage, hs, hLs, hTs, hrs, hLimit⟩ := hDiagonal (by
    intro n j hj
    exact ⟨fun s => hGap n s j hj,
      fun s k _ => (hu n s j k).1,
      fun s k _ => (hu n s j k).2.1,
      fun s k _ => (hu n s j k).2.2⟩)
  rw [(schwinger_causal_proper_time_decay b m δ hb).2]
  exact ⟨u, v, stage, hu, hs, hLs, hTs, hrs, hLimit⟩

end Coelestis.QuantumFieldTheory
