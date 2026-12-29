import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MK-12 · Curvature first variation of a nonaxisymmetric radial graph

Use the local sphere chart (x, y, √(1 − x² − y²)) at the north pole. The
two chart directions are orthonormal there and the first derivatives of
the sphere metric vanish there. The perturbation h is C² at the chart
origin. The outward curvature is the sum of the principal curvatures,
with value 2/R on a sphere of radius R > 0.

Directional derivatives give the surface jets, with the mixed second
derivative recovered by polarization. Contracting the second fundamental
form with the inverse first fundamental form and differentiating at the
sphere gives −(2h + Δ_S h)/R². This is the curvature contribution to
the linearized Gibbs–Thomson condition. The moving-boundary diffusion
problem and spherical-harmonic completeness remain separate steps.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix Topology

namespace Coelestis.Microstructure

/-- The radial graph restricted to a straight line through the sphere chart origin. -/
noncomputable def mullinsSekerkaRadialChartLine (ρ : ℝ → ℝ) (x y v : ℝ) : Fin 3 → ℝ :=
  ![ρ v * (v * x), ρ v * (v * y), ρ v * Real.sqrt (1 - (x ^ 2 + y ^ 2) * v ^ 2)]

/-- The outward curvature trace of a surface jet. The Gram determinant is the squared
length of the cross product, so the trace uses its length cubed in the denominator. -/
noncomputable def mullinsSekerkaSurfaceJetCurvature
    (u v uu uv vv : Fin 3 → ℝ) : ℝ :=
  let n := u ⨯₃ v
  ((v ⬝ᵥ v) * (-(n ⬝ᵥ uu)) - 2 * (u ⬝ᵥ v) * (-(n ⬝ᵥ uv)) +
    (u ⬝ᵥ u) * (-(n ⬝ᵥ vv))) / (Real.sqrt (n ⬝ᵥ n)) ^ 3

/-- Curvature expressed in the radial jet: value s, first derivatives p and q, and
second derivatives a, b, c in the orthonormal frame at the chart origin. -/
noncomputable def mullinsSekerkaRadialJetCurvature (s p q a b c : ℝ) : ℝ :=
  mullinsSekerkaSurfaceJetCurvature ![s, 0, p] ![0, s, q]
    ![2 * p, 0, a - s] ![q, p, b] ![0, 2 * q, c - s]

/-- The curvature of the actual radial chart computed from its directional derivatives. -/
noncomputable def mullinsSekerkaRadialChartCurvature (ρ : ℝ → ℝ → ℝ) : ℝ :=
  let D (n : ℕ) (x y : ℝ) (i : Fin 3) := iteratedDeriv n
    (fun v => mullinsSekerkaRadialChartLine (fun w => ρ (w * x) (w * y)) x y v i) 0
  mullinsSekerkaSurfaceJetCurvature (D 1 1 0) (D 1 0 1) (D 2 1 0)
    (fun i => (D 2 1 1 i - D 2 1 0 i - D 2 0 1 i) / 2) (D 2 0 1)

/-- The first and second surface jets along any line in the sphere chart. -/
theorem mullinsSekerka_radial_chart_line_jets (ρ : ℝ → ℝ) (x y : ℝ)
    (hρ : ContDiffAt ℝ 2 ρ 0) :
    (fun i => iteratedDeriv 1 (fun v => mullinsSekerkaRadialChartLine ρ x y v i) 0) =
      ![ρ 0 * x, ρ 0 * y, deriv ρ 0] ∧
    (fun i => iteratedDeriv 2 (fun v => mullinsSekerkaRadialChartLine ρ x y v i) 0) =
      ![2 * deriv ρ 0 * x, 2 * deriv ρ 0 * y,
        iteratedDeriv 2 ρ 0 - ρ 0 * (x ^ 2 + y ^ 2)] := by
  let k : ℝ := x ^ 2 + y ^ 2
  let height (v : ℝ) := Real.sqrt (1 - k * v ^ 2)
  have hHeightZero : height 0 = 1 := by simp [height]
  have hParabola : ContinuousAt (fun v : ℝ => 1 - k * v ^ 2) 0 := by fun_prop
  have hPositive : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 - k * v ^ 2 :=
    continuousAt_const.eventually_lt hParabola (by simp)
  have hHeightDeriv (v : ℝ) (hv : 0 < 1 - k * v ^ 2) :
      HasDerivAt height (-(k * v) / height v) v := by
    have hInner : HasDerivAt (fun w : ℝ => 1 - k * w ^ 2) (-(2 * k * v)) v := by
      apply (((hasDerivAt_pow 2 v).const_mul k).const_sub (1 : ℝ)).congr_deriv
      norm_num <;> ring
    apply (hInner.sqrt hv.ne').congr_deriv
    change -(2 * k * v) / (2 * height v) = -(k * v) / height v
    have hNonzero : height v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
    field_simp
  have hHeightFirst : HasDerivAt height 0 0 := by
    simpa using hHeightDeriv 0 (by simp)
  have hHeightDerivNear : deriv height =ᶠ[𝓝 (0 : ℝ)] fun v => -(k * v) / height v := by
    filter_upwards [hPositive] with v hv
    exact (hHeightDeriv v hv).deriv
  have hHeightSecond : HasDerivAt (deriv height) (-k) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq _ hHeightDerivNear
    have hNumerator : HasDerivAt (fun v : ℝ => -(k * v)) (-k) 0 := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul k).fun_neg
    simpa [hHeightZero] using hNumerator.fun_div hHeightFirst (by simp [hHeightZero] :
      height 0 ≠ 0)
  have hHeightSmooth : ContDiffAt ℝ 2 height 0 := by
    exact ContDiffAt.sqrt (show ContDiffAt ℝ 2 (fun v : ℝ => 1 - k * v ^ 2) 0 by
      fun_prop) (by simp)
  have hFirstProduct (f : ℝ → ℝ) (hf : DifferentiableAt ℝ f 0) :
      iteratedDeriv 1 (fun v => ρ v * f v) 0 =
        deriv ρ 0 * f 0 + ρ 0 * deriv f 0 := by
    rw [iteratedDeriv_one, deriv_fun_mul (hρ.differentiableAt (by norm_num)) hf]
  have hSecondProduct (f : ℝ → ℝ) (hf : ContDiffAt ℝ 2 f 0) :
      iteratedDeriv 2 (fun v => ρ v * f v) 0 =
        ρ 0 * iteratedDeriv 2 f 0 + 2 * deriv ρ 0 * deriv f 0 + iteratedDeriv 2 ρ 0 * f 0 := by
    rw [iteratedDeriv_fun_mul hρ hf]
    norm_num [Finset.sum_range_succ, iteratedDeriv_one]
  have hLinearFirst (z : ℝ) : deriv (fun v : ℝ => v * z) 0 = z := by
    exact ((hasDerivAt_id' (0 : ℝ)).mul_const z).deriv.trans (one_mul z)
  have hLinearSecond (z : ℝ) : iteratedDeriv 2 (fun v : ℝ => v * z) 0 = 0 := by
    rw [iteratedDeriv_mul_const_field]
    simp [iteratedDeriv_fun_id]
  have hHeightSecond' : iteratedDeriv 2 height 0 = -k := by
    rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
    exact hHeightSecond.deriv
  constructor <;> funext i <;> fin_cases i
  · change iteratedDeriv 1 (fun v => ρ v * (v * x)) 0 = _
    rw [hFirstProduct _ (by fun_prop), hLinearFirst]
    simp
  · change iteratedDeriv 1 (fun v => ρ v * (v * y)) 0 = _
    rw [hFirstProduct _ (by fun_prop), hLinearFirst]
    simp
  · change iteratedDeriv 1 (fun v => ρ v * height v) 0 = _
    rw [hFirstProduct _ hHeightFirst.differentiableAt, hHeightZero, hHeightFirst.deriv]
    simp
  · change iteratedDeriv 2 (fun v => ρ v * (v * x)) 0 = _
    rw [hSecondProduct _ (by fun_prop), hLinearFirst, hLinearSecond]
    simp
  · change iteratedDeriv 2 (fun v => ρ v * (v * y)) 0 = _
    rw [hSecondProduct _ (by fun_prop), hLinearFirst, hLinearSecond]
    simp
  · change iteratedDeriv 2 (fun v => ρ v * height v) 0 = _
    rw [hSecondProduct _ hHeightSmooth, hHeightZero, hHeightFirst.deriv, hHeightSecond']
    simp [k, sub_eq_add_neg] <;> ring

/-- Exact curvature in terms of the general radial jet at a positive radius. -/
theorem mullinsSekerka_radial_jet_curvature_eq (s p q a b c : ℝ) (hs : 0 < s) :
    mullinsSekerkaRadialJetCurvature s p q a b c =
      ((s ^ 2 + q ^ 2) * (s ^ 2 - s * a + 2 * p ^ 2) -
        2 * (p * q) * (2 * p * q - s * b) +
        (s ^ 2 + p ^ 2) * (s ^ 2 - s * c + 2 * q ^ 2)) /
      (s ^ 2 * (Real.sqrt (s ^ 2 + p ^ 2 + q ^ 2)) ^ 3) := by
  have hCross : (![s, 0, p] : Fin 3 → ℝ) ⨯₃ ![0, s, q] = ![-(p * s), -(s * q), s * s] := by
    rw [cross_apply]
    apply vec3_eq <;> simp
  unfold mullinsSekerkaRadialJetCurvature mullinsSekerkaSurfaceJetCurvature
  dsimp only
  rw [hCross]
  simp only [vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hSqrt : Real.sqrt (-(p * s) * -(p * s) + -(s * q) * -(s * q) + s * s * (s * s)) =
      s * Real.sqrt (s ^ 2 + p ^ 2 + q ^ 2) := by
    rw [show -(p * s) * -(p * s) + -(s * q) * -(s * q) + s * s * (s * s) =
      s ^ 2 * (s ^ 2 + p ^ 2 + q ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  rw [hSqrt]
  have hW : Real.sqrt (s ^ 2 + p ^ 2 + q ^ 2) ≠ 0 := by positivity
  field_simp [hs.ne', hW] <;> ring

private theorem radialJetCurvature_deriv (R h p q a b c : ℝ) (hR : 0 < R) :
    HasDerivAt (fun t => mullinsSekerkaRadialJetCurvature
      (R + t * h) (t * p) (t * q) (t * a) (t * b) (t * c))
      (-(2 * h + a + c) / R ^ 2) 0 := by
  let s (t : ℝ) := R + t * h
  let W (t : ℝ) := Real.sqrt (s t ^ 2 + (t * p) ^ 2 + (t * q) ^ 2)
  have hs : HasDerivAt s h 0 := by
    simpa [s] using ((hasDerivAt_id' (0 : ℝ)).mul_const h).const_add R
  have hLinear (k : ℝ) : HasDerivAt (fun t : ℝ => t * k) k 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const k
  have hWZero : W 0 = R := by simp [W, s, Real.sqrt_sq hR.le]
  have hSum : HasDerivAt (fun t => s t ^ 2 + (t * p) ^ 2 + (t * q) ^ 2) (2 * R * h) 0 := by
    apply (((hs.pow 2).add ((hLinear p).pow 2)).add ((hLinear q).pow 2)).congr_deriv
    simp [s, mul_left_comm, mul_comm]
  have hW : HasDerivAt W h 0 := by
    apply (hSum.sqrt (by simp [s, hR.ne'])).congr_deriv
    change 2 * R * h / (2 * W 0) = h
    rw [hWZero]
    field_simp [hR.ne'] <;> ring
  have hLeft := ((hs.pow 2).sub (hs.mul (hLinear a))).add (((hLinear p).pow 2).const_mul 2)
  have hMixed := (((hLinear p).mul (hLinear q)).const_mul 2).sub (hs.mul (hLinear b))
  have hRight := ((hs.pow 2).sub (hs.mul (hLinear c))).add (((hLinear q).pow 2).const_mul 2)
  have hNumerator := ((((hs.pow 2).add ((hLinear q).pow 2)).mul hLeft).sub
    ((((hLinear p).mul (hLinear q)).const_mul 2).mul hMixed)).add
    (((hs.pow 2).add ((hLinear p).pow 2)).mul hRight)
  have hDenominator := (hs.pow 2).mul (hW.pow 3)
  have hNonzero : (s 0) ^ 2 * (W 0) ^ 3 ≠ 0 := by simp [s, hWZero, hR.ne']
  have hQuotient := hNumerator.div hDenominator hNonzero
  refine (hQuotient.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
      hWZero, s, zero_mul, mul_zero, add_zero, sub_zero, zero_add,
      zero_pow (by decide : 2 ≠ 0), show (2 : ℕ) - 1 = 1 by decide,
      show (3 : ℕ) - 1 = 2 by decide, pow_one, Nat.cast_ofNat]
    field_simp [hR.ne'] <;> ring
  · filter_upwards [continuousAt_const.eventually_lt hs.continuousAt (by simpa [s] using hR)]
      with t ht
    simpa only [Pi.div_apply, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
      s, W, mul_assoc] using
      mullinsSekerka_radial_jet_curvature_eq (s t) (t * p) (t * q) (t * a) (t * b) (t * c) ht

private theorem radialDirectionalDeriv (h : ℝ → ℝ → ℝ) (x y : ℝ)
    (hSmooth : ContDiffAt ℝ 2 (Function.uncurry h) (0, 0)) :
    deriv (fun v => h (v * x) (v * y)) 0 = fderiv ℝ (Function.uncurry h) (0, 0) (x, y) := by
  let line (v : ℝ) := (v * x, v * y)
  have hLine : HasDerivAt line (x, y) 0 := by
    simpa only [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const x).prodMk
        ((hasDerivAt_id' (0 : ℝ)).mul_const y))
  have hAtLine : HasFDerivAt (Function.uncurry h) (fderiv ℝ (Function.uncurry h) (0, 0))
      (line 0) := by
    simpa only [line, zero_mul] using (hSmooth.differentiableAt (by norm_num)).hasFDerivAt
  have hDeriv := (hAtLine.comp_hasDerivAt 0 hLine).deriv
  simpa only [Function.comp_def, Function.uncurry, line] using hDeriv

set_option maxHeartbeats 600000 in
/-- The geometric curvature first variation for an arbitrary C² scalar
perturbation, with the spherical Laplacian evaluated in the orthonormal chart. -/
theorem mullinsSekerka_radial_chart_curvature_deriv (R : ℝ) (h : ℝ → ℝ → ℝ)
    (hR : 0 < R) (hSmooth : ContDiffAt ℝ 2 (Function.uncurry h) (0, 0)) :
    HasDerivAt
      (fun t => mullinsSekerkaRadialChartCurvature (fun x y => R + t * h x y))
      (-(2 * h 0 0 + iteratedDeriv 2 (fun v => h v 0) 0 +
        iteratedDeriv 2 (fun v => h 0 v) 0) / R ^ 2) 0 := by
  let p := deriv (fun v => h v 0) 0
  let q := deriv (fun v => h 0 v) 0
  let a := iteratedDeriv 2 (fun v => h v 0) 0
  let c := iteratedDeriv 2 (fun v => h 0 v) 0
  let b := (iteratedDeriv 2 (fun v => h v v) 0 - a - c) / 2
  apply (radialJetCurvature_deriv R (h 0 0) p q a b c hR).congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun t => ?_
  let s := R + t * h 0 0
  let D (n : ℕ) (x y : ℝ) (i : Fin 3) := iteratedDeriv n
    (fun v => mullinsSekerkaRadialChartLine (fun w => R + t * h (w * x) (w * y)) x y v i) 0
  have hLineJets (x y : ℝ) :
      D 1 x y = ![s * x, s * y, t * deriv (fun v => h (v * x) (v * y)) 0] ∧
      D 2 x y = ![2 * (t * deriv (fun v => h (v * x) (v * y)) 0) * x,
        2 * (t * deriv (fun v => h (v * x) (v * y)) 0) * y,
        t * iteratedDeriv 2 (fun v => h (v * x) (v * y)) 0 - s * (x ^ 2 + y ^ 2)] := by
    have hLine : ContDiffAt ℝ 2 (fun v => h (v * x) (v * y)) 0 := by
      have hMap : ContDiffAt ℝ 2 (fun v : ℝ => (v * x, v * y)) 0 := by fun_prop
      exact (show ContDiffAt ℝ 2 (Function.uncurry h) ((fun v : ℝ => (v * x, v * y)) 0) by
        simpa using hSmooth).comp 0 hMap
    have hRadius : ContDiffAt ℝ 2 (fun v => R + t * h (v * x) (v * y)) 0 :=
      contDiffAt_const.add (contDiffAt_const.mul hLine)
    have hDeriv (n : ℕ) (hn : 0 < n) :
        iteratedDeriv n (fun v => R + t * h (v * x) (v * y)) 0 =
          t * iteratedDeriv n (fun v => h (v * x) (v * y)) 0 := by
      rw [iteratedDeriv_const_add hn, iteratedDeriv_const_mul_field]
    have hFirst := hDeriv 1 (by decide)
    simp only [iteratedDeriv_one] at hFirst
    simpa only [D, s, zero_mul, hFirst, hDeriv 2 (by decide)] using
      mullinsSekerka_radial_chart_line_jets (fun v => R + t * h (v * x) (v * y)) x y hRadius
  obtain ⟨hx, hxx⟩ := hLineJets 1 0
  obtain ⟨hy, hyy⟩ := hLineJets 0 1
  have hDiagonal : deriv (fun v => h v v) 0 = p + q := by
    have hSum : ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) := by
      ext <;> norm_num
    calc
      deriv (fun v => h v v) 0 = fderiv ℝ (Function.uncurry h) (0, 0) (1, 1) := by
        simpa only [mul_one] using radialDirectionalDeriv h 1 1 hSmooth
      _ = p + q := by
        have hp : p = fderiv ℝ (Function.uncurry h) (0, 0) (1, 0) := by
          simpa only [p, mul_one, mul_zero] using radialDirectionalDeriv h 1 0 hSmooth
        have hq : q = fderiv ℝ (Function.uncurry h) (0, 0) (0, 1) := by
          simpa only [q, mul_one, mul_zero] using radialDirectionalDeriv h 0 1 hSmooth
        rw [hSum, map_add, hp, hq]
  have hxy := (hLineJets 1 1).2
  change mullinsSekerkaSurfaceJetCurvature (D 1 1 0) (D 1 0 1) (D 2 1 0)
    (fun i => (D 2 1 1 i - D 2 1 0 i - D 2 0 1 i) / 2) (D 2 0 1) =
    mullinsSekerkaRadialJetCurvature s (t * p) (t * q) (t * a) (t * b) (t * c)
  rw [hx, hy, hxx, hyy, hxy]
  unfold mullinsSekerkaRadialJetCurvature
  simp only [p, q, a, c, mul_zero, mul_one, zero_pow (by decide : 2 ≠ 0), one_pow,
    zero_add, add_zero]
  congr 1
  funext i
  fin_cases i <;> simp [hDiagonal, p, q, b, a, c] <;> ring

end Coelestis.Microstructure
