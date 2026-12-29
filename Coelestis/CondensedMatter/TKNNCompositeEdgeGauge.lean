import Coelestis.SolidElectronic.WannierContinuousChernObstruction
import MatrixSplitDSP.Foundations.JacobiDetDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CD-12 · Determinant edge gauges of a composite Bloch frame

For a rectangular orthonormal occupied frame on a momentum cell, the trace
Berry connection uses the positive imaginary-part convention of BS-57. Along
opposite edges, an entrywise C¹ unitary transition matrix shifts the
tangential connection by the derivative of a supplied real phase lift of its
determinant. The product rule, cyclicity of trace and Jacobi's formula give the
shift. Integrating the determinant's angular velocity also constructs a
real phase lift for each C¹ unitary transition. The frame is supplied.
-/

set_option autoImplicit false
namespace Coelestis.CondensedMatter

open Coelestis.SolidElectronic
open scoped Matrix

variable {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]

/-- Trace Berry connection obtained by summing over orbital and occupied indices. -/
noncomputable def tknnCompositeConnection (U : ℝ × ℝ → Matrix n r ℂ)
    (v k : ℝ × ℝ) : ℝ :=
  berrySectionConnection (fun p : n × r => fun q => U q p.1 p.2) v k

open MeasureTheory
open scoped BigOperators ComplexConjugate

omit [DecidableEq r] in
private theorem composite_connection_eq_trace (U : ℝ × ℝ → Matrix n r ℂ)
    (v k : ℝ × ℝ) :
    tknnCompositeConnection U v k =
      ((U k)ᴴ * Matrix.of (fun i j => fderiv ℝ (fun q => U q i j) k v)).trace.im := by
  unfold tknnCompositeConnection berrySectionConnection
  congr 1
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
  rfl

omit [DecidableEq r] in
private theorem composite_seam_deriv (L R : ℝ → Matrix n r ℂ) (G : ℝ → Matrix r r ℂ)
    (dL dR : Matrix n r ℂ) (dG : Matrix r r ℂ) (t : ℝ)
    (hL : ∀ i j, HasDerivAt (fun s => L s i j) (dL i j) t)
    (hR : ∀ i j, HasDerivAt (fun s => R s i j) (dR i j) t)
    (hdG : ∀ i j, HasDerivAt (fun s => G s i j) (dG i j) t)
    (hSeam : ∀ s, R s = L s * G s) :
    dR = dL * G t + L t * dG := by
  ext i j
  have hd : HasDerivAt (fun s => ∑ l, L s i l * G s l j)
      (∑ l, (dL i l * G t l j + L t i l * dG l j)) t :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => (hL i l).fun_mul (hdG l j))
  have hf : (fun s => ∑ l, L s i l * G s l j) = fun s => R s i j := by
    funext s
    rw [hSeam, Matrix.mul_apply]
  rw [hf] at hd
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
    (hR i j).unique hd

private theorem composite_phase_deriv (G : ℝ → Matrix r r ℂ) (dG : Matrix r r ℂ)
    (α : ℝ → ℝ) (t : ℝ)
    (hdG : ∀ i j, HasDerivAt (fun s => G s i j) (dG i j) t)
    (hUnit : (G t)ᴴ * G t = 1) (hα : ContDiff ℝ 1 α)
    (hDet : ∀ s, (G s).det = Complex.exp ((α s : ℂ) * Complex.I)) :
    ((G t)ᴴ * dG).trace = ((deriv α t : ℝ) : ℂ) * Complex.I := by
  have hInv : (G t)⁻¹ = (G t)ᴴ := Matrix.inv_eq_left_inv hUnit
  have hNonzero : (G t).det ≠ 0 := by rw [hDet t]; exact Complex.exp_ne_zero _
  have hJac := MatrixSplitDSP.hasDerivAt_det_inv_trace_entries hdG (isUnit_iff_ne_zero.mpr hNonzero)
  have hLift : HasDerivAt (fun s => Complex.exp ((α s : ℂ) * Complex.I))
      (Complex.exp ((α t : ℂ) * Complex.I) * (((deriv α t : ℝ) : ℂ) * Complex.I)) t :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hα.differentiable one_ne_zero t).hasDerivAt).mul_const Complex.I).cexp
  have hDetFun : (fun s => (G s).det) = fun s => Complex.exp ((α s : ℂ) * Complex.I) :=
    funext hDet
  rw [hDetFun, hDet t, hInv] at hJac
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hJac.unique hLift)

private theorem composite_seam_trace (L dL : Matrix n r ℂ) (G dG : Matrix r r ℂ)
    (hOrth : Lᴴ * L = 1) (hUnit : Gᴴ * G = 1) :
    ((L * G)ᴴ * (dL * G + L * dG)).trace = (Lᴴ * dL).trace + (Gᴴ * dG).trace := by
  have hUnit' : G * Gᴴ = 1 := mul_eq_one_comm.mp hUnit
  rw [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.trace_add]
  have hFrame : (Gᴴ * Lᴴ * (dL * G)).trace = (Lᴴ * dL).trace := calc
    _ = (Gᴴ * (Lᴴ * dL) * G).trace := by simp only [Matrix.mul_assoc]
    _ = (G * Gᴴ * (Lᴴ * dL)).trace := Matrix.trace_mul_cycle _ _ _
    _ = _ := by rw [hUnit', Matrix.one_mul]
  have hTransition : (Gᴴ * Lᴴ * (L * dG)).trace = (Gᴴ * dG).trace := calc
    _ = (Gᴴ * ((Lᴴ * L) * dG)).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hOrth, Matrix.one_mul]
  rw [hFrame, hTransition]

private theorem composite_connection_shift (U : ℝ × ℝ → Matrix n r ℂ)
    (G : ℝ → Matrix r r ℂ) (α : ℝ → ℝ) (k₀ k₁ : ℝ → ℝ × ℝ)
    (v : ℝ × ℝ) (t : ℝ)
    (hU : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hOrth : (U (k₀ t))ᴴ * U (k₀ t) = 1)
    (hG : ∀ i j, ContDiff ℝ 1 (fun s => G s i j))
    (hUnit : (G t)ᴴ * G t = 1)
    (hα : ContDiff ℝ 1 α)
    (hSeam : ∀ s, U (k₁ s) = U (k₀ s) * G s)
    (hDet : ∀ s, (G s).det = Complex.exp ((α s : ℂ) * Complex.I))
    (hk₀ : HasDerivAt k₀ v t) (hk₁ : HasDerivAt k₁ v t) :
    tknnCompositeConnection U v (k₁ t) - tknnCompositeConnection U v (k₀ t) = deriv α t := by
  let D₀ : Matrix n r ℂ := Matrix.of fun i j => fderiv ℝ (fun q => U q i j) (k₀ t) v
  let D₁ : Matrix n r ℂ := Matrix.of fun i j => fderiv ℝ (fun q => U q i j) (k₁ t) v
  let dG : Matrix r r ℂ := Matrix.of fun i j => deriv (fun s => G s i j) t
  have h₀ (i : n) (j : r) : HasDerivAt (fun s => U (k₀ s) i j) (D₀ i j) t :=
    ((hU i j).differentiable (by decide) (k₀ t)).hasFDerivAt.comp_hasDerivAt t hk₀
  have h₁ (i : n) (j : r) : HasDerivAt (fun s => U (k₁ s) i j) (D₁ i j) t :=
    ((hU i j).differentiable (by decide) (k₁ t)).hasFDerivAt.comp_hasDerivAt t hk₁
  have hdG (i j : r) : HasDerivAt (fun s => G s i j) (dG i j) t :=
    ((hG i j).differentiable one_ne_zero t).hasDerivAt
  have hSeamDeriv : D₁ = D₀ * G t + U (k₀ t) * dG :=
    composite_seam_deriv (fun s => U (k₀ s)) (fun s => U (k₁ s)) G D₀ D₁ dG t h₀ h₁ hdG hSeam
  have hTrace : ((U (k₁ t))ᴴ * D₁).trace =
      ((U (k₀ t))ᴴ * D₀).trace + ((G t)ᴴ * dG).trace := by
    rw [hSeam t, hSeamDeriv]
    exact composite_seam_trace (U (k₀ t)) D₀ (G t) dG hOrth hUnit
  rw [composite_connection_eq_trace, composite_connection_eq_trace]
  change ((U (k₁ t))ᴴ * D₁).trace.im - ((U (k₀ t))ᴴ * D₀).trace.im = _
  rw [hTrace, Complex.add_im, composite_phase_deriv G dG α t hdG hUnit hα hDet,
    Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
    mul_zero, add_zero, add_sub_cancel_left]

/-- The right-minus-left tangential connection shift is the determinant phase derivative. -/
theorem tknn_composite_right_connection_shift (U : ℝ × ℝ → Matrix n r ℂ)
    (G : ℝ → Matrix r r ℂ) (α : ℝ → ℝ) (τ : ℝ)
    (hU : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hOrth : ∀ k, (U k)ᴴ * U k = 1)
    (hG : ∀ i j, ContDiff ℝ 1 (fun t => G t i j))
    (hUnit : ∀ t, (G t)ᴴ * G t = 1)
    (hα : ContDiff ℝ 1 α)
    (hSeam : ∀ t, U (τ, t) = U (0, t) * G t)
    (hDet : ∀ t, (G t).det = Complex.exp ((α t : ℂ) * Complex.I)) (y : ℝ) :
    tknnCompositeConnection U (0, 1) (τ, y) -
      tknnCompositeConnection U (0, 1) (0, y) = deriv α y := by
  exact composite_connection_shift U G α (fun t => (0, t)) (fun t => (τ, t))
    (0, 1) y hU (hOrth _) hG (hUnit y) hα hSeam hDet
    ((hasDerivAt_const y (0 : ℝ)).prodMk (hasDerivAt_id' y))
    ((hasDerivAt_const y τ).prodMk (hasDerivAt_id' y))

/-- The top-minus-bottom tangential connection shift is the determinant phase derivative. -/
theorem tknn_composite_top_connection_shift (U : ℝ × ℝ → Matrix n r ℂ)
    (G : ℝ → Matrix r r ℂ) (α : ℝ → ℝ) (τ : ℝ)
    (hU : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hOrth : ∀ k, (U k)ᴴ * U k = 1)
    (hG : ∀ i j, ContDiff ℝ 1 (fun t => G t i j))
    (hUnit : ∀ t, (G t)ᴴ * G t = 1)
    (hα : ContDiff ℝ 1 α)
    (hSeam : ∀ t, U (t, τ) = U (t, 0) * G t)
    (hDet : ∀ t, (G t).det = Complex.exp ((α t : ℂ) * Complex.I)) (x : ℝ) :
    tknnCompositeConnection U (1, 0) (x, τ) -
      tknnCompositeConnection U (1, 0) (x, 0) = deriv α x := by
  exact composite_connection_shift U G α (fun t => (t, 0)) (fun t => (t, τ))
    (1, 0) x hU (hOrth _) hG (hUnit x) hα hSeam hDet
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (0 : ℝ)))
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x τ))

/-- A C¹ unitary matrix path has a global C¹ real lift of its determinant phase. -/
theorem tknn_composite_det_phase_lift (G : ℝ → Matrix r r ℂ)
    (hG : ∀ i j, ContDiff ℝ 1 (fun t => G t i j))
    (hUnit : ∀ t, (G t)ᴴ * G t = 1) :
    ∃ α : ℝ → ℝ, ContDiff ℝ 1 α ∧ ∀ t, (G t).det = Complex.exp ((α t : ℂ) * Complex.I) := by
  let g (t : ℝ) := (G t).det
  have hg : ContDiff ℝ 1 g := by
    unfold g
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hG (σ i) i)
  have hProduct (t : ℝ) : conj (g t) * g t = 1 := by
    simpa only [g, starRingEnd_apply, Matrix.det_mul, Matrix.det_conjTranspose,
      Matrix.det_one] using
      congrArg Matrix.det (hUnit t)
  have hNorm (t : ℝ) : ‖g t‖ = 1 := by
    have hn := congrArg norm (hProduct t)
    simp only [norm_mul, Complex.norm_conj, norm_one] at hn
    exact (mul_self_eq_one_iff.mp hn).resolve_right
      (fun h => by linarith [norm_nonneg (g t)])
  -- Use the angular-velocity construction from the rank-one seam winding proof.
  let rate (t : ℝ) : ℝ := (conj (g t) * deriv g t).im
  have hRate : Continuous rate :=
    Complex.imCLM.continuous.comp
      ((Complex.conjCLE.continuous.comp hg.continuous).mul hg.continuous_deriv_one)
  let α (t : ℝ) : ℝ := (g 0).arg + ∫ s in (0 : ℝ)..t, rate s
  have hα (t : ℝ) : HasDerivAt α (rate t) t := by
    have hInt := intervalIntegral.integral_hasDerivAt_right (hRate.intervalIntegrable 0 t)
      (hRate.stronglyMeasurableAtFilter volume (nhds t)) hRate.continuousAt
    exact hInt.const_add _
  have hαSmooth : ContDiff ℝ 1 α := by
    refine contDiff_one_iff_deriv.mpr ⟨fun t => (hα t).differentiableAt, ?_⟩
    rwa [show deriv α = rate from funext fun t => (hα t).deriv]
  have hODE (t : ℝ) : deriv g t = (rate t : ℂ) * Complex.I * g t := by
    have hd := (hg.differentiable one_ne_zero t).hasDerivAt
    have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
    have hZero := (hc.fun_mul hd).deriv
    change deriv (fun s => conj (g s) * g s) t =
      conj (deriv g t) * g t + conj (g t) * deriv g t at hZero
    rw [show (fun s => conj (g s) * g s) = fun _ => (1 : ℂ) from funext hProduct,
      deriv_const] at hZero
    have hReal : (conj (g t) * deriv g t).re = 0 := by
      have he := congrArg Complex.re hZero
      simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.conj_re,
        Complex.conj_im] at he ⊢
      nlinarith
    have hPure : conj (g t) * deriv g t = (rate t : ℂ) * Complex.I := by
      simpa only [hReal, Complex.ofReal_zero, zero_add, rate] using
        (Complex.re_add_im (conj (g t) * deriv g t)).symm
    calc
      deriv g t = (conj (g t) * g t) * deriv g t := by rw [hProduct, one_mul]
      _ = (conj (g t) * deriv g t) * g t := by ring
      _ = _ := by rw [hPure]
  let f (t : ℝ) := Complex.exp (-((α t : ℂ) * Complex.I)) * g t
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have hInner := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hα t)).mul_const Complex.I
    have hd := (hInner.neg.cexp).fun_mul (hg.differentiable one_ne_zero t).hasDerivAt
    refine hd.congr_deriv ?_
    dsimp
    rw [hODE]
    ring
  have h₀ : Complex.exp ((α 0 : ℂ) * Complex.I) = g 0 := by
    simpa [α, hNorm 0] using Complex.norm_mul_exp_arg_mul_I (g 0)
  have hExp (t : ℝ) :
      Complex.exp ((α t : ℂ) * Complex.I) * Complex.exp (-((α t : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hf₀ : f 0 = 1 := by
    change Complex.exp (-((α 0 : ℂ) * Complex.I)) * g 0 = 1
    rw [← h₀, mul_comm, hExp]
  refine ⟨α, hαSmooth, fun t => ?_⟩
  have hft := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  rw [hf₀] at hft
  change g t = Complex.exp ((α t : ℂ) * Complex.I)
  calc
    g t = Complex.exp ((α t : ℂ) * Complex.I) * f t := by
      change g t = Complex.exp ((α t : ℂ) * Complex.I) *
        (Complex.exp (-((α t : ℂ) * Complex.I)) * g t)
      rw [← mul_assoc, hExp, one_mul]
    _ = _ := by rw [hft, mul_one]

end Coelestis.CondensedMatter
