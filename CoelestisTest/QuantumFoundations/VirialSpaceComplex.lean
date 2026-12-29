import Coelestis.QuantumFoundations.VirialSpaceComplex
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # QM-05 · Combined flux regressions

A harmonic-oscillator eigenstate with phase (1+i) tests the hypotheses with
both components nonzero and nonzero kinetic energy. Its combined flux and
flux derivative vanish. The second check evaluates a nonzero flux component
at the origin in dimension two. -/

set_option autoImplicit false

namespace CoelestisTest.QuantumFoundations.VirialSpaceComplexTest

open MeasureTheory Coelestis.QuantumFoundations

private noncomputable def u (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 2)
private noncomputable def u' (x : ℝ) : ℝ := -x * u x
private noncomputable def u'' (x : ℝ) : ℝ := (x ^ 2 - 1) * u x
private noncomputable def V (x : ℝ) : ℝ := x ^ 2 / 2

private noncomputable def phase : ℝ →L[ℝ] ℂ :=
  ContinuousLinearMap.toSpanSingleton ℝ (1 + Complex.I)

private theorem phase_re (a : ℝ) : (phase a).re = a := by
  simp [phase, Complex.real_smul, Complex.mul_re]

private theorem phase_im (a : ℝ) : (phase a).im = a := by
  simp [phase, Complex.real_smul, Complex.mul_im]

private theorem phase_norm_sq (a : ℝ) : ‖phase a‖ ^ 2 = 2 * a ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, phase_re, phase_im]
  ring

private theorem hu (x : ℝ) : HasDerivAt u (u' x) x := by
  have h := (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).neg.div_const 2).exp
  have hf : u = fun y => Real.exp (-(y * y) / 2) := by funext y; unfold u; rw [sq]
  have hd : u' x = Real.exp (-(x * x) / 2) * (-(1 * x + x * 1) / 2) := by
    unfold u' u
    rw [sq]
    ring
  rw [hf, hd]
  exact h

private theorem hu' (x : ℝ) : HasDerivAt u' (u'' x) x := by
  have h := (hasDerivAt_id' x).neg.mul (hu x)
  have hf : u' = fun y => -y * u y := rfl
  have hd : u'' x = -1 * u x + -x * u' x := by
    unfold u'' u'
    ring
  rw [hf, hd]
  exact h

private theorem hV (x : ℝ) : HasDerivAt V x x := by
  have h := ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2
  have hf : V = fun y => y * y / 2 := by funext y; unfold V; ring
  rw [hf]
  convert h using 1
  ring

private noncomputable abbrev b : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ

private noncomputable def ψ (x : ℝ) : ℂ := phase (u x)
private noncomputable def Du (x : ℝ) : ℝ →L[ℝ] ℝ := u' x • ContinuousLinearMap.id ℝ ℝ
private noncomputable def Dψ (x : ℝ) : ℝ →L[ℝ] ℂ := phase.comp (Du x)
private noncomputable def DV (x : ℝ) : ℝ →L[ℝ] ℝ := x • ContinuousLinearMap.id ℝ ℝ
private noncomputable def D2u (x : ℝ) : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (u'' x • ContinuousLinearMap.id ℝ ℝ)
private noncomputable def D2ψ (x : ℝ) : ℝ →L[ℝ] ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ ℝ ℝ ℂ phase).comp (D2u x)

private theorem toSpanSingleton_eq (a : ℝ) :
    ContinuousLinearMap.toSpanSingleton ℝ a = a • ContinuousLinearMap.id ℝ ℝ := by
  ext
  simp

private theorem hψ (x : ℝ) : HasFDerivAt ψ (Dψ x) x := by
  have h := (hu x).hasFDerivAt
  rw [toSpanSingleton_eq] at h
  exact phase.comp_hasFDerivAt h

private theorem hDψ (x : ℝ) : HasFDerivAt Dψ (D2ψ x) x := by
  have h : HasFDerivAt Du (D2u x) x :=
    ((hu' x).smul_const (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt
  exact (ContinuousLinearMap.compL ℝ ℝ ℝ ℂ phase).comp_hasFDerivAt h

private theorem hVF (x : ℝ) : HasFDerivAt V (DV x) x := by
  have h := (hV x).hasFDerivAt
  rwa [toSpanSingleton_eq] at h

private theorem hEigen (x : ℝ) :
    -((1 / 2 : ℝ) : ℂ) * ∑ i, D2ψ x (b i) (b i) + (V x : ℂ) * ψ x =
      ((1 / 2 : ℝ) : ℂ) * ψ x := by
  apply Complex.ext <;>
    simp [D2ψ, D2u, ψ, Complex.mul_re, Complex.mul_im, phase_re, phase_im, V, u''] <;> ring

private theorem flux_zero (x : ℝ) : virialFluxComplex b (1 / 2) (1 / 2) ψ V Dψ () x = 0 := by
  simp [virialFluxComplex, virialFlux, ψ, Dψ, Du, phase_re, phase_im, V, u']
  ring

private theorem fluxPartial_zero (x : ℝ) :
    virialFluxPartialComplex b (1 / 2) (1 / 2) ψ V Dψ DV D2ψ () x = 0 := by
  simp [virialFluxPartialComplex, virialFluxPartial, ψ, Dψ, Du, DV, D2ψ, D2u,
    phase_re, phase_im, V, u', u'']
  ring

private theorem u_sq (x : ℝ) : u x ^ 2 = Real.exp (-x ^ 2) := by
  unfold u
  rw [← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem integrable_oscillator : Integrable fun x : ℝ => 2 * (x ^ 2 * Real.exp (-x ^ 2)) := by
  have h : Integrable fun x : ℝ => x ^ 2 * Real.exp (-x ^ 2) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := 2) (by norm_num)
  exact h.const_mul 2

/-- The phase-rotated harmonic state satisfies the hypotheses with finite
nonzero kinetic energy. -/
example : 2 * ((1 / 2 : ℝ) * ∫ x, ∑ i, ‖Dψ x (b i)‖ ^ 2) =
    ∫ x, DV x x * ‖ψ x‖ ^ 2 := by
  refine virial_space_complex volume b (1 / 2) (1 / 2) ψ V Dψ DV D2ψ
    hψ hDψ hVF hEigen ?_ ?_ (fun i => ?_) (fun i => ?_)
  · refine integrable_oscillator.congr (Filter.Eventually.of_forall fun x => ?_)
    have hd : Dψ x (b ()) = phase (u' x) := by
      change phase (Du x (b ())) = _
      congr 1
      simp [Du]
    change 2 * (x ^ 2 * Real.exp (-x ^ 2)) = ∑ i : Unit, ‖Dψ x (b i)‖ ^ 2
    rw [Fintype.sum_unique]
    change 2 * (x ^ 2 * Real.exp (-x ^ 2)) = ‖Dψ x (b ())‖ ^ 2
    rw [hd, phase_norm_sq, u', mul_pow, neg_sq, u_sq]
  · refine integrable_oscillator.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [DV, ψ, phase_norm_sq, u_sq]
    ring
  · cases i
    rw [show virialFluxComplex b (1 / 2) (1 / 2) ψ V Dψ () = fun _ => 0 from funext flux_zero]
    exact integrable_zero _ _ _
  · cases i
    rw [show virialFluxPartialComplex b (1 / 2) (1 / 2) ψ V Dψ DV D2ψ () =
      fun _ => 0 from funext fluxPartial_zero]
    exact integrable_zero _ _ _

/-- A two-dimensional flux with both real and imaginary contributions. -/
example :
    let b₂ := EuclideanSpace.basisFun (Fin 2) ℝ
    let L := phase.comp (innerSL ℝ (b₂ 0))
    virialFluxComplex b₂ 1 0 (fun x => phase (1 + inner ℝ (b₂ 0) x)) (fun _ => 0)
      (fun _ => L) 0 0 = 4 := by
  norm_num [virialFluxComplex, virialFlux, phase_re, phase_im]

end CoelestisTest.QuantumFoundations.VirialSpaceComplexTest
