import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Coelestis.QuantumFoundations.VirialSpace

/-! # Virial theorem in a finite-dimensional configuration space: test (QM-05, `virial_space`)

Witness: on `E = ℝ` with the one-element orthonormal basis and Lebesgue measure, the harmonic
ground state `ψ(x) = e^{−x²/2}` of `−½ ψ'' + (x²/2) ψ = ½ ψ` (`c = ½`, `E = ½`) satisfies all
hypotheses of `virial_space_homogeneous` with `k = 2`, written with Fréchet derivatives.
Known answer: the flux field `virialFlux` of this state vanishes identically, as does its partial
derivative `virialFluxPartial`. -/

set_option autoImplicit false

namespace CoelestisTest.QuantumFoundations.VirialSpaceTest

open MeasureTheory Coelestis.QuantumFoundations

private noncomputable def u (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 2)
private noncomputable def u' (x : ℝ) : ℝ := -x * Real.exp (-x ^ 2 / 2)
private noncomputable def u'' (x : ℝ) : ℝ := (x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)
private noncomputable def V₀ (x : ℝ) : ℝ := x ^ 2 / 2

private theorem hu (x : ℝ) : HasDerivAt u (u' x) x := by
  have h := (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).neg.div_const 2).exp
  have hf : u = fun y => Real.exp (-(y * y) / 2) := by funext y; unfold u; rw [sq]
  have hd : u' x = Real.exp (-(x * x) / 2) * (-(1 * x + x * 1) / 2) := by unfold u'; rw [sq]; ring
  rw [hf, hd]; exact h

private theorem hu' (x : ℝ) : HasDerivAt u' (u'' x) x := by
  have h := (hasDerivAt_id' x).neg.mul (hu x)
  have hf : u' = fun y => -y * u y := by funext y; rfl
  have hd : u'' x = -1 * u x + -x * u' x := by unfold u'' u' u; ring
  rw [hf, hd]; exact h

private theorem hV₀ (x : ℝ) : HasDerivAt V₀ x x := by
  have h := ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2
  have hf : V₀ = fun y => y * y / 2 := by funext y; unfold V₀; ring
  rw [hf]; convert h using 1; ring

private noncomputable abbrev b : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ

private noncomputable def Dψ (x : ℝ) : ℝ →L[ℝ] ℝ := u' x • ContinuousLinearMap.id ℝ ℝ
private noncomputable def DV (x : ℝ) : ℝ →L[ℝ] ℝ := x • ContinuousLinearMap.id ℝ ℝ
private noncomputable def D2ψ (x : ℝ) : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (u'' x • ContinuousLinearMap.id ℝ ℝ)

private theorem toSpanSingleton_eq (a : ℝ) :
    ContinuousLinearMap.toSpanSingleton ℝ a = a • ContinuousLinearMap.id ℝ ℝ := by
  ext; simp

private theorem hψF (x : ℝ) : HasFDerivAt u (Dψ x) x := by
  have h := (hu x).hasFDerivAt
  rwa [toSpanSingleton_eq] at h

private theorem hDψF (x : ℝ) : HasFDerivAt Dψ (D2ψ x) x :=
  ((hu' x).smul_const (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt

private theorem hVF (x : ℝ) : HasFDerivAt V₀ (DV x) x := by
  have h := (hV₀ x).hasFDerivAt
  rwa [toSpanSingleton_eq] at h

/-- Known answer: the virial flux of the harmonic ground state vanishes identically. -/
theorem flux_zero (x : ℝ) : virialFlux b (1 / 2) (1 / 2) u V₀ Dψ () x = 0 := by
  unfold virialFlux Dψ
  simp
  unfold u u' V₀
  ring_nf

/-- Known answer: so does its partial derivative. -/
theorem fluxPartial_zero (x : ℝ) :
    virialFluxPartial b (1 / 2) (1 / 2) u V₀ Dψ DV D2ψ () x = 0 := by
  unfold virialFluxPartial Dψ DV D2ψ
  simp
  unfold u u' u'' V₀
  ring_nf

private theorem exp_sq (x : ℝ) : Real.exp (-x ^ 2 / 2) ^ 2 = Real.exp (-1 * x ^ 2) := by
  rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring

private theorem hx2 : Integrable fun x : ℝ => x ^ 2 * Real.exp (-1 * x ^ 2) := by
  simpa using integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := 2) (by norm_num)

/-- Witness: all hypotheses of `virial_space_homogeneous` hold together for the harmonic ground
state on `ℝ` with `k = 2`. -/
example : 2 * ((1 / 2 : ℝ) * ∫ x, ∑ i, Dψ x (b i) ^ 2) = 2 * ∫ x, V₀ x * u x ^ 2 := by
  refine virial_space_homogeneous volume b (1 / 2) (1 / 2) 2 u V₀ Dψ DV D2ψ hψF hDψF hVF
    (fun x => ?_) (fun x => ?_) ?_ ?_ (fun _ => ?_) (fun _ => ?_)
  · simp [D2ψ]; unfold u'' V₀ u; ring_nf
  · simp [DV]; unfold V₀; ring_nf
  · refine hx2.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [Dψ]; unfold u'; rw [mul_pow, neg_sq, exp_sq, neg_one_mul]
  · refine hx2.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [DV]; unfold u; rw [exp_sq]; ring_nf
  · rw [show virialFlux b (1 / 2) (1 / 2) u V₀ Dψ () = fun _ => (0 : ℝ) from funext flux_zero]
    exact integrable_zero _ _ _
  · rw [show virialFluxPartial b (1 / 2) (1 / 2) u V₀ Dψ DV D2ψ () = fun _ => (0 : ℝ) from
      funext fluxPartial_zero]
    exact integrable_zero _ _ _

end CoelestisTest.QuantumFoundations.VirialSpaceTest
