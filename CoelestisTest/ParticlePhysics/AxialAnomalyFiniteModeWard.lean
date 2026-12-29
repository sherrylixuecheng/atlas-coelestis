import Coelestis.ParticlePhysics.AxialAnomalyFiniteModeWard

set_option autoImplicit false
open scoped BigOperators Matrix

noncomputable section

namespace CoelestisTest.ParticlePhysics
open Coelestis.ParticlePhysics

local notation "Point₄" => (Fin 4 → ℝ)

-- The matrices are X ⊗ I, Y ⊗ I, Z ⊗ X, Z ⊗ Y in a Euclidean spin basis.
private def gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0],
    !![0, 0, -Complex.I, 0; 0, 0, 0, -Complex.I; Complex.I, 0, 0, 0; 0, Complex.I, 0, 0],
    !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0],
    !![0, -Complex.I, 0, 0; Complex.I, 0, 0, 0; 0, 0, 0, Complex.I; 0, 0, -Complex.I, 0]]

private def chirality : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

private theorem gamma_hermitian (μ : Fin 4) : (gamma μ).IsHermitian := by
  refine Matrix.ext fun i j => ?_
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [gamma, Matrix.conjTranspose_apply]

private theorem gamma_anticommutes (μ : Fin 4) : gamma μ * chirality = -(chirality * gamma μ) := by
  refine Matrix.ext fun i j => ?_
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [gamma, chirality, Matrix.mul_apply, Fin.sum_univ_four]

-- A nonconstant magnetic potential and a smooth solution of the local zero-mode equation.
-- The spinor is polarized along the first spin coordinate.
private def potential (μ : Fin 4) (x : Point₄) : ℝ := ![0, -x 0, 0, 0] μ

private def envelope (z : ℝ) : ℝ := Real.exp (-(z ^ 2) / 2)

private def gaussianMode (x : Point₄) : Fin 4 → ℂ := ![(envelope (x 0) : ℂ), 0, 0, 0]

private theorem envelope_derivative (z : ℝ) :
    HasDerivAt envelope (-z * envelope z) z := by
  have hQuad : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-z) z := by
    convert ((hasDerivAt_pow 2 z).neg.div_const 2) using 1 <;> ring
  change HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) (-z * Real.exp (-(z ^ 2) / 2)) z
  simpa only [mul_comm] using hQuad.exp

private theorem mode_envelope_fderiv (x : Point₄) :
    HasFDerivAt (fun y : Point₄ => (envelope (y 0) : ℂ))
      (Complex.ofRealCLM.comp
        ((ContinuousLinearMap.toSpanSingleton ℝ (-x 0 * envelope (x 0))).comp
          (ContinuousLinearMap.proj 0))) x := by
  have hCoord : HasFDerivAt (𝕜 := ℝ) (fun y : Point₄ => y 0) (ContinuousLinearMap.proj 0) x :=
    hasFDerivAt_apply (𝕜 := ℝ) 0 x
  have hReal := (envelope_derivative (x 0)).hasFDerivAt.comp x hCoord
  have hCast : HasFDerivAt (fun z : ℝ => (z : ℂ)) Complex.ofRealCLM (envelope (x 0)) :=
    Complex.ofRealCLM.hasFDerivAt
  exact hCast.comp x hReal

private theorem mode_differentiable (x : Point₄) (j : Fin 4) :
    DifferentiableAt ℝ (fun y => gaussianMode y j) x := by
  fin_cases j
  · exact (mode_envelope_fderiv x).differentiableAt
  all_goals exact differentiableAt_const _

private theorem mode_equation (x : Point₄) :
    abjModeDirac gamma 1 potential gaussianMode x =
      (Complex.I * (0 : ℂ)) • gaussianMode x := by
  have hD (μ : Fin 4) :
      abjModePartial μ (fun y : Point₄ => (envelope (y 0) : ℂ)) x =
        if μ = 0 then ((-(x 0) * envelope (x 0) : ℝ) : ℂ) else 0 := by
    rw [abjModePartial, (mode_envelope_fderiv x).fderiv]
    by_cases h : μ = 0
    · subst μ
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    · simp [h, Ne.symm h, ContinuousLinearMap.toSpanSingleton_apply]
  have hPartial (μ j : Fin 4) :
      abjModePartial μ (fun y => gaussianMode y j) x =
        ![if μ = 0 then ((-(x 0) * envelope (x 0) : ℝ) : ℂ) else 0, 0, 0, 0] j := by
    fin_cases j
    · exact hD μ
    all_goals simp [gaussianMode, abjModePartial]
  unfold abjModeDirac
  simp_rw [hPartial]
  funext j
  fin_cases j <;>
    simp [gaussianMode, gamma, potential, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]

private theorem mode_chirality_known : abjModeChirality chirality gaussianMode 0 = 1 := by
  simp [abjModeChirality, gaussianMode, envelope, chirality, dotProduct, Matrix.mulVec,
    Fin.sum_univ_four]

example :
    (∑ μ, abjModePartial μ (abjModeCurrent gamma chirality gaussianMode μ) 0) -
      2 * abjModeChirality chirality gaussianMode 0 = -2 := by
  have h := abj_finite_mode_ward ({()} : Finset Unit) gamma chirality gamma_hermitian
    gamma_anticommutes 1 potential (fun _ => gaussianMode) (fun _ => 0)
    (fun _ => 1) 1 (by norm_num) 0 (fun _ _ => mode_differentiable 0) (fun _ _ => by
      simpa only [Complex.ofReal_zero] using mode_equation 0)
  simpa [mode_chirality_known] using h

end CoelestisTest.ParticlePhysics
