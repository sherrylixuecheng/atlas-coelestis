import Coelestis.ParticlePhysics.YangMillsRotationCovariance
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Tests for PP-13: rotation covariance of the sector operator

Witnesses: the coordinate swap of `ℝ²` is orthogonal, so the rotation, measure-preservation and
`L²` intertwining theorems apply to it, together with the antisymmetric unit field; the
intertwining hypotheses hold jointly for a nonzero smooth bump function. Known
answers: the Fock–Schwinger potential of the unit field `!![0, 1; -1, 0]` has field strength
`F₀₁ = 1`; with no field the sector operator sends the constant function `1` to `-e`; the unitary
of the identity rotation fixes every `L²` function.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics.YangMillsRotationCovariance

open Matrix MeasureTheory Coelestis.ParticlePhysics
open scoped ContDiff

/-- The coordinate swap of `ℝ²`. -/
private def swap2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private lemma swap2_orth : swap2ᵀ * swap2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap2, Matrix.mul_apply, Fin.sum_univ_two]

/-- The unit field in the `0–1` plane. -/
private def unitField : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

private lemma unitField_anti : unitFieldᵀ = -unitField := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitField]

/-- Known answer: the gauge potential of the unit field has `∂₀A₁ - ∂₁A₀ = 1`. -/
example (x : Fin 2 → ℝ) :
    fderiv ℝ (fun y => fockSchwingerPotential unitField y 1) x (Pi.single 0 1) -
      fderiv ℝ (fun y => fockSchwingerPotential unitField y 0) x (Pi.single 1 1) = 1 := by
  rw [fockSchwinger_fieldStrength unitField unitField_anti x 0 1]
  simp [unitField]

/-- Known answer: with no field, `(-D² - e) 1 = -e`. -/
example (e : ℝ) :
    covLaplacian (0 : Matrix (Fin 2) (Fin 2) ℝ) e (fun _ => 1) = fun _ => -(e : ℂ) := by
  have h0 : ∀ v, ymCovDeriv (0 : Matrix (Fin 2) (Fin 2) ℝ) v (fun _ => (1 : ℂ)) = fun _ => 0 := by
    intro v; funext x; simp [ymCovDeriv, fockSchwingerPotential]
  have h1 : ∀ v, ymCovDeriv (0 : Matrix (Fin 2) (Fin 2) ℝ) v (fun _ => (0 : ℂ)) = fun _ => 0 := by
    intro v; funext x; simp [ymCovDeriv]
  funext x
  simp [covLaplacian, h0, h1]

/-- The swap is a measure-preserving rotation of `ℝ²`. -/
example : MeasurePreserving (fun x : Fin 2 → ℝ => swap2 *ᵥ x) volume volume :=
  rotation_measurePreserving swap2 swap2_orth

/-- Covariance under the swap, for the unit field and a smooth function. -/
example (e : ℝ) (ψ : (Fin 2 → ℝ) → ℂ) (hψ : ContDiff ℝ 2 ψ) :
    covLaplacian (swap2ᵀ * unitField * swap2) e (fun x => ψ (swap2 *ᵥ x)) =
      fun x => covLaplacian unitField e ψ (swap2 *ᵥ x) :=
  covLaplacian_rotation unitField swap2 swap2_orth e ψ hψ

/-- Known answer: the unitary of the identity rotation is the identity. -/
example (g : Lp ℂ 2 (volume : Measure (Fin 2 → ℝ))) :
    rotationL2 (1 : Matrix (Fin 2) (Fin 2) ℝ) (by simp) g = g := by
  refine Lp.ext ((rotationL2_coeFn _ _ g).trans ?_)
  exact Filter.Eventually.of_forall fun x => by simp

/-- The smooth potential term `x ↦ ⟨A(x), v⟩` of the covariant derivative. -/
private lemma contDiff_potential_dot (F : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    ContDiff ℝ ∞ (fun x => ((fockSchwingerPotential F x ⬝ᵥ v : ℝ) : ℂ)) := by
  simp only [fockSchwingerPotential, dotProduct, mulVec, Pi.smul_apply, smul_eq_mul]
  have h : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ => ∑ ρ, (-(1 / 2) * ∑ μ, F ρ μ * x μ) * v ρ) := by
    fun_prop
  exact Complex.ofRealCLM.contDiff.comp h

/-- `D_v` keeps a smooth compactly supported function smooth and compactly supported. -/
private lemma covDeriv_smooth_compact (F : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (ψ : (Fin 2 → ℝ) → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (ymCovDeriv F v ψ) ∧ HasCompactSupport (ymCovDeriv F v ψ) := by
  have h1 : ContDiff ℝ ∞ (fun x => fderiv ℝ ψ x v) :=
    (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  refine ⟨h1.add ((contDiff_const.mul (contDiff_potential_dot F v)).mul hψ), ?_⟩
  exact (hc.fderiv_apply (𝕜 := ℝ) v).add hc.mul_left

/-- The sector operator sends a smooth compactly supported function into `L²`. -/
private lemma memLp_covLaplacian (F : Matrix (Fin 2) (Fin 2) ℝ) (e : ℝ) (ψ : (Fin 2 → ℝ) → ℂ)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    MemLp (covLaplacian F e ψ) 2 volume := by
  have hD : ∀ μ : Fin 2,
      ContDiff ℝ ∞ (ymCovDeriv F (Pi.single μ 1) (ymCovDeriv F (Pi.single μ 1) ψ)) ∧
      HasCompactSupport (ymCovDeriv F (Pi.single μ 1) (ymCovDeriv F (Pi.single μ 1) ψ)) := fun μ =>
    let h := covDeriv_smooth_compact F (Pi.single μ 1) ψ hψ hc
    covDeriv_smooth_compact F (Pi.single μ 1) _ h.1 h.2
  have hEq : covLaplacian F e ψ =
      -(ymCovDeriv F (Pi.single 0 1) (ymCovDeriv F (Pi.single 0 1) ψ) +
        ymCovDeriv F (Pi.single 1 1) (ymCovDeriv F (Pi.single 1 1) ψ)) -
        (fun _ => (e : ℂ)) * ψ := by
    funext x
    simp [covLaplacian, Fin.sum_univ_two]
  rw [hEq]
  refine Continuous.memLp_of_hasCompactSupport ?_ ?_
  · exact (((hD 0).1.continuous.add (hD 1).1.continuous).neg).sub
      (continuous_const.mul hψ.continuous)
  · exact (((hD 0).2.add (hD 1).2).neg).sub hc.mul_left

/-- A smooth bump on `ℝ²`, equal to `1` on the unit ball and supported in the ball of radius `2`. -/
private noncomputable def bump : ContDiffBump (0 : Fin 2 → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump as a complex-valued function. -/
private noncomputable def bumpC : (Fin 2 → ℝ) → ℂ := fun x => ((bump x : ℝ) : ℂ)

private lemma bumpC_smooth : ContDiff ℝ ∞ bumpC :=
  Complex.ofRealCLM.contDiff.comp bump.contDiff

private lemma bumpC_compact : HasCompactSupport bumpC :=
  bump.hasCompactSupport.comp_left Complex.ofReal_zero

private lemma bumpC_zero : bumpC 0 = 1 := by
  simp [bumpC, bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)]

/-- The intertwining hypotheses hold jointly for a nonzero vector: the bump `ψ` (with
  `ψ 0 = 1`), the swap and the unit field. Its `(-D² - e)ψ` is smooth with compact support, so it
  is in `L²`. -/
example (e : ℝ) : bumpC 0 = 1 ∧
    ∃ (h1 : MemLp (fun x => bumpC (swap2 *ᵥ x)) 2 volume)
      (h2 : MemLp (covLaplacian (swap2ᵀ * unitField * swap2) e
        (fun x => bumpC (swap2 *ᵥ x))) 2 volume),
      rotationL2 swap2 swap2_orth
          ((bumpC_smooth.continuous.memLp_of_hasCompactSupport bumpC_compact).toLp bumpC) =
        h1.toLp _ ∧
      rotationL2 swap2 swap2_orth
          ((memLp_covLaplacian unitField e bumpC bumpC_smooth bumpC_compact).toLp _) =
        h2.toLp _ :=
  ⟨bumpC_zero, covLaplacian_rotation_intertwines_L2 unitField swap2 swap2_orth e bumpC
    (bumpC_smooth.of_le (by simp)) _ _⟩

end CoelestisTest.ParticlePhysics.YangMillsRotationCovariance
