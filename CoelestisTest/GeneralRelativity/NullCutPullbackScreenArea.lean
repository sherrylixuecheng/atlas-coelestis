import Coelestis.GeneralRelativity.NullCutPullbackScreenArea

/-!
# Tests for GR-27 pullback screen metric

A known answer for the pulled-back screen metric and its expansion in 2+1 Minkowski space, and a
witness that every hypothesis of `null_cut_area_le_of_generator_family` holds together: flat
Minkowski space, the constant null field `k = (1, 1, 0)` and the linear family of generators
`F(y, s) = (s, s, y)`.
-/

set_option autoImplicit false

open Set MeasureTheory Matrix Lightlike
open scoped ContDiff

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

/-- The constant field `(1, 1, 0)` has vanishing covariant derivative in flat space. -/
theorem covDMat_const_eta (y : Fin 3 → ℝ) :
    covDMat (fun _ => eta 3) (fun _ => (![1, 1, 0] : Fin 3 → ℝ)) y = 0 := by
  ext a b
  simp [covDMat, covD, christoffel_const, pd_const]

/-- Known answer: the screen spanned by `(0, 0, 1)` in `η = diag(-1, 1, 1)` has pulled-back metric
`h = 1`. -/
example : (Matrix.of fun a (_ : Fin 1) => (![0, 0, 1] : Fin 3 → ℝ) a)ᵀ * eta 3 *
    Matrix.of (fun a (_ : Fin 1) => (![0, 0, 1] : Fin 3 → ℝ) a) = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]

/-- Known answer: the pointwise identity gives expansion `0` for the constant field, and the
screen-metric rate `h′` vanishes. -/
example (y : Fin 3 → ℝ) :
    expansion (fun _ => eta 3) (fun _ => (![1, 1, 0] : Fin 3 → ℝ)) y = 0 ∧
      screenExpansion (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 0 := by
  constructor
  · simp [expansion, covD, christoffel_const, pd_const]
  · simp [screenExpansion]

/-- The linear family of generators `F(y, s) = (s, s, y₀)`. -/
noncomputable def flatFamily : ((Fin 1 → ℝ) × ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ,
    ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ,
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ)]

theorem flatFamily_apply (q : (Fin 1 → ℝ) × ℝ) :
    flatFamily q = ![q.2, q.2, q.1 0] := by
  ext i
  fin_cases i <;> simp [flatFamily]

theorem flatFamily_screen (q : (Fin 1 → ℝ) × ℝ) :
    (Matrix.of fun a (A : Fin 1) => fderiv ℝ flatFamily q (Pi.single A 1, 0) a) =
      Matrix.of fun a (_ : Fin 1) => (![0, 0, 1] : Fin 3 → ℝ) a := by
  ext a A
  fin_cases A
  rw [ContinuousLinearMap.fderiv, of_apply, of_apply, flatFamily_apply]
  fin_cases a <;> simp

theorem flatFamily_area (q : (Fin 1 → ℝ) × ℝ) :
    ((Matrix.of fun a (A : Fin 1) => fderiv ℝ flatFamily q (Pi.single A 1, 0) a)ᵀ * eta 3 *
      Matrix.of fun a (A : Fin 1) => fderiv ℝ flatFamily q (Pi.single A 1, 0) a).det = 1 := by
  rw [flatFamily_screen]
  simp [eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_three, det_unique, Function.swap]

/-- Witness: every hypothesis of `null_cut_area_le_of_generator_family` holds together for flat
2+1 Minkowski space, `k = (1, 1, 0)`, the family `flatFamily` and the cuts `s = 0`, `s = 1`. -/
example : (∫ y, Real.sqrt
      ((Matrix.of fun a (A : Fin 1) => fderiv ℝ flatFamily (y, 0) (Pi.single A 1, 0) a)ᵀ *
        eta 3 * Matrix.of fun a (A : Fin 1) => fderiv ℝ flatFamily (y, 0) (Pi.single A 1, 0) a).det
        ∂(Measure.dirac (0 : Fin 1 → ℝ))) ≤
    ∫ y, Real.sqrt
      ((Matrix.of fun a (A : Fin 1) => fderiv ℝ flatFamily (y, 1) (Pi.single A 1, 0) a)ᵀ *
        eta 3 * Matrix.of fun a (A : Fin 1) => fderiv ℝ flatFamily (y, 1) (Pi.single A 1, 0) a).det
        ∂(Measure.dirac (0 : Fin 1 → ℝ)) := by
  have hgL : IsLorentzianCoordMetric (fun _ => eta 3) univ :=
    ⟨isCoordMetric_const (eta_transpose 3) (eta_isUnit_det 3),
      fun _ _ => ⟨1, by simp, by simp⟩⟩
  have hFlow (y : Fin 1 → ℝ) (s : ℝ) :
      HasDerivAt (fun r => flatFamily (y, r)) (![1, 1, 0] : Fin 3 → ℝ) s := by
    have h := flatFamily.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))
    refine h.congr_deriv ?_
    rw [flatFamily_apply]
    ext i
    fin_cases i <;> simp
  refine null_cut_area_le_of_generator_family (n := 3) (g := fun _ => eta 3)
    (U := univ) (v := fun _ => (![1, 1, 0] : Fin 3 → ℝ)) hgL
    (fun _ => contDiffOn_const) (fun y _ d => by simp [covD, christoffel_const, pd_const])
    (fun _ _ => by simp [eta, etaDiag, dotProduct, mulVec_diagonal, Fin.sum_univ_three])
    (by norm_num) (by simp) (Measure.dirac 0) flatFamily flatFamily.contDiff (fun _ => 1)
    (fun _ => zero_le_one) (fun _ _ _ => mem_univ _) (fun y s _ => hFlow y s)
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp [Lightlike.rotation, covDMat_const_eta])
    (fun _ _ _ => by
      simp [ricci_eq_zero_of_riemann_eq_zero (fun ρ σ μ ν => riemann_const _ ρ σ μ ν _)])
    (fun y A => by
      fin_cases A
      rw [ContinuousLinearMap.fderiv, flatFamily_apply]
      simp [eta, etaDiag, dotProduct, mulVec_diagonal, Fin.sum_univ_three])
    (fun y s _ => by rw [flatFamily_area]; norm_num)
    (integrable_dirac (by simp)) (integrable_dirac (by simp))

end CoelestisTest.GeneralRelativity
