import Coelestis.GeneralRelativity.NullCutFirstCutArea

/-!
# Tests for GR-27 nondegenerate first cut

A known answer for the comparison lemma, a known degenerate first cut that the new hypothesis
excludes, and a witness that every hypothesis of `null_cut_area_le_of_generator_family_first_cut`
holds together: flat 2+1 Minkowski space, the constant null field `k = (1, 1, 0)` and the linear
family of generators `F(y, s) = (s, s, y)`.
-/

set_option autoImplicit false

open Set MeasureTheory Matrix Lightlike
open scoped ContDiff

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

/-- Known answer for the comparison lemma: `D(s) = exp(-2s)` with `θ = -2` stays positive. -/
example (T : ℝ) (hT : 0 ≤ T) : 0 < Real.exp (-2 * T) :=
  pos_of_hasDerivAt_mul_of_pos (D := fun s => Real.exp (-2 * s)) (θ := fun _ => -2) (C := 2) hT
    (by fun_prop)
    (fun s _ _ => by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2 : ℝ)).exp)
    (fun _ _ => by norm_num) (by simp)

/-- Known answer: a screen along the generator `(1, 1, 0)` itself is degenerate, `det h = 0`, so the
first-cut hypothesis is not automatic. -/
example : ((Matrix.of fun a (_ : Fin 1) => (![1, 1, 0] : Fin 3 → ℝ) a)ᵀ * eta 3 *
    Matrix.of (fun a (_ : Fin 1) => (![1, 1, 0] : Fin 3 → ℝ) a)).det = 0 := by
  simp [eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_three, det_unique, Function.swap]

/-- The linear family of generators `F(y, s) = (s, s, y₀)`. -/
noncomputable def firstCutFamily : ((Fin 1 → ℝ) × ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ,
    ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ,
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ)]

theorem firstCutFamily_apply (q : (Fin 1 → ℝ) × ℝ) :
    firstCutFamily q = ![q.2, q.2, q.1 0] := by
  ext i
  fin_cases i <;> simp [firstCutFamily]

theorem firstCutFamily_area (q : (Fin 1 → ℝ) × ℝ) :
    ((Matrix.of fun a (A : Fin 1) => fderiv ℝ firstCutFamily q (Pi.single A 1, 0) a)ᵀ * eta 3 *
      Matrix.of fun a (A : Fin 1) => fderiv ℝ firstCutFamily q (Pi.single A 1, 0) a).det = 1 := by
  have hScreen : (Matrix.of fun a (A : Fin 1) => fderiv ℝ firstCutFamily q (Pi.single A 1, 0) a) =
      Matrix.of fun a (_ : Fin 1) => (![0, 0, 1] : Fin 3 → ℝ) a := by
    ext a A
    fin_cases A
    rw [ContinuousLinearMap.fderiv, of_apply, of_apply, firstCutFamily_apply]
    fin_cases a <;> simp
  rw [hScreen]
  simp [eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_three, det_unique, Function.swap]

/-- Witness: every hypothesis of `null_cut_area_le_of_generator_family_first_cut` holds together
for flat 2+1 Minkowski space, `k = (1, 1, 0)`, the family `firstCutFamily` and the cuts `s = 0`,
`s = 1`; positivity is supplied only on the first cut. -/
example : (∫ y, Real.sqrt
      ((Matrix.of fun a (A : Fin 1) => fderiv ℝ firstCutFamily (y, 0) (Pi.single A 1, 0) a)ᵀ *
        eta 3 *
        Matrix.of fun a (A : Fin 1) => fderiv ℝ firstCutFamily (y, 0) (Pi.single A 1, 0) a).det
        ∂(Measure.dirac (0 : Fin 1 → ℝ))) ≤
    ∫ y, Real.sqrt
      ((Matrix.of fun a (A : Fin 1) => fderiv ℝ firstCutFamily (y, 1) (Pi.single A 1, 0) a)ᵀ *
        eta 3 *
        Matrix.of fun a (A : Fin 1) => fderiv ℝ firstCutFamily (y, 1) (Pi.single A 1, 0) a).det
        ∂(Measure.dirac (0 : Fin 1 → ℝ)) := by
  have hgL : IsLorentzianCoordMetric (fun _ => eta 3) univ :=
    ⟨isCoordMetric_const (eta_transpose 3) (eta_isUnit_det 3),
      fun _ _ => ⟨1, by simp, by simp⟩⟩
  have hCovD (y : Fin 3 → ℝ) :
      covDMat (fun _ => eta 3) (fun _ => (![1, 1, 0] : Fin 3 → ℝ)) y = 0 := by
    ext a b
    simp [covDMat, covD, christoffel_const, pd_const]
  have hFlow (y : Fin 1 → ℝ) (s : ℝ) :
      HasDerivAt (fun r => firstCutFamily (y, r)) (![1, 1, 0] : Fin 3 → ℝ) s := by
    have h := firstCutFamily.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))
    refine h.congr_deriv ?_
    rw [firstCutFamily_apply]
    ext i
    fin_cases i <;> simp
  refine null_cut_area_le_of_generator_family_first_cut (n := 3) (g := fun _ => eta 3)
    (U := univ) (v := fun _ => (![1, 1, 0] : Fin 3 → ℝ)) hgL
    (fun _ => contDiffOn_const) (fun y _ d => by simp [covD, christoffel_const, pd_const])
    (fun _ _ => by simp [eta, etaDiag, dotProduct, mulVec_diagonal, Fin.sum_univ_three])
    (by norm_num) (by simp) (Measure.dirac 0) firstCutFamily firstCutFamily.contDiff
    (fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ => mem_univ _) (fun y s _ => hFlow y s)
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp [Lightlike.rotation, hCovD])
    (fun _ _ _ => by
      simp [ricci_eq_zero_of_riemann_eq_zero (fun ρ σ μ ν => riemann_const _ ρ σ μ ν _)])
    (fun y A => by
      fin_cases A
      rw [ContinuousLinearMap.fderiv, firstCutFamily_apply]
      simp [eta, etaDiag, dotProduct, mulVec_diagonal, Fin.sum_univ_three])
    (fun y => by rw [firstCutFamily_area]; norm_num)
    (integrable_dirac (by simp)) (integrable_dirac (by simp))

end CoelestisTest.GeneralRelativity
