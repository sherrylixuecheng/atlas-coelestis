import Coelestis.GeneralRelativity.NullCutAtlasArea

/-!
# Tests for GR-27 area comparison across coordinate charts

A known answer for the chart invariance of the screen metric under a rescaling of coordinates, and
a witness that every hypothesis of `null_cut_area_le_of_atlas_generators` holds together with two
genuinely different charts: flat 2+1 Minkowski space in the standard chart for affine times
`s < 1` and in a translated chart (`z = y + (0, 0, 1)`) for `s > 0`, the constant null field
`k = (1, 1, 0)` and a one-dimensional screen.
-/

set_option autoImplicit false

open Set MeasureTheory Matrix Lightlike
open scoped ContDiff

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

/-- Known answer: rescaling coordinates by `2` turns `η` into `4η` and the screen vector
`(0, 0, 1)` into `(0, 0, 2)`; the pulled-back screen metric is `4` in both charts. -/
example : ((Matrix.of fun a (_ : Fin 1) => (![0, 0, 2] : Fin 3 → ℝ) a)ᵀ * eta 3 *
      Matrix.of (fun a (_ : Fin 1) => (![0, 0, 2] : Fin 3 → ℝ) a)) =
    (Matrix.of fun a (_ : Fin 1) => (![0, 0, 1] : Fin 3 → ℝ) a)ᵀ *
      ((2 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * eta 3 * 2) *
      Matrix.of (fun a (_ : Fin 1) => (![0, 0, 1] : Fin 3 → ℝ) a) ∧
    ((Matrix.of fun a (_ : Fin 1) => (![0, 0, 2] : Fin 3 → ℝ) a)ᵀ * eta 3 *
      Matrix.of (fun a (_ : Fin 1) => (![0, 0, 2] : Fin 3 → ℝ) a)).det = 4 := by
  refine ⟨pullback_screen_chart_invariant rfl ?_, ?_⟩
  · ext a A
    fin_cases a <;> simp [Matrix.mul_apply, ofNat_apply]
  · simp [eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_three, det_unique, Function.swap]
    norm_num

/-- Offset of the chart `b`: the standard chart (`false`) and the chart translated by
`(0, 0, 1)` (`true`). -/
def atlasShift (b : Bool) : Fin 3 → ℝ := if b then ![0, 0, 1] else 0

/-- The constant screen vector `(0, 0, 1)` as a `3 × 1` matrix. -/
def atlasScreen : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun a _ => (![0, 0, 1] : Fin 3 → ℝ) a

theorem atlasScreen_area : (atlasScreenᵀ * eta 3 * atlasScreen).det = 1 := by
  simp [atlasScreen, eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_three, det_unique,
    Function.swap]

/-- Witness: every hypothesis of `null_cut_area_le_of_atlas_generators` holds together for two
overlapping charts related by a translation, the generator `s ↦ s (1, 1, 0)` and the cuts `s = 0`
(standard chart) and `s = 2` (translated chart). -/
example : (∫ _x : Unit, Real.sqrt (atlasScreenᵀ * eta 3 * atlasScreen).det
      ∂(Measure.dirac ())) ≤
    ∫ _x : Unit, Real.sqrt (atlasScreenᵀ * eta 3 * atlasScreen).det ∂(Measure.dirac ()) := by
  have hgL : IsLorentzianCoordMetric (fun _ => eta 3) univ :=
    ⟨isCoordMetric_const (eta_transpose 3) (eta_isUnit_det 3),
      fun _ _ => ⟨1, by simp, by simp⟩⟩
  have hCovD (y : Fin 3 → ℝ) :
      covDMat (fun _ => eta 3) (fun _ => (![1, 1, 0] : Fin 3 → ℝ)) y = 0 := by
    ext a b
    simp [covDMat, covD, christoffel_const, pd_const]
  have hTransition (i j : Bool) (y : Fin 3 → ℝ) :
      HasFDerivAt (fun z => z + (atlasShift j - atlasShift i))
        (Matrix.mulVecLin (1 : Matrix (Fin 3) (Fin 3) ℝ)).toContinuousLinearMap y := by
    refine ((hasFDerivAt_id y).add_const _).congr_fderiv ?_
    ext z
    simp
  refine null_cut_area_le_of_atlas_generators (n := 3) (K := Bool) (g := fun _ _ => eta 3)
    (U := fun _ => univ) (v := fun _ _ => (![1, 1, 0] : Fin 3 → ℝ))
    (φ := fun i j z => z + (atlasShift j - atlasShift i)) (dφ := fun _ _ _ => 1)
    (fun _ => hgL) (fun _ _ => contDiffOn_const)
    (fun _ y _ d => by simp [covD, christoffel_const, pd_const])
    (fun _ _ _ => by simp [eta, etaDiag, dotProduct, mulVec_diagonal, Fin.sum_univ_three])
    (fun i j y _ _ => hTransition i j y) (fun _ _ _ _ _ => by simp)
    (by norm_num) (by simp) (Measure.dirac ())
    (fun _ b => if b then Ioi 0 else Iio 1)
    (fun _ b s => s • (![1, 1, 0] : Fin 3 → ℝ) + atlasShift b) (fun _ _ _ => atlasScreen)
    (fun _ => 2) (fun _ => false) (fun _ => true) (fun _ => by norm_num)
    (fun _ b => by cases b <;> simp [isOpen_Ioi, isOpen_Iio])
    (fun _ s _ => by
      by_cases hs : s < 1
      · exact ⟨false, by simpa using hs⟩
      · exact ⟨true, by simp; linarith [not_lt.mp hs]⟩)
    (fun _ => by simp) (fun _ => by simp)
    (fun _ _ _ _ => mem_univ _)
    (fun _ b s _ => by
      simpa using ((hasDerivAt_id s).smul_const (![1, 1, 0] : Fin 3 → ℝ)).add_const
        (atlasShift b))
    (fun _ _ s _ _ _ => by simpa [pd_const] using hasDerivAt_const s (atlasScreen _ _))
    (fun _ _ _ _ _ _ => by abel)
    (fun _ _ _ _ _ _ => by simp)
    (fun _ _ _ _ _ => by simp)
    (fun _ _ _ _ _ => by simp [Lightlike.rotation, hCovD])
    (fun _ _ _ _ _ => by
      simp [ricci_eq_zero_of_riemann_eq_zero (fun ρ σ μ ν => riemann_const _ ρ σ μ ν _)])
    (fun _ => by
      funext A
      fin_cases A
      simp [atlasScreen, eta, etaDiag, mulVec, dotProduct, Fin.sum_univ_three])
    (fun _ => by
      show 0 < (atlasScreenᵀ * eta 3 * atlasScreen).det
      rw [atlasScreen_area]
      norm_num)
    Integrable.of_finite Integrable.of_finite

end CoelestisTest.GeneralRelativity
