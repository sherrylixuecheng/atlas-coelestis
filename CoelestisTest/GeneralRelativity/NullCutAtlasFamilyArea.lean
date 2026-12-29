import Coelestis.GeneralRelativity.NullCutAtlasFamilyArea

/-!
# Tests for GR-27 area comparison for generator families across coordinate charts

A known answer for the chain rule of screen vectors under a rescaling of coordinates, and a witness
that every hypothesis of `null_cut_area_le_of_atlas_generator_family` holds together with two
different charts: flat 2+1 Minkowski space, the standard chart on the times `s < 1` and a chart
translated by `(0, 0, 1)` on the times `s > 0`, the constant null field `k = (1, 1, 0)` and the
families `F b (y, s) = (s, s, y₀) + shift b`. Each family is `C²` only on its own domain as far as
the theorem is concerned.
-/

set_option autoImplicit false

open Set MeasureTheory Matrix Lightlike Filter
open scoped ContDiff Topology

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

/-- The linear family `(y, s) ↦ (s, s, y₀)`. -/
noncomputable def familyLinear : ((Fin 1 → ℝ) × ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ,
    ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ,
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ)]

theorem familyLinear_apply (q : (Fin 1 → ℝ) × ℝ) :
    familyLinear q = ![q.2, q.2, q.1 0] := by
  ext i
  fin_cases i <;> simp [familyLinear]

/-- Offset of chart `b`: the standard chart (`false`) and the translated chart (`true`). -/
def familyShift : Bool → Fin 3 → ℝ
  | false => 0
  | true => ![0, 0, 1]

/-- Domain of chart `b` in (label, affine time) pairs. -/
def familyDomain : Bool → Set ((Fin 1 → ℝ) × ℝ)
  | false => {q | q.2 < 1}
  | true => {q | 0 < q.2}

/-- The generator family in chart `b`. -/
noncomputable def familyAtlas (b : Bool) (q : (Fin 1 → ℝ) × ℝ) : Fin 3 → ℝ :=
  familyLinear q + familyShift b

/-- The constant screen vector `(0, 0, 1)` as a `3 × 1` matrix. -/
def familyScreen : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun a _ => (![0, 0, 1] : Fin 3 → ℝ) a

theorem familyAtlas_screen (b : Bool) (q : (Fin 1 → ℝ) × ℝ) :
    (Matrix.of fun a (A : Fin 1) => fderiv ℝ (familyAtlas b) q (Pi.single A 1, 0) a) =
      familyScreen := by
  have hfd : fderiv ℝ (familyAtlas b) q = familyLinear := by
    show fderiv ℝ (fun q => familyLinear q + familyShift b) q = familyLinear
    rw [fderiv_add_const, ContinuousLinearMap.fderiv]
  ext a A
  fin_cases A
  rw [hfd, of_apply, familyLinear_apply]
  fin_cases a <;> simp [familyScreen]

theorem familyScreen_area : (familyScreenᵀ * eta 3 * familyScreen).det = 1 := by
  simp [familyScreen, eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_three, det_unique,
    Function.swap]

/-- Known answer: with `φ z = 2 z` the chain rule gives screen vector `(0, 0, 2)` for the family
`2 F`. -/
example (q : (Fin 1 → ℝ) × ℝ) :
    (Matrix.of fun a (A : Fin 1) => fderiv ℝ (fun p => (2 : ℝ) • familyAtlas false p) q
      (Pi.single A 1, 0) a) = (2 : Matrix (Fin 3) (Fin 3) ℝ) * familyScreen := by
  rw [← familyAtlas_screen false q]
  refine screen_family_chart_change (φ := fun z => (2 : ℝ) • z)
    ((familyLinear.differentiableAt).add_const _) ?_ (Eventually.of_forall fun _ => rfl)
  refine ((hasFDerivAt_id _).const_smul (2 : ℝ)).congr_fderiv ?_
  ext z i
  simp [Matrix.mulVec, dotProduct, Matrix.ofNat_apply]

/-- Witness: every hypothesis of `null_cut_area_le_of_atlas_generator_family` holds together for two
overlapping charts related by a translation, the families `familyAtlas`, and the cuts `s = 0`
(standard chart) and `s = 2` (translated chart). -/
example : (∫ y, Real.sqrt
      ((Matrix.of fun a (A : Fin 1) => fderiv ℝ (familyAtlas false) (y, 0) (Pi.single A 1, 0) a)ᵀ *
        eta 3 *
        Matrix.of fun a (A : Fin 1) => fderiv ℝ (familyAtlas false) (y, 0) (Pi.single A 1, 0) a).det
        ∂(Measure.dirac (0 : Fin 1 → ℝ))) ≤
    ∫ y, Real.sqrt
      ((Matrix.of fun a (A : Fin 1) => fderiv ℝ (familyAtlas true) (y, 2) (Pi.single A 1, 0) a)ᵀ *
        eta 3 *
        Matrix.of fun a (A : Fin 1) => fderiv ℝ (familyAtlas true) (y, 2) (Pi.single A 1, 0) a).det
        ∂(Measure.dirac (0 : Fin 1 → ℝ)) := by
  have hgL : IsLorentzianCoordMetric (fun _ => eta 3) univ :=
    ⟨isCoordMetric_const (eta_transpose 3) (eta_isUnit_det 3),
      fun _ _ => ⟨1, by simp, by simp⟩⟩
  have hCovD (y : Fin 3 → ℝ) :
      covDMat (fun _ => eta 3) (fun _ => (![1, 1, 0] : Fin 3 → ℝ)) y = 0 := by
    ext a b
    simp [covDMat, covD, christoffel_const, pd_const]
  have hTransition (i j : Bool) (y : Fin 3 → ℝ) :
      HasFDerivAt (fun z => z + (familyShift j - familyShift i))
        (Matrix.mulVecLin (1 : Matrix (Fin 3) (Fin 3) ℝ)).toContinuousLinearMap y := by
    refine ((hasFDerivAt_id y).add_const _).congr_fderiv ?_
    ext z
    simp
  have hFlow (b : Bool) (y : Fin 1 → ℝ) (s : ℝ) :
      HasDerivAt (fun r => familyAtlas b (y, r)) (![1, 1, 0] : Fin 3 → ℝ) s := by
    have h := (familyLinear.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))).add_const (familyShift b)
    refine h.congr_deriv ?_
    rw [familyLinear_apply]
    ext i
    fin_cases i <;> simp
  refine null_cut_area_le_of_atlas_generator_family (n := 3) (K := Bool) (g := fun _ _ => eta 3)
    (U := fun _ => univ) (v := fun _ _ => (![1, 1, 0] : Fin 3 → ℝ))
    (φ := fun i j z => z + (familyShift j - familyShift i)) (dφ := fun _ _ _ => 1)
    (fun _ => hgL) (fun _ _ => contDiffOn_const)
    (fun _ y _ d => by simp [covD, christoffel_const, pd_const])
    (fun _ _ _ => by simp [eta, etaDiag, dotProduct, mulVec_diagonal, Fin.sum_univ_three])
    (fun i j y _ _ => hTransition i j y) (fun _ _ _ _ _ => by simp)
    (by norm_num) (by simp) (Measure.dirac 0) familyDomain familyAtlas
    (fun _ => 2) (fun _ => false) (fun _ => true) (fun _ => by norm_num)
    (fun b => by
      cases b
      · exact isOpen_lt continuous_snd continuous_const
      · exact isOpen_lt continuous_const continuous_snd)
    (fun _ => (familyLinear.contDiff.add contDiff_const).contDiffOn)
    (fun _ s _ => by
      by_cases hs : s < 1
      · exact ⟨false, hs⟩
      · exact ⟨true, show 0 < s by linarith [not_lt.mp hs]⟩)
    (fun _ => show (0 : ℝ) < 1 by norm_num) (fun _ => show (0 : ℝ) < 2 by norm_num)
    (fun _ _ _ => mem_univ _) (fun b y s _ => hFlow b y s)
    (fun i j q _ _ => by
      show familyLinear q + familyShift j =
        familyLinear q + familyShift i + (familyShift j - familyShift i)
      abel)
    (fun _ _ _ _ _ => by simp)
    (fun _ _ _ _ _ => by simp [Lightlike.rotation, hCovD])
    (fun _ _ _ _ _ => by
      simp [ricci_eq_zero_of_riemann_eq_zero (fun ρ σ μ ν => riemann_const _ ρ σ μ ν _)])
    (fun _ => by
      simp only [familyAtlas_screen]
      funext A
      fin_cases A
      simp [familyScreen, eta, etaDiag, mulVec, dotProduct, Fin.sum_univ_three])
    (fun _ => by
      simp only [familyAtlas_screen, familyScreen_area]
      norm_num)
    (by simp only [familyAtlas_screen]; exact integrable_const _)
    (by simp only [familyAtlas_screen]; exact integrable_const _)

end CoelestisTest.GeneralRelativity
