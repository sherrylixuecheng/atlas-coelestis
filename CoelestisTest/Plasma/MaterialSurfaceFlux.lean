import Coelestis.Plasma.MaterialSurfaceFlux

set_option autoImplicit false

namespace Coelestis.Plasma

/-- A stationary orthonormal flux frame has nonzero signed flux. -/
example : (materialFluxFrame ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]).det = 1 := by
  norm_num [Matrix.det_fin_three, materialFluxFrame, Matrix.of_apply]

/-- The same frame witnesses the material derivative hypotheses with zero velocity gradient. -/
example (t : ℝ) :
    HasDerivAt (fun _ : ℝ => (materialFluxFrame ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]).det)
      0 t := by
  refine hasDerivAt_materialFluxFrame_det
    (fun _ => ![1, 0, 0]) (fun _ => ![0, 1, 0]) (fun _ => ![0, 0, 1]) 0 t ?_ ?_ ?_
  · intro i
    simpa using hasDerivAt_const t ((![1, 0, 0] : Fin 3 → ℝ) i)
  · intro i
    simpa using hasDerivAt_const t ((![0, 1, 0] : Fin 3 → ℝ) i)
  · intro i
    simpa using hasDerivAt_const t ((![0, 0, 1] : Fin 3 → ℝ) i)

/-! PL-71: a compressible stretching flow. The velocity gradient `A = diag(1, 1, 0)` has
divergence `2`; the tangents stretch as `eᵗ e₀`, `eᵗ e₁`, and the field is diluted as
`e^{-2t} e₂`. Every column evolves, yet the signed flux `e^{-2t} eᵗ eᵗ` is constant. -/

private def stretchA : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
private noncomputable def stretchB (s : ℝ) : Fin 3 → ℝ := ![0, 0, Real.exp (-2 * s)]
private noncomputable def stretchU (s : ℝ) : Fin 3 → ℝ := ![Real.exp s, 0, 0]
private noncomputable def stretchV (s : ℝ) : Fin 3 → ℝ := ![0, Real.exp s, 0]

private lemma stretchB_deriv (t : ℝ) (i : Fin 3) : HasDerivAt (fun s => stretchB s i)
    (stretchA.mulVec (stretchB t) i -
      (stretchA 0 0 + stretchA 1 1 + stretchA 2 2) * stretchB t i) t := by
  fin_cases i
  · simpa [stretchA, stretchB, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      hasDerivAt_const t (0 : ℝ)
  · simpa [stretchA, stretchB, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      hasDerivAt_const t (0 : ℝ)
  · show HasDerivAt (fun s => stretchB s 2) (stretchA.mulVec (stretchB t) 2 -
      (stretchA 0 0 + stretchA 1 1 + stretchA 2 2) * stretchB t 2) t
    have h1 : stretchA.mulVec (stretchB t) 2 = 0 := by
      simp [stretchA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h2 : stretchA 0 0 + stretchA 1 1 + stretchA 2 2 = 2 := by
      norm_num [stretchA]
    have h3 : stretchB t 2 = Real.exp (-2 * t) := by
      simp [stretchB]
    show HasDerivAt (fun s => Real.exp (-2 * s)) _ t
    rw [h1, h2, h3]
    have h := ((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp
    convert h using 1
    ring

private lemma stretchU_deriv (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => stretchU s i) (stretchA.mulVec (stretchU t) i) t := by
  fin_cases i
  · simpa [stretchA, stretchU, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      Real.hasDerivAt_exp t
  all_goals simpa [stretchA, stretchU, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      hasDerivAt_const t (0 : ℝ)

private lemma stretchV_deriv (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => stretchV s i) (stretchA.mulVec (stretchV t) i) t := by
  fin_cases i
  · simpa [stretchA, stretchV, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      hasDerivAt_const t (0 : ℝ)
  · simpa [stretchA, stretchV, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      Real.hasDerivAt_exp t
  · simpa [stretchA, stretchV, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      hasDerivAt_const t (0 : ℝ)

/-- The signed flux density of the stretching frame is stationary. -/
example (t : ℝ) :
    HasDerivAt (fun s => (materialFluxFrame (stretchB s) (stretchU s) (stretchV s)).det) 0 t :=
  hasDerivAt_materialFluxFrame_det stretchB stretchU stretchV stretchA t
    (stretchB_deriv t) (stretchU_deriv t) (stretchV_deriv t)

/-- `material_surface_flux_eq` on a one-label surface with the stretching frame. -/
example (s t : ℝ) :
    (∫ _x, (materialFluxFrame (stretchB t) (stretchU t) (stretchV t)).det
        ∂(MeasureTheory.Measure.dirac ())) =
      ∫ _x, (materialFluxFrame (stretchB s) (stretchU s) (stretchV s)).det
        ∂(MeasureTheory.Measure.dirac ()) :=
  material_surface_flux_eq (MeasureTheory.Measure.dirac ()) (fun _ => stretchB)
    (fun _ => stretchU) (fun _ => stretchV) (fun _ _ => stretchA)
    (fun _ t i => stretchB_deriv t i) (fun _ t i => stretchU_deriv t i)
    (fun _ t i => stretchV_deriv t i) s t

end Coelestis.Plasma
