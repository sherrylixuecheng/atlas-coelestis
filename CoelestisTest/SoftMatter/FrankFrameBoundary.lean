import Coelestis.SoftMatter.FrankFrameBoundary

/-! PS-54 · Constant director fields have zero flux on a nondegenerate box (part of PS-15). -/

set_option autoImplicit false
open MeasureTheory Set

namespace Coelestis.SoftMatter

example :
    (∫ x in Icc (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ),
      frankSaddleDensity (0 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
  have h := frank_saddleSplay_box_flux
    (0 : Fin 3 → ℝ) 1 (by norm_num) (fun _ => Pi.single 2 1) (fun _ => 0)
    (fun _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ => hasFDerivAt_const _ _)
    (fun _ _ _ => hasFDerivAt_const _ _)
    (by simp) (by simp)
    (by simp [frankSaddleDensity])
  simpa [frankSaddleSplayCurrent, Matrix.zero_apply] using h

/-! ### A splay field with non-zero gradient -/

/-- The non-unit splay field `n(x) = (x₀, x₁, 0)`. -/
private def splayN (y : Fin 3 → ℝ) (i : Fin 3) : ℝ := if i = 2 then 0 else y i

/-- Its constant gradient `A = diag(1, 1, 0)`. -/
private def splayA (_ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]

/-- Componentwise derivatives of `n`. -/
private noncomputable def splayDn (_ : Fin 3 → ℝ) (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  if i = 2 then 0 else ContinuousLinearMap.proj i

/-- Non-zero-gradient witness of `frank_saddleSplay_box_flux` on the unit cube: the bulk density
is `(tr A)² − tr(A²) = 4 − 2 = 2` everywhere, and by hand the faces `x₀ = 1`, `x₁ = 1` each carry
flux `1`. -/
example :
    (∫ x in Icc (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ), frankSaddleDensity (splayA x)) =
      ∑ j : Fin 3,
        ((∫ x in Icc ((0 : Fin 3 → ℝ) ∘ j.succAbove) ((1 : Fin 3 → ℝ) ∘ j.succAbove),
          frankSaddleSplayCurrent (splayN (j.insertNth ((1 : Fin 3 → ℝ) j) x))
            (splayA (j.insertNth ((1 : Fin 3 → ℝ) j) x)) j) -
        (∫ x in Icc ((0 : Fin 3 → ℝ) ∘ j.succAbove) ((1 : Fin 3 → ℝ) ∘ j.succAbove),
          frankSaddleSplayCurrent (splayN (j.insertNth ((0 : Fin 3 → ℝ) j) x))
            (splayA (j.insertNth ((0 : Fin 3 → ℝ) j) x)) j)) :=
  frank_saddleSplay_box_flux 0 1 (by norm_num) splayN splayA splayDn (fun _ _ _ => 0)
    (fun x i => by
      by_cases h : i = 2
      · subst h
        simpa [splayN, splayDn] using hasFDerivAt_const (0 : ℝ) x
      · have hfun : (fun y => splayN y i) = fun y => y i := by funext y; simp [splayN, h]
        rw [hfun, show splayDn x i = ContinuousLinearMap.proj i by simp [splayDn, h]]
        exact hasFDerivAt_apply i x)
    (fun x i j => by simpa [splayA] using hasFDerivAt_const _ x)
    (fun x i j => by
      fin_cases i <;> fin_cases j <;> simp [splayDn, splayA, Matrix.diagonal])
    (fun _ _ _ _ => rfl)
    (by unfold splayA; exact continuous_const.integrableOn_Icc)

/-- Known answer: the saddle-splay density of `A = diag(1, 1, 0)` is `2`. -/
example : frankSaddleDensity (splayA 0) = 2 := by
  norm_num [frankSaddleDensity, splayA, Matrix.diagonal_mul_diagonal, Matrix.trace,
    Fin.sum_univ_three]

end Coelestis.SoftMatter
