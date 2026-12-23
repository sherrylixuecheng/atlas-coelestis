import Coelestis.Plasma.WoltjerPeriodicHelicity

/-!
# Tests for PL-12 · Helicity invariance on the periodic unit cube

Known answers for the definitions (cube volume, coordinate derivatives, the curl of a rigid
rotation field) and a witness that the hypotheses of the conservation theorem hold together.
-/

set_option autoImplicit false

namespace Coelestis.Plasma.Test

open Coelestis.Plasma MeasureTheory Set Matrix

/-- The unit cube has volume one, so a constant integrates to itself. -/
example (c : ℝ) : torusIntegral (fun _ => c) = c := by
  simp [torusIntegral, Measure.real, Real.volume_Icc_pi]

/-- Coordinate derivatives of coordinate functions. -/
private lemma torusPartial_coord (i j : Fin 3) (x : Fin 3 → ℝ) :
    torusPartial i (fun y => y j) x = (Pi.single i 1 : Fin 3 → ℝ) j := by
  unfold torusPartial
  rw [(hasFDerivAt_apply j x).fderiv]
  rfl

/-- Coordinate derivatives of negated coordinate functions. -/
private lemma torusPartial_neg_coord (i j : Fin 3) (x : Fin 3 → ℝ) :
    torusPartial i (fun y => -(y j)) x = -(Pi.single i 1 : Fin 3 → ℝ) j := by
  unfold torusPartial
  have h : HasFDerivAt (fun y : Fin 3 → ℝ => -(y j))
      (-(ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    (hasFDerivAt_apply j x).neg
  rw [h.fderiv]
  rfl

/-- The rigid rotation potential `(-y, x, 0)` has curl `(0, 0, 2)`. -/
example (x : Fin 3 → ℝ) :
    torusCurl (fun y => ![-(y 1), y 0, 0]) x = ![0, 0, 2] := by
  have hConst (i : Fin 3) : torusPartial i (fun _ : Fin 3 → ℝ => (0 : ℝ)) x = 0 := by
    simp [torusPartial]
  ext k
  fin_cases k <;>
    simp only [torusCurl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hConst, torusPartial_coord, torusPartial_neg_coord] <;>
    norm_num [Pi.single_apply]

/-- A constant periodic potential with arbitrary velocity satisfies every hypothesis of the
conservation theorem. -/
example (c : Fin 3 → ℝ) (v : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (t : ℝ) :
    torusHelicity ((fun _ _ => c : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) t) =
      torusHelicity ((fun _ _ => c : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) 0) := by
  refine torusHelicity_conserved (fun _ _ => c) v (fun _ _ => 0) contDiff_const
    (fun _ _ _ => rfl) (fun _ => contDiff_const) (fun _ _ _ => rfl) (fun s x => ?_) t
  have hCurl : torusCurl (fun _ => c) x = 0 := by
    ext k; fin_cases k <;> simp [torusCurl, torusPartial]
  have hGrad : torusGrad (fun _ => (0 : ℝ)) x = 0 := by
    ext k; simp [torusGrad, torusPartial]
  simp only [hCurl, hGrad, map_zero, sub_zero]
  exact hasDerivAt_const s c

end Coelestis.Plasma.Test
