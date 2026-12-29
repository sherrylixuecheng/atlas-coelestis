import Coelestis.CriticalPhenomena.WidomScaling
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# CP-10 · Widom scaling of the spontaneous magnetization from the positive-field side

At a zero-field cusp the signed magnetization of the positive-field branch
is the negative right field derivative of the singular free energy.
Widom homogeneity and field concavity at the reference temperature
`t = -1` imply that the right derivative exists on the entire ordered branch.
It scales exactly as `(-t)^β` times the reference amplitude.

Field-reflection symmetry then gives the opposite left derivative. A nonzero
reference amplitude rules out ordinary two-sided differentiability at zero
field. The homogeneity and reference concavity are model hypotheses.
-/

set_option autoImplicit false

open Set

namespace Coelestis.CriticalPhenomena

/-- The negative right field derivative at zero field. -/
noncomputable def widomRightFieldMagnetization (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  -derivWithin (f t) (Ioi 0) 0

/-- The right derivative exists and yields the Widom magnetization power law in the ordered phase. -/
theorem widom_rightFieldMagnetization_power_law {f : ℝ → ℝ → ℝ} {aT aH : ℝ}
    (haT : 0 < aT) (hConcave : ConcaveOn ℝ univ (f (-1)))
    (hHom : ∀ l : ℝ, 0 < l → ∀ t h : ℝ, f (l ^ aT * t) (l ^ aH * h) = l * f t h)
    {t : ℝ} (ht : t < 0) :
    HasDerivWithinAt (f t) (-((-t) ^ widomBeta aT aH *
      widomRightFieldMagnetization f (-1))) (Ioi 0) 0 ∧
    widomRightFieldMagnetization f t =
      (-t) ^ widomBeta aT aH * widomRightFieldMagnetization f (-1) := by
  have hRefNeg := hConcave.neg.hasDerivWithinAt_rightDeriv_of_mem_interior
    (x := (0 : ℝ)) (by simp)
  have hRefExists : DifferentiableWithinAt ℝ (f (-1)) (Ioi 0) 0 := by
    simpa only [neg_neg] using hRefNeg.neg.differentiableWithinAt
  have hRef := hRefExists.hasDerivWithinAt
  let l := (-t) ^ ((1 : ℝ) / aT)
  let c := l ^ aH
  have hTPos : 0 < -t := neg_pos.mpr ht
  have hL : 0 < l := Real.rpow_pos_of_pos hTPos _
  have hC : 0 < c := Real.rpow_pos_of_pos hL _
  have hTemp : l ^ aT = -t := by
    unfold l
    rw [← Real.rpow_mul hTPos.le, one_div_mul_cancel haT.ne', Real.rpow_one]
  have hScale (h : ℝ) : f t h = l * f (-1) (h / c) := by
    have hf := hHom l hL (-1) (h / c)
    change f (l ^ aT * (-1)) (c * (h / c)) = _ at hf
    rwa [hTemp, mul_neg_one, neg_neg, mul_div_cancel₀ _ hC.ne'] at hf
  have hMaps : MapsTo (fun h : ℝ => h / c) (Ioi 0) (Ioi 0) :=
    fun _ hh => div_pos hh hC
  have hInner : HasDerivWithinAt (fun h : ℝ => h / c) (1 / c) (Ioi 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).div_const c).hasDerivWithinAt
  have hChain := hRef.comp_of_eq 0 hInner hMaps (zero_div c).symm
  have hDeriv := (hChain.const_mul l).congr (fun h _ => hScale h) (hScale 0)
  have hFactor : l / c = (-t) ^ widomBeta aT aH := by
    change (-t) ^ ((1 : ℝ) / aT) / (((-t) ^ ((1 : ℝ) / aT)) ^ aH) = _
    rw [← Real.rpow_mul hTPos.le, ← Real.rpow_sub hTPos]
    congr 1
    unfold widomBeta
    ring
  have hScaled : HasDerivWithinAt (f t) (-((-t) ^ widomBeta aT aH *
      widomRightFieldMagnetization f (-1))) (Ioi 0) 0 := by
    apply hDeriv.congr_deriv
    rw [← hFactor, widomRightFieldMagnetization]
    ring
  refine ⟨hScaled, ?_⟩
  unfold widomRightFieldMagnetization at hScaled ⊢
  rw [hScaled.derivWithin (uniqueDiffWithinAt_Ioi 0), neg_neg]

/-- With even field dependence and nonzero reference magnetization, the left derivative has
the opposite sign to the right derivative, and the zero-field free energy has a cusp. -/
theorem widom_even_field_cusp_of_nonzero_magnetization {f : ℝ → ℝ → ℝ} {aT aH : ℝ}
    (haT : 0 < aT) (hConcave : ConcaveOn ℝ univ (f (-1)))
    (hHom : ∀ l : ℝ, 0 < l → ∀ t h : ℝ, f (l ^ aT * t) (l ^ aH * h) = l * f t h)
    {t : ℝ} (ht : t < 0) (hEven : (f t).Even)
    (hNonzero : widomRightFieldMagnetization f (-1) ≠ 0) :
    HasDerivWithinAt (f t) ((-t) ^ widomBeta aT aH *
      widomRightFieldMagnetization f (-1)) (Iio 0) 0 ∧
    ¬ DifferentiableAt ℝ (f t) 0 := by
  let m := (-t) ^ widomBeta aT aH * widomRightFieldMagnetization f (-1)
  have hm : m ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos (neg_pos.mpr ht) _).ne' hNonzero
  have hRight : HasDerivWithinAt (f t) (-m) (Ioi 0) 0 :=
    (widom_rightFieldMagnetization_power_law haT hConcave hHom ht).1
  have hLeft : HasDerivWithinAt (f t) m (Iio 0) 0 := by
    have hMaps : MapsTo (fun h : ℝ => -h) (Iio 0) (Ioi 0) :=
      fun _ hh => mem_Ioi.2 (neg_pos.mpr (mem_Iio.1 hh))
    have hInner : HasDerivWithinAt (fun h : ℝ => -h) (-1) (Iio 0) 0 :=
      (hasDerivAt_neg' (0 : ℝ)).hasDerivWithinAt
    have hChain := hRight.comp_of_eq 0 hInner hMaps (neg_zero).symm
    have h := hChain.congr (fun h _ => (hEven h).symm) (hEven 0).symm
    exact h.congr_deriv (by ring)
  refine ⟨hLeft, ?_⟩
  intro hDiff
  have hRightEq := hDiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)
  have hLeftEq := hDiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)
  rw [hRight.derivWithin (uniqueDiffWithinAt_Ioi 0)] at hRightEq
  rw [hLeft.derivWithin (uniqueDiffWithinAt_Iio 0)] at hLeftEq
  exact hm (by linarith)

end Coelestis.CriticalPhenomena
