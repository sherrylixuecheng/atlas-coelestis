import Coelestis.CriticalPhenomena.WidomScaling
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# One-sided spontaneous magnetization under Widom homogeneity (CP-10)

Theory: below the critical temperature the zero-field magnetization is the one-sided field
derivative of the free energy, because the free energy has a corner at zero field.
Setting: the generalized homogeneity hypothesis of CP-10 with positive thermal power.
Proved: for a free energy even in the field the two-sided quantity `scalingMagnetization f t 0`
is identically zero, so CP-10.3 reads `0 = 0` there; an explicit homogeneous free energy with
nonzero one-sided magnetization; the power law for the one-sided derivative.
Proof sketch: rescale the field by the power of `-t` that brings `t` to `-1` and use the
chain rule within the half-line.
Not covered: existence of the one-sided derivative at `t = -1`, which is a hypothesis.
Catalogue id: CP-10. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open Set

/-- For a free energy even in the field the two-sided zero-field magnetization vanishes. -/
theorem scalingMagnetization_zero_of_even (f : ℝ → ℝ → ℝ) (t : ℝ)
    (hEven : ∀ h, f t (-h) = f t h) : scalingMagnetization f t 0 = 0 := by
  have hReflect : deriv (fun h => f t (-h)) 0 = -deriv (f t) (-0) := deriv_comp_neg (f t) 0
  have hSame : (fun h => f t (-h)) = f t := funext hEven
  rw [hSame, neg_zero] at hReflect
  unfold scalingMagnetization
  linarith

/-- Homogeneous model free energy with a corner at zero field. -/
noncomputable def cornerFreeEnergy (aT aH t h : ℝ) : ℝ := -|h| * |t| ^ ((1 - aH) / aT)

/-- The corner free energy satisfies the Widom homogeneity hypothesis. -/
theorem cornerFreeEnergy_homogeneous {aT : ℝ} (aH : ℝ) (hT : 0 < aT) (l : ℝ) (hl : 0 < l)
    (t h : ℝ) :
    cornerFreeEnergy aT aH (l ^ aT * t) (l ^ aH * h) = l * cornerFreeEnergy aT aH t h := by
  have hlT : 0 < l ^ aT := Real.rpow_pos_of_pos hl _
  have hlH : 0 < l ^ aH := Real.rpow_pos_of_pos hl _
  have hPower : (l ^ aT) ^ ((1 - aH) / aT) = l ^ (1 - aH) := by
    rw [← Real.rpow_mul hl.le, mul_div_cancel₀ _ hT.ne']
  have hProduct : l ^ aH * l ^ (1 - aH) = l := by
    rw [← Real.rpow_add hl, add_sub_cancel, Real.rpow_one]
  unfold cornerFreeEnergy
  rw [abs_mul, abs_mul, abs_of_pos hlT, abs_of_pos hlH,
    Real.mul_rpow hlT.le (abs_nonneg t), hPower]
  linear_combination (-|h| * |t| ^ ((1 - aH) / aT)) * hProduct

/-- The stated two-sided magnetization of the corner free energy is zero, although its
one-sided field derivative at `t < 0` is `-(-t)^β`, which is not zero. -/
theorem widom_two_sided_magnetization_counterexample {aT : ℝ} (aH : ℝ) {t : ℝ} (ht : t < 0) :
    scalingMagnetization (cornerFreeEnergy aT aH) t 0 = 0 ∧
      HasDerivWithinAt (cornerFreeEnergy aT aH t) (-((-t) ^ widomBeta aT aH)) (Ici 0) 0 ∧
      -((-t) ^ widomBeta aT aH) ≠ 0 := by
  have hPos : 0 < (-t) ^ widomBeta aT aH := Real.rpow_pos_of_pos (neg_pos.mpr ht) _
  refine ⟨scalingMagnetization_zero_of_even _ t fun h => ?_, ?_, neg_ne_zero.mpr hPos.ne'⟩
  · simp only [cornerFreeEnergy, abs_neg]
  · have hLine : HasDerivWithinAt (fun h : ℝ => h * -((-t) ^ widomBeta aT aH))
        (1 * -((-t) ^ widomBeta aT aH)) (Ici 0) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).mul_const _).hasDerivWithinAt
    rw [one_mul] at hLine
    refine hLine.congr (fun h hh => ?_) ?_
    · simp only [cornerFreeEnergy, abs_of_nonneg (mem_Ici.mp hh), abs_of_neg ht, widomBeta]
      ring
    · simp [cornerFreeEnergy]

/-- Power law for the one-sided zero-field derivative: if it equals `-m` at `t = -1`, then it
equals `-(-t)^β m` at every `t < 0`. -/
theorem widom_one_sided_magnetization {f : ℝ → ℝ → ℝ} {aT aH m : ℝ} (hT : 0 < aT)
    (hHom : ∀ l : ℝ, 0 < l → ∀ t h : ℝ, f (l ^ aT * t) (l ^ aH * h) = l * f t h)
    (hCorner : HasDerivWithinAt (f (-1)) (-m) (Ici 0) 0) {t : ℝ} (ht : t < 0) :
    HasDerivWithinAt (f t) (-((-t) ^ widomBeta aT aH * m)) (Ici 0) 0 := by
  have hs : 0 < -t := neg_pos.mpr ht
  let l : ℝ := (-t) ^ (1 / aT)
  have hl : 0 < l := Real.rpow_pos_of_pos hs _
  have hlT : l ^ aT = -t := by
    dsimp only [l]
    rw [← Real.rpow_mul hs.le, one_div_mul_cancel hT.ne', Real.rpow_one]
  have hlH : 0 < l ^ aH := Real.rpow_pos_of_pos hl _
  have hBeta : l * (l ^ aH)⁻¹ = (-t) ^ widomBeta aT aH := by
    have hPower : l ^ (1 - aH) = (-t) ^ widomBeta aT aH := by
      dsimp only [l]
      rw [← Real.rpow_mul hs.le, one_div_mul_eq_div, widomBeta]
    rw [← hPower, Real.rpow_sub hl, Real.rpow_one, div_eq_mul_inv]
  have hRepresent (h : ℝ) : f t h = l * f (-1) (h * (l ^ aH)⁻¹) := by
    have hScale := hHom l hl (-1) (h * (l ^ aH)⁻¹)
    have hField : l ^ aH * (h * (l ^ aH)⁻¹) = h := by
      field_simp
    rw [hlT, hField, mul_neg_one, neg_neg] at hScale
    exact hScale
  have hInner : HasDerivWithinAt (fun h : ℝ => h * (l ^ aH)⁻¹) (1 * (l ^ aH)⁻¹) (Ici 0) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul_const _).hasDerivWithinAt
  have hMaps : MapsTo (fun h : ℝ => h * (l ^ aH)⁻¹) (Ici 0) (Ici 0) := fun h hh =>
    mem_Ici.mpr (mul_nonneg (mem_Ici.mp hh) (inv_nonneg.mpr hlH.le))
  have hOuter : HasDerivWithinAt (f (-1)) (-m) (Ici 0) ((fun h : ℝ => h * (l ^ aH)⁻¹) 0) := by
    simpa only [zero_mul] using hCorner
  have hChain := (HasDerivWithinAt.comp (0 : ℝ) hOuter hInner hMaps).const_mul l
  have hValue : l * (-m * (1 * (l ^ aH)⁻¹)) = -((-t) ^ widomBeta aT aH * m) := by
    rw [← hBeta]
    ring
  rw [hValue] at hChain
  exact hChain.congr (fun h _ => hRepresent h) (hRepresent 0)

end Coelestis.CriticalPhenomena
