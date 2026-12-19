import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Asakura–Oosawa depletion potential (PS-16)

For an ideal depletant let its grand potential in accessible volume V be −ΠV.
At fixed colloid exclusion volumes, overlap enlarges the accessible volume
by the excluded-volume intersection, according to inclusion–exclusion.
Subtract the disjoint reference to obtain the exact reduced pair potential.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Finite-container depletion work from supplied exclusion and intersection volumes. -/
theorem depletion_overlap_work (pressure volume excluded₁ excluded₂ overlap : ℝ)
    (hPressure : 0 < pressure) (hOverlap : 0 ≤ overlap) :
    let accessibleDisjoint := volume - excluded₁ - excluded₂
    let accessibleOverlap := volume - (excluded₁ + excluded₂ - overlap)
    let work := -pressure * accessibleOverlap - (-pressure * accessibleDisjoint)
    work = -pressure * overlap ∧ (work < 0 ↔ 0 < overlap) := by
  dsimp
  have hWork : -pressure * (volume - (excluded₁ + excluded₂ - overlap)) -
      -pressure * (volume - excluded₁ - excluded₂) = -pressure * overlap := by ring
  rw [hWork]
  refine ⟨rfl, fun h => ?_, fun h => mul_neg_of_neg_of_pos (neg_neg_of_pos hPressure) h⟩
  rcases hOverlap.eq_or_lt with hZero | hPos
  · rw [← hZero, mul_zero] at h
    exact (lt_irrefl 0 h).elim
  · exact hPos

/-- For parallel plates separated by h, overlap of two exclusion layers of
thickness δ gives the piecewise linear work per area. -/
theorem depletion_plates (pressure δ h : ℝ) (hp : 0 < pressure) (_hd : 0 ≤ δ) (_hh : 0 ≤ h) :
    let work := -pressure * max (2 * δ - h) 0
    (work < 0 ↔ h < 2 * δ) ∧ (2 * δ ≤ h → work = 0) := by
  intro work
  by_cases hlt : h < 2 * δ
  · simp only [work, max_eq_left (sub_nonneg.mpr hlt.le)]
    exact ⟨iff_of_true (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (sub_pos.mpr hlt)) hlt,
      fun he => (hlt.not_ge he).elim⟩
  · simp [work, max_eq_right (sub_nonpos.mpr (le_of_not_gt hlt)), hlt]

/-- Two equal exclusion spheres, separation d ≤ 2R. Integrating both cap
cross sections gives the pair work. -/
theorem depletion_spheres (pressure R d : ℝ) (hp : 0 < pressure) (hd : 0 ≤ d) (h : d ≤ 2 * R) :
    let work := -pressure * (2 * ∫ z in (d/2)..R, Real.pi * (R^2 - z^2))
    work = -pressure * Real.pi * (4 * R + d) * (2 * R - d)^2 / 12 ∧
      (work < 0 ↔ d < 2 * R) := by
  intro work
  have he : work = -pressure * Real.pi * (4 * R + d) * (2 * R - d)^2 / 12 := by
    unfold work
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (intervalIntegrable_const) ((show Continuous (fun z : ℝ => z^2) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_pow]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring
  refine ⟨he, ?_⟩
  rw [he]
  rcases h.eq_or_lt with heq | hlt
  · simp [heq]
  · have hpos : 0 < 4 * R + d := by linarith
    have hs : 0 < 2 * R - d := by linarith
    rw [neg_mul, neg_mul, neg_mul, neg_div]
    exact iff_of_true (neg_neg_of_pos (by positivity)) hlt

end Coelestis.SoftMatter
