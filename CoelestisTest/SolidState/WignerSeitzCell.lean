import Coelestis.SolidState.WignerSeitzCell

/-!
# Tests for the Wigner–Seitz cell (SS-42)

* Non-vacuity: for the square lattice `ℤ²` spanned by the standard basis of `ℝ²`, the origin lies
  in the open cell, so the hypotheses of the no-overlap theorems hold together; the covering
  theorem applies at every point.
* Known answers: the closed cell of the zero lattice is all of `ℝ²`; a nonzero lattice vector is
  never in the open cell; for the square lattice the radius bound `∑ i, ‖b i‖` equals `2`.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.WignerSeitzCellTest

open Coelestis.SolidState
open Submodule

/-- The standard basis of `ℝ²`, spanning the square lattice `ℤ²`. -/
private noncomputable abbrev b2 : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- The origin lies in the open Wigner–Seitz cell of every lattice. -/
private theorem zero_mem_wignerSeitzOpenCell (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ wignerSeitzOpenCell L := by
  intro v _ hv0
  simpa using norm_pos_iff.mpr hv0

/-- Joint witness for the no-overlap theorem: `x = y = 0` in the square lattice. -/
example : (0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
  eq_of_mem_wignerSeitzOpenCell (span ℤ (Set.range b2)) (zero_mem_wignerSeitzOpenCell _)
    (zero_mem_wignerSeitzOpenCell _) (by rw [sub_zero]; exact Submodule.zero_mem _)

/-- The covering theorem at an arbitrary point of `ℝ²`. -/
example (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ v ∈ span ℤ (Set.range b2), x - v ∈ wignerSeitzCell (span ℤ (Set.range b2)) :=
  exists_sub_mem_wignerSeitzCell b2 x

/-- Known answer: the closed cell of the zero lattice is the whole space. -/
private theorem wignerSeitzCell_bot :
    wignerSeitzCell (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) = Set.univ := by
  ext x
  simp [wignerSeitzCell]

/-- Known answer: the lattice vector `e₀` is not in the open cell, since it is closer to itself
(`‖e₀ - e₀‖ = 0`) than to `0`. -/
private theorem basis_not_mem_wignerSeitzOpenCell :
    b2 0 ∉ wignerSeitzOpenCell (span ℤ (Set.range b2)) := by
  intro h
  have hlt := h (b2 0) (Submodule.subset_span (Set.mem_range_self 0)) (b2.ne_zero 0)
  rw [sub_self, norm_zero] at hlt
  exact absurd hlt (not_lt.mpr (norm_nonneg _))

/-- Known answer: for the square lattice the radius bound is `‖e₀‖ + ‖e₁‖ = 2`. -/
private theorem square_radius : ∑ i, ‖b2 i‖ = 2 := by
  norm_num [Fin.sum_univ_two]

/-- Hence the closed cell of the square lattice lies in the closed ball of radius `2`. -/
example : wignerSeitzCell (span ℤ (Set.range b2)) ⊆ Metric.closedBall 0 2 := by
  rw [← square_radius]
  exact wignerSeitzCell_subset_closedBall b2

/-- The nonzero point `(1/4, 0)`. -/
private noncomputable abbrev quarter : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 4)

/-- Known answer: `(1/4, 0)` lies in the open cell of the square lattice. Every nonzero lattice
vector `(m, k)` has `(1/4 − m)² + k² ≥ 9/16 > 1/16 = ‖(1/4, 0)‖²`. -/
private theorem quarter_mem_wignerSeitzOpenCell :
    quarter ∈ wignerSeitzOpenCell (span ℤ (Set.range b2)) := by
  intro v hv hv0
  rw [Module.Basis.mem_span_iff_repr_mem] at hv
  obtain ⟨m, hm⟩ := hv 0
  obtain ⟨k, hk⟩ := hv 1
  simp only [b2, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    algebraMap_int_eq, eq_intCast] at hm hk
  have hmk : m ≠ 0 ∨ k ≠ 0 := by
    by_contra! h
    apply hv0
    ext i
    fin_cases i
    · simp [← hm, h.1]
    · simp [← hk, h.2]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_lt_sqrt (by positivity)
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, quarter,
    PiLp.single_apply, ← hm, ← hk]
  norm_num
  rcases hmk with hm0 | hk0
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hm0
    have hsq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith [abs_nonneg (m : ℝ), sq_abs (m : ℝ)]
    nlinarith [sq_nonneg (k : ℝ), sq_abs (m : ℝ), abs_nonneg (m : ℝ)]
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hk0
    nlinarith [sq_nonneg ((1 : ℝ) / 4 - m), sq_abs (k : ℝ), abs_nonneg (k : ℝ)]

/-- No overlap at a nonzero point: `(1/4, 0) + e₁` is not in the closed cell, because the
translation `e₁` is a nonzero lattice vector. -/
example : quarter + b2 1 ∉ wignerSeitzCell (span ℤ (Set.range b2)) := by
  intro h
  exact b2.ne_zero 1 (eq_zero_of_mem_wignerSeitzOpenCell_of_add_mem _
    (Submodule.subset_span (Set.mem_range_self 1)) quarter_mem_wignerSeitzOpenCell h)

end Coelestis.SolidState.WignerSeitzCellTest
