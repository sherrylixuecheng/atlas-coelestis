import Coelestis.Elasticity.BurgersLiftedFrank

/-! EA-08 tests: a one-dimensional sampled ring carrying a unit Burgers vector.

Take `E = ℝ`, lattice `L = ℤ`, separation radius `r = 1/2`, and three sites sampled at
`0, 1/3, 2/3` in `ℝ/ℤ`. The short bond representatives are `±1/3`; around the triangle
`0 → 1 → 2 → 0` they add up to the nonzero lattice vector `1`. -/

set_option autoImplicit false

open Set Filter Topology
namespace Coelestis.Elasticity

example : burgersTriangle (fun i j : ℤ => j - i) 0 1 4 = 0 := by
  norm_num [burgersTriangle]

example : burgersTriangle (fun i j : ℤ => if i = 2 ∧ j = 0 then 1 else j - i) 0 1 2 = 3 := by
  norm_num [burgersTriangle]

/-- The integer lattice in `ℝ`. -/
private noncomputable def intLattice : AddSubgroup ℝ := AddSubgroup.zmultiples 1

/-- Sample positions `0, 1/3, 2/3`. -/
private noncomputable def samplePos (i : Fin 3) : ℝ := (i.val : ℝ) / 3

/-- The lattice translation removed from each bond to make it short. -/
private noncomputable def wrapCount (i j : Fin 3) : ℤ :=
  if i = 0 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then -1 else 0

/-- Short bond representatives. -/
private noncomputable def sampleStep (i j : Fin 3) : ℝ := samplePos j - samplePos i - (wrapCount i j : ℝ)

/-- The sampled displacement in `ℝ/ℤ`. -/
private noncomputable def samplePoint (i : Fin 3) : ℝ ⧸ intLattice := (samplePos i : ℝ ⧸ intLattice)

private lemma intLattice_sep (a : ℝ) (ha : a ∈ intLattice) (hne : a ≠ 0) :
    2 * (1 / 2 : ℝ) ≤ ‖a‖ := by
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hne
  rw [zsmul_eq_mul, mul_one, Real.norm_eq_abs]
  have hInt : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
  have hReal : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hInt
  linarith

private lemma sampleStep_short (i j : Fin 3) : ‖sampleStep i j‖ < 1 / 2 := by
  rw [Real.norm_eq_abs, abs_lt]
  fin_cases i <;> fin_cases j <;> norm_num [sampleStep, samplePos, wrapCount]

private lemma sampleStep_quotient (i j : Fin 3) :
    QuotientAddGroup.mk' intLattice (sampleStep i j) = samplePoint j - samplePoint i := by
  have hWrap : (((wrapCount i j : ℤ) : ℝ) : ℝ ⧸ intLattice) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.intCast_mem_zmultiples_one _)
  rw [QuotientAddGroup.mk'_apply, sampleStep, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub,
    hWrap, sub_zero]
  rfl

/-- Known answer: the circulation around `0 → 1 → 2 → 0` is the unit lattice vector. -/
private lemma sample_burgers_vector : burgersTriangle sampleStep 0 1 2 = 1 := by
  norm_num [burgersTriangle, sampleStep, samplePos, wrapCount]

/-- Non-vacuity witness for `burgers_frank_from_samples`: every hypothesis holds for the
sampled ring, so the nonzero circulation `1` is a lattice vector and the face circulations
of any (possibly degenerate) tetrahedron on the three sites balance. -/
example : burgersTriangle sampleStep 0 1 2 ∈ intLattice ∧
    burgersTriangle sampleStep 1 2 0 + burgersTriangle sampleStep 0 0 2 +
      burgersTriangle sampleStep 0 1 0 + burgersTriangle sampleStep 0 2 1 = 0 := by
  obtain ⟨hLattice, hFrank, _⟩ := burgers_frank_from_samples intLattice (1 / 2) intLattice_sep
    samplePoint sampleStep sampleStep_short sampleStep_quotient
  exact ⟨hLattice 0 1 2, hFrank 0 1 2 0⟩

/-- A constant Burgers vector along a sampled line. -/
private noncomputable def chainB : ℕ → ℝ := fun _ => burgersTriangle sampleStep 0 1 2

/-- Non-vacuity witness for `burgers_transport_sampled_line`: the unit Burgers vector is
transported along a two-step chain of cells whose two remaining faces are clean.
The cells are degenerate (`a = b`), which the hypotheses allow. -/
example : chainB 2 = chainB 0 ∧ chainB 2 = 1 := by
  have hClean₁ : burgersTriangle sampleStep 0 0 2 = 0 := by
    norm_num [burgersTriangle, sampleStep, samplePos, wrapCount]
  have hClean₂ : burgersTriangle sampleStep 0 1 0 = 0 := by
    norm_num [burgersTriangle, sampleStep, samplePos, wrapCount]
  exact ⟨burgers_transport_sampled_line intLattice (1 / 2) intLattice_sep samplePoint sampleStep
    sampleStep_short sampleStep_quotient chainB 2
    (fun _ _ => ⟨0, 0, 1, 2, rfl, rfl, hClean₁, hClean₂⟩), sample_burgers_vector⟩

end Coelestis.Elasticity
