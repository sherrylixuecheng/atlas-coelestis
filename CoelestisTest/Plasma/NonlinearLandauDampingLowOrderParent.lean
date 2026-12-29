import Coelestis.Plasma.NonlinearLandauDampingLowOrderParent

/-! # PL-16 tests

The one-dimensional printed moment and Sobolev floors admit a nonzero real
interaction and a zero perturbation. The first harmonic has unit coefficient.
-/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma LandauDamping.IndepMV MeasureTheory
open scoped ContDiff

private noncomputable def firstHarmonicPotential (k : Fin 1 → ℤ) : ℂ :=
  if k 0 = 1 ∨ k 0 = -1 then 1 else 0

example : firstHarmonicPotential (fun _ => 1) = 1 := by
  norm_num [firstHarmonicPotential]

private theorem firstHarmonicPotential_conj (k : Fin 1 → ℤ) :
    firstHarmonicPotential (-k) = star (firstHarmonicPotential k) := by
  simp [firstHarmonicPotential, neg_eq_iff_eq_neg, or_comm]

private theorem firstHarmonicPotential_bound (k : Fin 1 → ℤ) :
    ‖firstHarmonicPotential k‖ ≤ (1 : ℝ) * freqNorm k ^ (-2 : ℝ) := by
  by_cases h : k 0 = 1 ∨ k 0 = -1
  · have hfreq : freqNorm k = 1 := by
      rcases h with h | h <;> norm_num [freqNorm, freqSq, Fin.sum_univ_one, h]
    simp [firstHarmonicPotential, h, hfreq]
  · simp [firstHarmonicPotential, h]
    positivity

private theorem zeroSourceDatum :
    SourceDatum (d := 1) 7 2 (1 / 2) (fun _ _ => 0) (fun _ _ _ => 0) := by
  refine ⟨contDiff_const, fun _ _ _ => rfl, ?_, ?_, fun _ _ => star_zero ℂ⟩
  · intro alpha hAlpha x v
    simp
  · intro alpha hAlpha
    simp [FiniteGevreyCoeff, Function.uncurry_def, aestronglyMeasurable_const]

example :
    ∃ C Cfield : ℝ, 0 < C ∧ 0 < Cfield ∧
      NonlinearLandauDampingConclusion 1 firstHarmonicPotential (1 / 2) 2 1 7 2 1
        C Cfield 0 (0 : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ) (fun _ _ => 0) := by
  obtain ⟨delta, hdelta, hconstants⟩ :=
    nonlinearLandauDamping_on_torus_lowOrder 1 1 (1 / 2) 3 2 1 7 7 (by decide) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide)
  obtain ⟨eps, C, Cfield, heps, hC, hCfield, hsolution⟩ := hconstants 0 le_rfl hdelta.le
  refine ⟨C, Cfield, hC, hCfield, ?_⟩
  have hsize : sourceDatumSize zeroSourceDatum = 0 := by simp [sourceDatumSize]
  have hz := hsolution 2 1 (by decide) (by decide) (by decide) firstHarmonicPotential
    (by norm_num [firstHarmonicPotential]) firstHarmonicPotential_conj
    (fun k _ => firstHarmonicPotential_bound k) (0 : SchwartzMap _ ℂ) (fun _ _ => 0)
    (by simp) (by intro alpha hAlpha v; simp)
    (by intro alpha hAlpha; simp [FiniteAnalyticCoeff, aestronglyMeasurable_const])
    (by simp [analyticVelNorm]) (fun _ _ => 0) (fun _ _ _ => 0) zeroSourceDatum
    (by simpa only [hsize] using heps.le) (by simp [HasZeroTotalMass])
  simpa only [hsize] using hz

end CoelestisTest.Plasma
