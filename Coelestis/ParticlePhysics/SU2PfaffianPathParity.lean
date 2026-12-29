import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring

/-!
# PP-14 · Endpoint parity of a finite Pfaffian path

A real Pfaffian in a fixed oriented basis is a scalar function along the
path. Suppose its zeros in a compact interval are exactly a finite set of
interior simple crossings. Divide out one crossing using the continuously
extended difference quotient. The quotient removes that root, leaves all
other roots simple and contributes opposite endpoint factors. The path
with no roots has constant sign by the intermediate value theorem. This
proves the endpoint sign parity without supplying sign transitions chamber
by chamber. Producing a Dirac normal form and computing the continuum
mod-two index are separate steps.
-/

set_option autoImplicit false
open Set Filter

namespace Coelestis.ParticlePhysics

/-- A scalar Pfaffian path changes endpoint sign with the parity of its simple zeros. -/
theorem su2_pfaffian_path_simple_zero_parity (a b : ℝ) (hab : a ≤ b)
    (crossings : Finset ℝ) (p : ℝ → ℝ) (hContinuous : ContinuousOn p (Icc a b))
    (hInterior : ∀ x ∈ crossings, x ∈ Ioo a b)
    (hZeros : ∀ x ∈ Icc a b, p x = 0 ↔ x ∈ crossings)
    (hSimple : ∀ x ∈ crossings, DifferentiableAt ℝ p x ∧ deriv p x ≠ 0) :
    0 < (-1 : ℝ) ^ crossings.card * p a * p b := by
  classical
  induction crossings using Finset.induction_on generalizing p with
  | empty =>
    simp only [Finset.card_empty, pow_zero, one_mul]
    have hNoZero (x : ℝ) (hx : x ∈ Icc a b) : p x ≠ 0 := by
      intro h
      simpa using (hZeros x hx).mp h
    rcases lt_or_gt_of_ne (hNoZero a (left_mem_Icc.mpr hab)) with ha | ha
    · have hb : p b < 0 := by
        by_contra! hb
        obtain ⟨x, hx, hz⟩ := intermediate_value_Icc hab hContinuous
          (show (0 : ℝ) ∈ Icc (p a) (p b) from ⟨ha.le, hb⟩)
        exact hNoZero x hx hz
      exact mul_pos_of_neg_of_neg ha hb
    · have hb : 0 < p b := by
        by_contra! hb
        obtain ⟨x, hx, hz⟩ := intermediate_value_Icc' hab hContinuous
          (show (0 : ℝ) ∈ Icc (p b) (p a) from ⟨hb, ha.le⟩)
        exact hNoZero x hx hz
      exact mul_pos ha hb
  | @insert r crossings hr ih =>
    have hrInside := hInterior r (Finset.mem_insert_self r crossings)
    have hrIcc : r ∈ Icc a b := ⟨hrInside.1.le, hrInside.2.le⟩
    have hrZero : p r = 0 := (hZeros r hrIcc).mpr (Finset.mem_insert_self r crossings)
    have hrSimple := hSimple r (Finset.mem_insert_self r crossings)
    let g := dslope p r
    have hFactor (x : ℝ) : (x - r) * g x = p x := by
      simpa only [g, smul_eq_mul] using sub_smul_dslope_of_zero hrZero x
    have hContinuousG : ContinuousOn g (Icc a b) := by
      intro x hx
      by_cases hxr : x = r
      · subst x
        exact (continuousAt_dslope_same.mpr hrSimple.1).continuousWithinAt
      · exact (continuousWithinAt_dslope_of_ne hxr).mpr (hContinuous x hx)
    have hInteriorG (x : ℝ) (hx : x ∈ crossings) : x ∈ Ioo a b :=
      hInterior x (Finset.mem_insert_of_mem hx)
    have hZerosG (x : ℝ) (hx : x ∈ Icc a b) : g x = 0 ↔ x ∈ crossings := by
      by_cases hxr : x = r
      · subst x
        simp [g, hr, hrSimple.2]
      · have h := hZeros x hx
        rw [← hFactor x, mul_eq_zero, or_iff_right (sub_ne_zero.mpr hxr)] at h
        simpa [hxr] using h
    have hSimpleG (x : ℝ) (hx : x ∈ crossings) : DifferentiableAt ℝ g x ∧ deriv g x ≠ 0 := by
      have hxr : x ≠ r := by
        intro h
        subst x
        exact hr hx
      have hxSimple := hSimple x (Finset.mem_insert_of_mem hx)
      have hDiff : DifferentiableAt ℝ g x :=
        (differentiableAt_dslope_of_ne hxr).mpr hxSimple.1
      have hxIcc : x ∈ Icc a b := ⟨(hInteriorG x hx).1.le, (hInteriorG x hx).2.le⟩
      have hgZero := (hZerosG x hxIcc).mpr hx
      refine ⟨hDiff, fun hGDeriv => hxSimple.2 ?_⟩
      have hProduct := ((hasDerivAt_id' x).sub_const r).mul hDiff.hasDerivAt
      have hDerivative := (hProduct.congr_of_eventuallyEq
        (Eventually.of_forall fun t => (hFactor t).symm)).deriv
      simpa [hgZero, hGDeriv] using hDerivative
    have hSign := ih g hContinuousG hInteriorG hZerosG hSimpleG
    rw [Finset.card_insert_of_notMem hr, pow_succ, ← hFactor a, ← hFactor b]
    calc
      0 < ((r - a) * (b - r)) * ((-1 : ℝ) ^ crossings.card * g a * g b) :=
        mul_pos (mul_pos (sub_pos.mpr hrInside.1) (sub_pos.mpr hrInside.2)) hSign
      _ = _ := by ring

end Coelestis.ParticlePhysics
