import CoelestisStatements.QuantumFieldTheory.ElitzurThermodynamicParent

/-! QF-29. Nonzero radial moment and weak compactness tests on a family of
point masses in the full countable real product. -/

set_option autoImplicit false

open MeasureTheory Set Coelestis.QuantumFieldTheory
open scoped ENNReal NNReal

private noncomputable def witnessPoint (b : Bool) : Icc (0 : ℝ) 1 × (ℕ → ℝ) :=
  (⟨0, by norm_num⟩, fun _ => if b then 1 else -1)

private noncomputable def witnessState (b : Bool) :
    ProbabilityMeasure (Icc (0 : ℝ) 1 × (ℕ → ℝ)) :=
  ⟨Measure.dirac (witnessPoint b), inferInstance⟩

private theorem witness_moment (b : Bool) (k : ℕ) :
    (∫⁻ x, ENNReal.ofReal |x.2 k| ∂(witnessState b : Measure (Icc (0 : ℝ) 1 × (ℕ → ℝ)))) = 1 := by
  change (∫⁻ x, ENNReal.ofReal |x.2 k| ∂Measure.dirac (witnessPoint b)) = 1
  rw [lintegral_dirac]
  cases b <;> norm_num [witnessPoint]

example : (∫⁻ x, ENNReal.ofReal |x.2 0| ∂(witnessState true : Measure (Icc (0 : ℝ) 1 × (ℕ → ℝ)))) = 1 :=
  witness_moment true 0

example : IsCompact (closure (range witnessState)) := by
  letI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact elitzur_radial_moment_weak_compact witnessState (fun _ => 1)
    (fun b k => by rw [witness_moment]; norm_num)
