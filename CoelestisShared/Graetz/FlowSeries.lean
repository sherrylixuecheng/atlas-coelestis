import CoelestisShared.Graetz.InletLimit

/-!
# CE-10 · Graetz FlowSeries

Shared definitions and their proofs for the radial Graetz problem on the unit interval.
These are extracted from the original Graetz modules so both sides use the same
proofs in the operator, Hilbert basis and inlet-vector constructions.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open MeasureTheory Set Filter Topology SturmLiouville

instance graetzIndex_countable : Countable GraetzIndex := by
  have h : {q : ℝ | graetzSeries q 1 = 0} = ⋃ n : ℕ, {q | graetzSeries q 1 = 0 ∧ q ≤ n} := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hq
      obtain ⟨n, hn⟩ := exists_nat_ge q
      exact ⟨n, hq, hn⟩
    · rintro ⟨n, hq, -⟩
      exact hq
  have hc : {q : ℝ | graetzSeries q 1 = 0}.Countable := by
    rw [h]
    exact Set.countable_iUnion fun n => (graetz_eigenvalues_le_finite n).countable
  exact hc.to_subtype

theorem graetzInletFun_memLp (f : ℝ → ℝ) (hf : Continuous f) :
    MemLp (fun r => Real.sqrt (graetzRadialWeight r) * f r) 2 vol01 := by
  have hc : Continuous fun r => Real.sqrt (graetzRadialWeight r) * f r :=
    graetzRadialWeight_continuous.sqrt.mul hf
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C ((ae_mem_Icc).mono fun y hy => hC y hy)

noncomputable def graetzInletVec (f : ℝ → ℝ) (hf : Continuous f) : HL :=
  (graetzInletFun_memLp f hf).toLp

end Coelestis.ChemicalEngineering
