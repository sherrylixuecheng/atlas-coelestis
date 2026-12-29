import Coelestis.Kinetics.KineticCofactorBinomialParentAssembly

/-!
# KN-14 · The cofactor binomials for a reversible mass-action system

The reactions 0 → X and X → 0 have rates 2 and 3. Direct kinetic balance
identifies the positive equilibrium 2/3. The cofactor binomial then fixes the
ratio of the two positive cofactors and rules out concentration 1.
-/

set_option autoImplicit false

open scoped BigOperators Classical

namespace Coelestis.Kinetics.KineticCofactorBinomialParentTest

private abbrev network : CRNT.Network Unit where
  R := Fin 2
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction := ![⟨0, 1⟩, ⟨1, 0⟩]

private def rates : network.RateConstants where
  k := ![2, 3]
  positive r := by fin_cases r <;> norm_num

private def zeroComplex : network.ComplexIdx := network.sourceIdx 0
private def unitComplex : network.ComplexIdx := network.targetIdx 0
private noncomputable def state : CRNT.Concentration Unit := fun _ => 2 / 3

private theorem zero_ne_unit : zeroComplex ≠ unitComplex := by
  intro h
  have hh := congrArg (fun c : network.ComplexIdx => c.1 ()) h
  change (0 : ℕ) = 1 at hh
  omega

private theorem complex_cases (c : network.ComplexIdx) : c = zeroComplex ∨ c = unitComplex := by
  have hc : c.1 ∈ network.complexes := c.2
  change c.1 ∈ (Finset.univ.image fun r : network.R => (network.reaction r).source) ∪
    (Finset.univ.image fun r : network.R => (network.reaction r).target) at hc
  rcases Finset.mem_union.mp hc with h | h
  · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
    fin_cases r
    · exact Or.inl (Subtype.ext hr.symm)
    · exact Or.inr (Subtype.ext hr.symm)
  · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
    fin_cases r
    · exact Or.inr (Subtype.ext hr.symm)
    · exact Or.inl (Subtype.ext hr.symm)

private theorem reversible : network.WeaklyReversible := by
  intro r
  fin_cases r
  · exact CRNT.Network.Reaches.single ⟨1, rfl, rfl⟩
  · exact CRNT.Network.Reaches.single ⟨0, rfl, rfl⟩

private theorem state_positive : state.Positive := by
  intro s
  norm_num [state]

private theorem state_complexBalanced : network.IsComplexBalanced rates state := by
  apply (network.isComplexBalanced_iff_kineticMap rates state).2
  have hs0 : network.sourceIdx 0 = zeroComplex := rfl
  have hs1 : network.sourceIdx 1 = unitComplex := rfl
  have ht0 : network.targetIdx 0 = unitComplex := rfl
  have ht1 : network.targetIdx 1 = zeroComplex := rfl
  have hMon0 : network.complexMonomialVector state zeroComplex = 1 := by
    change (∏ s : Unit, state s ^ (0 : ℕ)) = 1
    simp
  have hMon1 : network.complexMonomialVector state unitComplex = 2 / 3 := by
    change (∏ s : Unit, state s ^ (1 : ℕ)) = 2 / 3
    simp [state]
  funext c
  rw [network.kineticMap_apply, Fin.sum_univ_two, hs0, hs1, ht0, ht1, hMon0, hMon1]
  rcases complex_cases c with rfl | rfl <;> norm_num [rates, zero_ne_unit, Ne.symm zero_ne_unit]

private theorem target_cofactor_ratio :
    (kineticTreeMinor network rates unitComplex).det =
      (kineticTreeMinor network rates zeroComplex).det * (2 / 3 : ℝ) := by
  have hBinomial := (complexBalanced_iff_kineticCofactorBinomials network rates
    reversible state state_positive).1 state_complexBalanced zeroComplex unitComplex
      (network.linked_of_reaction 0)
  have hZero : network.complexMonomial state zeroComplex = 1 := by
    change (∏ s : Unit, state s ^ (0 : ℕ)) = 1
    simp
  have hUnit : network.complexMonomial state unitComplex = 2 / 3 := by
    change (∏ s : Unit, state s ^ (1 : ℕ)) = 2 / 3
    simp [state]
  simpa only [hZero, hUnit, mul_one] using hBinomial

private theorem source_cofactor_pos : 0 < (kineticTreeMinor network rates zeroComplex).det := by
  rw [kinetic_tree_cofactor]
  exact network.treeConstant_pos_of_weaklyReversible rates reversible zeroComplex

example : (kineticTreeMinor network rates unitComplex).det /
    (kineticTreeMinor network rates zeroComplex).det = (2 / 3 : ℝ) := by
  rw [target_cofactor_ratio]
  exact mul_div_cancel_left₀ _ source_cofactor_pos.ne'

example : ¬ network.IsComplexBalanced rates (fun _ => 1) := by
  have hPositive : CRNT.Concentration.Positive (fun _ : Unit => 1) := fun _ => zero_lt_one
  intro hBalance
  have hBinomial := (complexBalanced_iff_kineticCofactorBinomials network rates
    reversible _ hPositive).1 hBalance zeroComplex unitComplex
      (network.linked_of_reaction 0)
  have hMonomial (c : network.ComplexIdx) : network.complexMonomial (fun _ => 1) c = 1 := by
    change (∏ s : Unit, (1 : ℝ) ^ c.1 s) = 1
    simp
  simp only [hMonomial, mul_one, target_cofactor_ratio] at hBinomial
  linarith [source_cofactor_pos]

end Coelestis.Kinetics.KineticCofactorBinomialParentTest

/-! In the branching network 0 → X and 0 → 2X, the same linkage class has a transient
source and two terminal singleton classes. Its real kernel has two independent modes. -/

namespace Coelestis.Kinetics.TerminalKernelTest

private abbrev network : CRNT.Network Unit where
  R := Fin 2
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction := ![⟨0, 1⟩, ⟨0, 2⟩]

private def rates : network.RateConstants where
  k := ![2, 3]
  positive r := by fin_cases r <;> norm_num

private def source : network.ComplexIdx := network.sourceIdx 0
private def firstSink : network.ComplexIdx := network.targetIdx 0
private def secondSink : network.ComplexIdx := network.targetIdx 1

private theorem source_eq (r : network.R) : network.sourceIdx r = source := by
  fin_cases r <;> rfl

private theorem source_ne_firstSink : source ≠ firstSink := by
  intro h
  have hValue := congrArg (fun c : network.ComplexIdx => c.1 ()) h
  change (0 : ℕ) = 1 at hValue
  omega

private theorem source_ne_secondSink : source ≠ secondSink := by
  intro h
  have hValue := congrArg (fun c : network.ComplexIdx => c.1 ()) h
  change (0 : ℕ) = 2 at hValue
  omega

private theorem firstSink_ne_secondSink : firstSink ≠ secondSink := by
  intro h
  have hValue := congrArg (fun c : network.ComplexIdx => c.1 ()) h
  change (1 : ℕ) = 2 at hValue
  omega

private theorem complex_cases (c : network.ComplexIdx) :
    c = source ∨ c = firstSink ∨ c = secondSink := by
  have hc : c.1 ∈ network.complexes := c.2
  change c.1 ∈ (Finset.univ.image fun r : network.R => (network.reaction r).source) ∪
    (Finset.univ.image fun r : network.R => (network.reaction r).target) at hc
  rcases Finset.mem_union.mp hc with h | h
  · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
    exact Or.inl ((Subtype.ext hr.symm).trans (source_eq r))
  · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
    fin_cases r
    · exact Or.inr (Or.inl (Subtype.ext hr.symm))
    · exact Or.inr (Or.inr (Subtype.ext hr.symm))

private theorem reaches_eq_of_ne_source {c d : CRNT.Complex Unit}
    (hc : c ≠ source.1) (h : network.Reaches c d) : d = c := by
  induction h with
  | refl => rfl
  | tail _ edge ih =>
    obtain ⟨r, hSource, _⟩ := edge
    exact (hc (ih.symm.trans (hSource.symm.trans
      (congrArg Subtype.val (source_eq r))))).elim

private theorem source_not_terminal : ¬ network.IsTerminalSLC source.1 := by
  intro h
  have hBack : network.Reaches firstSink.1 source.1 := (h 0
    (CRNT.Network.StronglyLinked.refl network source.1)).2
  have hEq := reaches_eq_of_ne_source
    (fun h => source_ne_firstSink (Subtype.ext h.symm)) hBack
  exact source_ne_firstSink (Subtype.ext hEq)

example : ¬ network.WeaklyReversible := by
  intro h
  have hEq := reaches_eq_of_ne_source
    (fun h => source_ne_firstSink (Subtype.ext h.symm)) (h 0)
  exact source_ne_firstSink (Subtype.ext hEq)

example : network.IsTerminalSLC firstSink.1 ∧ network.IsTerminalSLC secondSink.1 := by
  constructor
  · intro r hr
    exact (source_ne_firstSink ((source_eq r).symm.trans
      (Subtype.ext (reaches_eq_of_ne_source
        (fun h => source_ne_firstSink (Subtype.ext h.symm)) hr.1)))).elim
  · intro r hr
    exact (source_ne_secondSink ((source_eq r).symm.trans
      (Subtype.ext (reaches_eq_of_ne_source
        (fun h => source_ne_secondSink (Subtype.ext h.symm)) hr.1)))).elim

private noncomputable def sinkVector (a b : ℝ) : network.ComplexIdx → ℝ :=
  Pi.single firstSink a + Pi.single secondSink b

private theorem sinkVector_source (a b : ℝ) : sinkVector a b source = 0 := by
  simp [sinkVector, source_ne_firstSink, source_ne_secondSink]

private theorem sinkVector_first (a b : ℝ) : sinkVector a b firstSink = a := by
  simp [sinkVector, firstSink_ne_secondSink]

private theorem sinkVector_second (a b : ℝ) : sinkVector a b secondSink = b := by
  simp [sinkVector, firstSink_ne_secondSink.symm]

private theorem kineticMap_eq_zero_iff (v : network.ComplexIdx → ℝ) :
    network.kineticMap rates v = 0 ↔ v source = 0 := by
  constructor
  · intro hv
    exact network.kineticMap_eq_zero_of_not_terminal rates hv source_not_terminal
  · intro hv
    funext c
    simp [network.kineticMap_apply, source_eq, hv]

example (v : network.ComplexIdx → ℝ) :
    network.kineticMap rates v = 0 ↔ ∃! p : ℝ × ℝ, v = sinkVector p.1 p.2 := by
  rw [kineticMap_eq_zero_iff]
  constructor
  · intro hv
    refine ⟨(v firstSink, v secondSink), ?_, ?_⟩
    · funext c
      rcases complex_cases c with rfl | rfl | rfl
      · rw [hv, sinkVector_source]
      · rw [sinkVector_first]
      · rw [sinkVector_second]
    · intro p hp
      apply Prod.ext
      · simpa only [sinkVector_first] using (congrFun hp firstSink).symm
      · simpa only [sinkVector_second] using (congrFun hp secondSink).symm
  · rintro ⟨p, rfl, _⟩
    exact sinkVector_source p.1 p.2

example : network.kineticMap rates (sinkVector 2 (-3)) = 0 ∧
    sinkVector 2 (-3) firstSink = 2 ∧ sinkVector 2 (-3) secondSink = -3 :=
  ⟨(kineticMap_eq_zero_iff _).2 (sinkVector_source _ _), sinkVector_first _ _,
    sinkVector_second _ _⟩

end Coelestis.Kinetics.TerminalKernelTest
