import Coelestis.CriticalPhenomena.BurtonKeane

/-!
# Checks for the Burton–Keane pieces

Known answers: the fully closed configuration has no infinite open cluster, the fully open one has
exactly one, and at density `1` this is the almost-sure count (`P(≥ 2) = 0`, `P(≥ 1) = 1`). The
box `[-0, 0]²` is the single origin. A one-bond instance of the finite-energy bound, where the
opened event is sure, and non-vacuity instances of the zero–one law and the `0, 1, ∞` dichotomy at
density `1/2`.
-/

namespace Coelestis.CriticalPhenomena

open MeasureTheory ProbabilityTheory SimpleGraph Combinatorics.Grid

/-- In the fully open configuration every vertex is joined to the origin. -/
private theorem bkTest_allOpen_reachable (v : ℤ × ℤ) :
    (gridGraphZ2.bondOpenGraph (fun _ ↦ true)).Reachable (0, 0) v := by
  have h := reachable_origin_configOpenOn_squareBoxEdges (max v.1.natAbs v.2.natAbs)
    (fun _ ↦ true) _ v ⟨le_max_left _ _, le_max_right _ _⟩ rfl
  have hle : configOpenOn (squareBoxEdges (max v.1.natAbs v.2.natAbs)) (fun _ ↦ true) ≤
      (fun _ ↦ true : gridGraphZ2.edgeSet → Bool) := fun _ ↦ Bool.le_true _
  exact h.mono (gridGraphZ2.bondOpenGraph_mono hle)

/-- Known answer: the fully open configuration has at least one infinite open cluster. -/
private theorem bkTest_allOpen_mem_one :
    (fun _ ↦ true : gridGraphZ2.edgeSet → Bool) ∈ squareAtLeastInf 1 := by
  refine ⟨fun _ ↦ (0, 0), fun _ ↦ ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have huniv : gridGraphZ2.bondCluster (fun _ ↦ true) (0, 0) = Set.univ :=
    Set.eq_univ_of_forall bkTest_allOpen_reachable
  show (gridGraphZ2.bondCluster (fun _ ↦ true) (0, 0)).Infinite
  rw [huniv]
  exact Set.infinite_univ

/-- Known answer: the fully open configuration has no two distinct infinite open clusters. -/
private theorem bkTest_allOpen_not_mem_two :
    (fun _ ↦ true : gridGraphZ2.edgeSet → Bool) ∉ squareAtLeastInf 2 := by
  rintro ⟨v, -, hsep⟩
  exact hsep 0 1 (by decide)
    ((bkTest_allOpen_reachable (v 0)).symm.trans (bkTest_allOpen_reachable (v 1)))

/-- Known answer: the fully closed configuration has no infinite open cluster. -/
example : (fun _ ↦ false : gridGraphZ2.edgeSet → Bool) ∉ squareAtLeastInf 1 := by
  rintro ⟨v, hinf, -⟩
  apply hinf 0
  have hsingle : gridGraphZ2.bondCluster (fun _ ↦ false) (v 0) = {v 0} := by
    ext u
    rw [SimpleGraph.mem_bondCluster, SimpleGraph.bondOpenGraph_false, SimpleGraph.reachable_bot,
      Set.mem_singleton_iff]
    exact eq_comm
  rw [hsingle]
  exact Set.finite_singleton _

/-- Known answer: at density `1` there are almost surely no two distinct infinite clusters. -/
example : (gridGraphZ2.bondMeasure 1).real (squareAtLeastInf 2) = 0 := by
  rw [SimpleGraph.bondMeasure_def, bernoulliHomMeasure_one, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_squareAtLeastInf 2),
    Set.indicator_of_notMem bkTest_allOpen_not_mem_two]
  exact ENNReal.toReal_zero

/-- Known answer: at density `1` there is almost surely an infinite cluster. -/
example : (gridGraphZ2.bondMeasure 1).real (squareAtLeastInf 1) = 1 := by
  rw [SimpleGraph.bondMeasure_def, bernoulliHomMeasure_one, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_squareAtLeastInf 1),
    Set.indicator_of_mem bkTest_allOpen_mem_one, Pi.one_apply]
  exact ENNReal.toReal_one

/-- Known answer: the box `[-0, 0]²` contains the origin and not `(1, 0)`. -/
example : ((0 : ℤ), (0 : ℤ)) ∈ squareBox 0 ∧ ((1 : ℤ), (0 : ℤ)) ∉ squareBox 0 := by
  refine ⟨⟨le_refl _, le_refl _⟩, fun h ↦ ?_⟩
  have h1 : ((1 : ℤ), (0 : ℤ)).1.natAbs ≤ 0 := h.1
  exact absurd h1 (by decide)

/-- The fair density. -/
private noncomputable def bkTestHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Known answer: opening coordinate `0` makes the event "coordinate `0` is open" sure. -/
private theorem bkTest_configOpenOn_singleton :
    configOpenOn (({0} : Finset (Fin 1)) : Set (Fin 1)) ⁻¹' {ω : Fin 1 → Bool | ω 0 = true} =
      Set.univ :=
  Set.eq_univ_of_forall fun _ ↦
    configOpenOn_of_mem (Finset.mem_coe.mpr (Finset.mem_singleton_self 0))

/-- Finite energy on one fair bond: `(1/2)^1 · 1 ≤ P(ω 0 = true)`, which is sharp. -/
example : (bkTestHalf : ℝ) ^ ({0} : Finset (Fin 1)).card * 1 ≤
    (bernoulliHomMeasure (Fin 1) bkTestHalf).real {ω : Fin 1 → Bool | ω 0 = true} := by
  have h := pow_card_mul_measureReal_configOpenOn_le bkTestHalf ({0} : Finset (Fin 1))
    (B := {ω : Fin 1 → Bool | ω 0 = true})
    ((measurableSet_singleton true).preimage (measurable_pi_apply (0 : Fin 1)))
  rwa [bkTest_configOpenOn_singleton, probReal_univ] at h

/-- Non-vacuity: the zero–one law at the fair density. -/
example : (gridGraphZ2.bondMeasure bkTestHalf).real (squareAtLeastInf 3) = 0 ∨
    (gridGraphZ2.bondMeasure bkTestHalf).real (squareAtLeastInf 3) = 1 :=
  squareAtLeastInf_real_eq_zero_or_one bkTestHalf 3

/-- Non-vacuity: the `0, 1, ∞` dichotomy at the fair density (its hypothesis `p > 0` holds). -/
example : (gridGraphZ2.bondMeasure bkTestHalf).real (squareAtLeastInf 2) = 0 ∨
    ∀ k : ℕ, (gridGraphZ2.bondMeasure bkTestHalf).real (squareAtLeastInf k) = 1 :=
  squareAtLeastInf_two_real_eq_zero_or_forall_eq_one bkTestHalf
    (show (0 : ℝ) < 1 / 2 by norm_num)

end Coelestis.CriticalPhenomena
