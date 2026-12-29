import Coelestis.QuantumFieldTheory.GoldstoneMomentumSectorLimit

set_option autoImplicit false

open Filter MeasureTheory
open scoped NNReal Topology

namespace Coelestis.QuantumFieldTheory

local notation "Momentum" => EuclideanSpace ℝ (Fin 3)

private noncomputable def testSectorMomentum : Momentum :=
  EuclideanSpace.single (0 : Fin 3) 1

private noncomputable def testExcess (n : ℕ) (_ : Unit) : ℝ≥0 :=
  ⟨1 / ((n : ℝ) + 1), by positivity⟩

/-- A single unit-weight excitation with excess energy tending to zero
has unit mass at the positive-energy null point of its limiting sector. -/
example : ∃ ν : FiniteMeasure (ℝ × Momentum),
    (ν : Measure (ℝ × Momentum)).real {(1, testSectorMomentum)} = 1 := by
  have hpNorm : ‖testSectorMomentum‖ = 1 := by
    rw [testSectorMomentum, EuclideanSpace.norm_eq]
    simp
  have hpNe : testSectorMomentum ≠ 0 := by
    intro he
    simp [he] at hpNorm
  have hBound : ∀ᶠ n in atTop, (∑ i, (testExcess n i : ℝ) * ‖(1 : ℂ)‖ ^ 2) ≤ 1 := by
    apply Eventually.of_forall
    intro n
    simp only [Fintype.sum_unique, norm_one, one_pow, mul_one]
    change 1 / ((n : ℝ) + 1) ≤ 1
    apply (div_le_iff₀ (by positivity)).2
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hMoment : Tendsto (fun n => ∑ i, (testExcess n i : ℝ) * ‖(1 : ℂ)‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    simp only [Fintype.sum_unique, norm_one, one_pow, mul_one]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨_, ν, _, hLimit, _, hAtom⟩ := goldstone_nonzero_null_atom_in_momentum_sector
    (fun _ => testSectorMomentum) testSectorMomentum tendsto_const_nhds hpNe
    testExcess (fun _ _ => 1) (fun _ _ => 1) (b := 1) (K := 1) (M := 1) (C := 1)
    zero_lt_one zero_lt_one (fun n _ => by
      change (0 : ℝ) < 1 / ((n : ℝ) + 1)
      positivity) (Eventually.of_forall fun _ => by simp)
    (Eventually.of_forall fun _ => by simp) (Eventually.of_forall fun _ => by simp)
    hBound hMoment
  have hLower : (1 : ℝ) ≤ (ν : Measure (ℝ × Momentum)).real {(1, testSectorMomentum)} := by
    simpa [hpNorm] using hAtom
  have hTotalLimit := hLimit (BoundedContinuousFunction.const (ℝ × Momentum) (1 : ℝ))
  simp only [Fintype.sum_unique, norm_one, one_pow, one_mul,
    BoundedContinuousFunction.const_apply] at hTotalLimit
  have hTotal := tendsto_nhds_unique (l := (atTop : Filter ℕ)) hTotalLimit tendsto_const_nhds
  have hTotalMass : (ν : Measure (ℝ × Momentum)).real Set.univ = 1 := by
    simpa [integral_const] using hTotal
  refine ⟨ν, le_antisymm ?_ hLower⟩
  rw [← hTotalMass]
  exact measureReal_mono (Set.subset_univ _)

end Coelestis.QuantumFieldTheory
