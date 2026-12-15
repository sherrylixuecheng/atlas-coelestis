module
public import FepSketches.finite_probability
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Reflection
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Finite rate generator and directed three-cycle

Selected definitions and three-cycle declarations from the upstream continuous-time Markov module. -/

namespace FEP.ContinuousTimeMarkov

open FEP Finset
open scoped BigOperators

/-- A finite continuous-time rate matrix: off-diagonal rates are nonnegative
and every row sums to zero.  This is the generator contract only; it does not
claim that its matrix exponential is already a normalized finite kernel. -/
structure FiniteRateGenerator (State : Type*) [Fintype State] where
  rate : State → State → ℝ
  offDiagonal_nonneg : ∀ source target, source ≠ target → 0 ≤ rate source target
  row_sum_zero : ∀ source, ∑ target, rate source target = 0

namespace FiniteRateGenerator

variable {State : Type*} [Fintype State]

instance : CoeFun (FiniteRateGenerator State) (fun _ => State → State → ℝ) :=
  ⟨FiniteRateGenerator.rate⟩

/-- A law is stationary for a generator when its row-vector master equation
vanishes. -/
def IsStationary (generator : FiniteRateGenerator State)
    (law : FiniteLaw State) : Prop :=
  ∀ target, ∑ source, law source * generator source target = 0

/-- Generator-level detailed balance. -/
def IsDetailedBalanced (generator : FiniteRateGenerator State)
    (law : FiniteLaw State) : Prop :=
  ∀ source target,
    law source * generator source target =
      law target * generator target source

/-- Oriented continuous-time probability current through one edge. -/
def probabilityCurrent (generator : FiniteRateGenerator State)
    (law : FiniteLaw State) (source target : State) : ℝ :=
  law source * generator source target -
    law target * generator target source

/-- Detailed balance cancels every generator-level probability current. -/
theorem probabilityCurrent_eq_zero_of_detailedBalanced
    (generator : FiniteRateGenerator State) (law : FiniteLaw State)
    (hBalanced : generator.IsDetailedBalanced law) (source target : State) :
    generator.probabilityCurrent law source target = 0 := by
  unfold probabilityCurrent
  rw [hBalanced source target, sub_self]

end FiniteRateGenerator

/-! ## A three-state nonequilibrium steady cycle -/

/-- Unit-rate directed cycle `0 → 1 → 2 → 0`.  Its rows sum to zero,
but every reverse edge rate vanishes. -/
def threeCycleGenerator : FiniteRateGenerator (Fin 3) where
  rate := ![![-1, 1, 0], ![0, -1, 1], ![1, 0, -1]]
  offDiagonal_nonneg := by
    intro source target hDistinct
    fin_cases source <;> fin_cases target <;> simp_all
  row_sum_zero := by
    intro source
    fin_cases source <;> norm_num [Fin.sum_univ_succ]

/-- The uniform law is stationary for the directed three-cycle. -/
noncomputable def threeCycleStationaryLaw : FiniteLaw (Fin 3) :=
  FiniteLaw.uniform

theorem threeCycle_stationary :
    threeCycleGenerator.IsStationary threeCycleStationaryLaw := by
  intro target
  fin_cases target <;>
    norm_num [FiniteRateGenerator.IsStationary, threeCycleGenerator,
      threeCycleStationaryLaw, FiniteLaw.uniform, Fin.sum_univ_succ]

theorem threeCycle_not_detailedBalanced :
    ¬threeCycleGenerator.IsDetailedBalanced threeCycleStationaryLaw := by
  intro hBalanced
  have hForward := hBalanced (0 : Fin 3) (1 : Fin 3)
  norm_num [FiniteRateGenerator.IsDetailedBalanced, threeCycleGenerator,
    threeCycleStationaryLaw, FiniteLaw.uniform] at hForward

theorem threeCycle_current_zero_one :
    threeCycleGenerator.probabilityCurrent threeCycleStationaryLaw
        (0 : Fin 3) (1 : Fin 3) = 1 / 3 := by
  norm_num [FiniteRateGenerator.probabilityCurrent, threeCycleGenerator,
    threeCycleStationaryLaw, FiniteLaw.uniform]

theorem threeCycle_current_zero_one_ne_zero :
    threeCycleGenerator.probabilityCurrent threeCycleStationaryLaw
        (0 : Fin 3) (1 : Fin 3) ≠ 0 := by
  rw [threeCycle_current_zero_one]
  norm_num

end FEP.ContinuousTimeMarkov
