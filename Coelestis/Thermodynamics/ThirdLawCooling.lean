import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-!
# A finite joint-system cooling bound (TH-23)

Local proof author: GPT-6.2 Sol medium.

A two-level system of gap `Δ > 0` and a nonempty finite bath start in a joint Gibbs
state at inverse temperature `β > 0`, with Boltzmann's constant set to one. Bath
energies have upper bound `Emax`. The initial state is diagonal in the joint energy
basis. A global unitary then mixes its populations by the squared moduli of its
matrix entries. The bound holds for any doubly stochastic population map. Each
output row receives at least the smallest guaranteed input Gibbs weight because
its coefficients sum to one. There is one excited output row per bath state.
The resulting positive population floor implies a temperature bound if the final
system populations are Gibbs at a positive temperature.

This is the finite joint-space version of the counting and minimum-weight argument
in Masanes and Oppenheim (2017), arXiv:1412.3828, Result 2 and its proof. The model
covers a fixed finite bath and joint unitary with no additional degrees of freedom.
Explicit work storage, infinite baths, volume or work scaling, time bounds and
Nernst's heat theorem are outside this scope.
-/

open scoped BigOperators

namespace Coelestis.Thermodynamics

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Unnormalized Gibbs weight in the joint energy basis, with `true` excited. -/
def coolingGibbsWeight (β Δ : ℝ) (E : ι → ℝ) (x : Bool × ι) : ℝ :=
  Real.exp (-β * ((if x.1 then Δ else 0) + E x.2))

/-- Partition function of the initial joint state. -/
def coolingPartition (β Δ : ℝ) (E : ι → ℝ) : ℝ :=
  ∑ x : Bool × ι, coolingGibbsWeight β Δ E x

/-- The joint transition is indexed by output row and input column. -/
def IsCoolingTransition (P : Matrix (Bool × ι) (Bool × ι) ℝ) : Prop :=
  (∀ y x, 0 ≤ P y x) ∧ (∀ y, ∑ x, P y x = 1) ∧ (∀ x, ∑ y, P y x = 1)

/-- Marginal probability of the excited level after applying the transition. -/
def coolingExcitedPopulation (β Δ : ℝ) (E : ι → ℝ)
    (P : Matrix (Bool × ι) (Bool × ι) ℝ) : ℝ :=
  (∑ b : ι, ∑ x : Bool × ι, P (true, b) x * coolingGibbsWeight β Δ E x) /
    coolingPartition β Δ E

/-- Uniform floor on excited population from the number of excited rows. -/
def coolingPopulationFloor (β Δ Emax : ℝ) (E : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ) * Real.exp (-β * (Δ + Emax)) / coolingPartition β Δ E

/-- A unitary acting on an initially diagonal joint state induces a doubly stochastic
population transition. -/
theorem coolingTransition_of_unitary [DecidableEq ι]
    (U : Matrix (Bool × ι) (Bool × ι) ℂ)
    (hUnitary : U ∈ Matrix.unitaryGroup (Bool × ι) ℂ) :
    IsCoolingTransition (Matrix.of fun y x => Complex.normSq (U y x)) := by
  have hConjMul (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  simp only [IsCoolingTransition, Matrix.of_apply]
  refine ⟨fun y x => Complex.normSq_nonneg (U y x), ?_, ?_⟩
  · intro y
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_one, Matrix.mul_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.mul_conj, Matrix.one_apply_eq] using
      congrArg (fun M : Matrix (Bool × ι) (Bool × ι) ℂ => M y y)
        (Matrix.mem_unitaryGroup_iff.mp hUnitary)
  · intro x
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_one, Matrix.mul_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hConjMul,
      Matrix.one_apply_eq] using
      congrArg (fun M : Matrix (Bool × ι) (Bool × ι) ℂ => M x x)
        (Matrix.mem_unitaryGroup_iff'.mp hUnitary)

/-- A finite bath and a doubly stochastic transition leave positive excited population. -/
theorem coolingExcitedPopulation_ge_floor [Nonempty ι]
    {β Δ Emax : ℝ} (E : ι → ℝ) (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hBeta : 0 < β) (hGap : 0 < Δ) (hBath : ∀ b, E b ≤ Emax)
    (hTransition : IsCoolingTransition P) :
    0 < coolingPopulationFloor β Δ Emax E ∧
      coolingPopulationFloor β Δ Emax E ≤ coolingExcitedPopulation β Δ E P := by
  let w := Real.exp (-β * (Δ + Emax))
  have hPartition : 0 < coolingPartition β Δ E := by
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hCard : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have hWeight (x : Bool × ι) : w ≤ coolingGibbsWeight β Δ E x := by
    have hLevel : (if x.1 then Δ else 0) ≤ Δ := by
      split <;> linarith
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (add_le_add hLevel (hBath x.2)) (by linarith)
  have hRow (b : ι) : w ≤ ∑ x, P (true, b) x * coolingGibbsWeight β Δ E x := by
    calc
      w = ∑ x, P (true, b) x * w := by rw [← Finset.sum_mul, hTransition.2.1, one_mul]
      _ ≤ ∑ x, P (true, b) x * coolingGibbsWeight β Δ E x :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hWeight x) (hTransition.1 _ _)
  constructor
  · exact div_pos (mul_pos hCard (Real.exp_pos _)) hPartition
  · apply div_le_div_of_nonneg_right _ hPartition.le
    calc
      (Fintype.card ι : ℝ) * w = ∑ _ : ι, w := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b : ι, ∑ x, P (true, b) x * coolingGibbsWeight β Δ E x :=
        Finset.sum_le_sum fun b _ => hRow b

/-- A Gibbs output at positive temperature satisfies the corresponding temperature bound. -/
theorem coolingTemperature_ge_of_gibbs [Nonempty ι]
    {β Δ Emax T : ℝ} (E : ι → ℝ) (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hBeta : 0 < β) (hGap : 0 < Δ) (hBath : ∀ b, E b ≤ Emax)
    (hTransition : IsCoolingTransition P) (hTemperature : 0 < T)
    (hGibbs : coolingExcitedPopulation β Δ E P =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T))) :
    Δ / (-Real.log (coolingPopulationFloor β Δ Emax E)) ≤ T := by
  obtain ⟨hFloorPos, hFloor⟩ :=
    coolingExcitedPopulation_ge_floor E P hBeta hGap hBath hTransition
  rw [hGibbs] at hFloor
  have hExpPos := Real.exp_pos (-Δ / T)
  have hFloorExp : coolingPopulationFloor β Δ Emax E ≤ Real.exp (-Δ / T) :=
    hFloor.trans (div_le_self hExpPos.le (by linarith))
  have hExpLtOne : Real.exp (-Δ / T) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hGap) hTemperature)
  have hDenom : 0 < -Real.log (coolingPopulationFloor β Δ Emax E) :=
    neg_pos.mpr (Real.log_neg hFloorPos (hFloorExp.trans_lt hExpLtOne))
  have hLog : Real.log (coolingPopulationFloor β Δ Emax E) ≤ -Δ / T := by
    simpa only [Real.log_exp] using Real.log_le_log hFloorPos hFloorExp
  apply (div_le_iff₀ hDenom).mpr
  have hScaled := (le_div_iff₀ hTemperature).mp hLog
  linarith

end
end Coelestis.Thermodynamics
