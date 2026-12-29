import Coelestis.QuantumFieldTheory.ElitzurWeakLimitState

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.QuantumFieldTheory

private abbrev Point := PUnit.{1}

local instance : BorelSpace Point := ⟨borel_eq_top_of_discrete.symm⟩

private noncomputable def onePointState : ProbabilityMeasure Point :=
  ⟨Measure.dirac PUnit.unit, inferInstance⟩

-- A constant sequence of one-point laws has a common weak limit with unit mass.
example :
    ∃ (state : ProbabilityMeasure Point) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun _ : ℕ => onePointState) atTop (𝓝 state) ∧
      (∫ _ : Point, (3 : ℝ) ∂(state : Measure Point)) = 3 := by
  have hId (a : Equiv.Perm Point) : (fun x : Point => a • x) = id :=
    funext fun _ => Subsingleton.elim _ _
  have hC (a : Equiv.Perm Point) : Continuous (fun x : Point => a • x) := by
    rw [hId]
    exact continuous_id
  have hInv (a : Equiv.Perm Point) :
      ∀ᶠ _ : ℕ in atTop, onePointState.map (fun x : Point => a • x) = onePointState := by
    refine Filter.Eventually.of_forall fun _ => ?_
    rw [hId]
    apply Subtype.ext
    change Measure.map id (Measure.dirac PUnit.unit) = Measure.dirac PUnit.unit
    rw [Measure.map_id]
  obtain ⟨state, φ, hφ, hLim, _⟩ :=
    elitzur_weak_subsequence_invariant (fun _ => onePointState) hC hInv
  exact ⟨state, φ, hφ, hLim, by simp [integral_const]⟩

end Coelestis.QuantumFieldTheory
