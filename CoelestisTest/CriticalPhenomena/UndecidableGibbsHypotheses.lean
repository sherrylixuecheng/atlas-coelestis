import Coelestis.CriticalPhenomena.UndecidableGibbsHypotheses

/-!
Tests for CP-27.4–CP-27.7: known answers for the Ising weight and expectation of the
statement `H2`, a witness that the hypotheses of `H1` can hold together (the empty index set),
and non-vacuity of the plus state.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory

/-! ## Tests (CP-27.4–CP-27.7) -/

namespace CP27Test

open Coelestis.CriticalPhenomena

/-- Known answer: at zero coupling every Boltzmann weight is one. -/
example (Λ : Finset UPD.Plane) (ω : UPD.Config UPD.Spin) : UPD.Ising.weight 0 Λ ω = 1 := by
  simp [UPD.Ising.weight]

/-- Known answer: the finite-volume expectation of the constant one is one. -/
example (J : ℝ) (Λ : Finset UPD.Plane) (η : UPD.Config UPD.Spin) :
    UPD.Ising.expect J Λ η (fun _ => 1) = 1 := by
  have hpos : 0 < ∑ ζ : Λ → UPD.Spin, UPD.Ising.weight J Λ (UPD.fill η Λ ζ) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  simp only [UPD.Ising.expect, mul_one]
  exact div_self hpos.ne'

/-- Witness for `H1`'s hypotheses: on the empty index set the specification `π_∅ = δ_ω` is
quasilocal with Dobrushin constant `0 < 1`. -/
def emptySpec : UPD.Specification Empty Bool where
  kernel _ ω := Measure.dirac ω
  isProbability _ _ := inferInstance
  measurable Λ A hA := by
    have hΛ : ((Λ : Set Empty)ᶜ) = Set.univ := by ext x; exact x.elim
    rw [hΛ, cylinderEvents_univ]
    exact (Measure.measurable_coe hA).comp Measure.measurable_dirac
  proper Λ B hB ω := Measure.dirac_apply' _ (cylinderEvents_le_pi _ hB)
  consistent Λ Δ _ ω A hA :=
    lintegral_dirac' ω ((Measure.measurable_coe hA).comp Measure.measurable_dirac)

example : emptySpec.IsQuasilocal ∧ emptySpec.dobrushinConstant < 1 := by
  refine ⟨fun Λ C _ ω ε hε => ⟨∅, fun ω' _ => ?_⟩, ?_⟩
  · have : ω' = ω := funext fun x => x.elim
    subst this; simpa using hε
  · simp [UPD.Specification.dobrushinConstant]

/-- Non-vacuity of `H2`'s conclusion: at `J = 1` the plus state is a probability measure that
is invariant under the shift by `e₁`. -/
example : ∃ ν : Measure (UPD.Config UPD.Spin), IsProbabilityMeasure ν ∧
    ν.map (UPD.shift UPD.e1) = ν := by
  obtain ⟨ν, hν, -, hshift, -⟩ := upd_H2 1 zero_le_one
  exact ⟨ν, hν, hshift UPD.e1⟩

end CP27Test
