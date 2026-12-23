import Coelestis.QuantumInformation.SchumacherAchievableRate

/-! QI-130 · Tests for `schumacher_achievable_fidelity`.

Witness: a two-letter source (`Bool`) with spectrum `w = (3/4, 1/4)`, the retained set
`s = {true}`, the base retained letter `k₀ = true` and target amplitude `a = 1/2`, so that
`a < ∑_{x ∈ s} w x = 3/4`. Every hypothesis is discharged. Known answers: the retained mass
is `3/4`, and the Kraus operators of the replacement channel are complete. -/

set_option autoImplicit false

open Set Filter Topology
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix
namespace Coelestis.QuantumInformation

private noncomputable def wB (b : Bool) : ℝ := if b then 3 / 4 else 1 / 4

private def sB : Finset Bool := {true}

private def k₀B : ↥sB := ⟨true, Finset.mem_singleton_self true⟩

-- Known answer: the retained mass.
example : ∑ x ∈ sB, wB x = 3 / 4 := by
  norm_num [sB, wB]

example :
    let ρ := Matrix.diagonal (Sum.elim (fun k : ↥sB => (wB k.val : ℂ))
      (fun j : ↥(sBᶜ : Finset Bool) => (wB j.val : ℂ)))
    (1 / 2 : ℝ) ^ 2 < ‖Matrix.trace (ρ * ((schumacherKeep (κ := ↥sB)
        (η := ↥(sBᶜ : Finset Bool)))ᴴ * schumacherKeep))‖ ^ 2 +
      ∑ j : ↥(sBᶜ : Finset Bool),
        ‖Matrix.trace (ρ * (schumacherKeepᴴ * schumacherDrop k₀B j))‖ ^ 2 :=
  schumacher_achievable_fidelity wB sB k₀B (1 / 2) (by norm_num) (by norm_num [sB, wB])

example : (schumacherKeep (κ := Unit) (η := Unit))ᴴ * schumacherKeep +
    (∑ j : Unit, (schumacherDrop () j)ᴴ * schumacherDrop () j) = 1 :=
  (schumacher_kraus_complete (η := Unit) ()).1

end Coelestis.QuantumInformation
