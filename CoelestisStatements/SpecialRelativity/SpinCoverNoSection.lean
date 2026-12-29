import CoelestisStatements.SpecialRelativity.SpinLorentzContinuity

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Tactic

/-!
# The spin covering of the restricted Lorentz group has no continuous section (SR-14)

`SL(2,ℂ) → SO⁺(1,3)` is surjective with kernel `{1, -1}`. A Lorentz transformation cannot be given
a spin matrix continuously on the whole group: along the rotations by `θ ∈ [0, 2π]` about the
third axis the lift `diag (e^{iθ/2}, e^{-iθ/2})` changes sign.

Setting: continuity of a section is continuity of its four complex matrix entries; the restricted
group carries its subspace topology. Proof sketch: a section `s` composed with the path equals
`±` the lift. The sign is a continuous function of `θ` with values `±1` and opposite values at
`0` and `2π`.
Not covered: the covering-map property and simple connectivity of `SL(2,ℂ)`, which are proved on
paper in the accompanying note.
Catalogue id: SR-14. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Matrix MatrixGroups Lorentz Lorentz.SL2C

noncomputable section

/-- The spin lift of the rotation by `θ` about the third axis. -/
def axialSpinRotation (θ : ℝ) : SL(2, ℂ) :=
  ⟨!![Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I), 0;
      0, Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I))], by
    rw [Matrix.det_fin_two_of, ← Complex.exp_add]
    simp⟩

/-- The rotation path in the restricted Lorentz group is continuous. -/
theorem axialRotation_continuous :
    Continuous fun θ : ℝ => toRestrictedLorentzGroup (axialSpinRotation θ) := by
  sorry

/-- Two spin matrices with the same Lorentz image agree up to sign. -/
theorem spin_eq_or_eq_neg_of_same_image {M N : SL(2, ℂ)}
    (hImage : toRestrictedLorentzGroup M = toRestrictedLorentzGroup N) :
    M.1 = N.1 ∨ M.1 = -N.1 := by
  sorry

/-- The full turn has the same Lorentz image as the identity. -/
theorem axialRotation_full_turn :
    toRestrictedLorentzGroup (axialSpinRotation (2 * Real.pi)) =
      toRestrictedLorentzGroup (axialSpinRotation 0) := by
  sorry

/-- There is no continuous choice of spin matrix on the restricted Lorentz group. -/
theorem no_continuous_spin_section :
    ¬ ∃ s : LorentzGroup.restricted 3 → SL(2, ℂ),
      Continuous (fun Λ => (s Λ).1) ∧ ∀ Λ, toRestrictedLorentzGroup (s Λ) = Λ := by
  sorry

end

end Coelestis.SpecialRelativity
