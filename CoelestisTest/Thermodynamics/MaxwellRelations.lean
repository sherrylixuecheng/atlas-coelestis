import Coelestis.Thermodynamics.MaxwellRelations

/-! Non-vacuity and signed mixed-partial checks for TH-06 using a bilinear potential. The
explicit-state hypotheses are fed to `maxwell_internalEnergy` and `maxwell_enthalpy`. -/

set_option autoImplicit false

namespace CoelestisTest.Thermodynamics

open Coelestis.Thermodynamics Filter
open scoped Topology

private noncomputable def potential (x : ℝ × ℝ) : ℝ := x.1 * x.2

private noncomputable def pressure (x : ℝ × ℝ) : ℝ := -x.1

private theorem potential_partials (x : ℝ × ℝ) :
    maxwellPartial₁ potential x = x.2 ∧ maxwellPartial₂ potential x = -pressure x := by
  have hDerivative := fderiv_fun_mul (𝕜 := ℝ)
    (differentiableAt_fst (p := x)) (differentiableAt_snd (p := x))
  unfold potential pressure maxwellPartial₁ maxwellPartial₂
  simp [hDerivative, fderiv_fst, fderiv_snd]

-- The internal-energy hypotheses hold at an explicit state, with varying T and P.
private theorem state_hyp : let x : ℝ × ℝ := (-2, 3)
    ContDiffAt ℝ 2 potential x ∧
      (maxwellPartial₁ potential =ᶠ[𝓝 x] Prod.snd) ∧
      (maxwellPartial₂ potential =ᶠ[𝓝 x] fun y => -pressure y) := by
  dsimp
  refine ⟨?_, Eventually.of_forall fun y => (potential_partials y).1,
    Eventually.of_forall fun y => (potential_partials y).2⟩
  unfold potential
  fun_prop

-- There is a nonzero cross response, with opposite signs for T and P.
example : maxwellPartial₂ (Prod.snd : ℝ × ℝ → ℝ) (-2, 3) = 1 ∧
    maxwellPartial₁ pressure (-2, 3) = -1 := by
  unfold pressure
  simp [maxwellPartial₁, maxwellPartial₂, fderiv_fun_neg, fderiv_fst, fderiv_snd]

-- Through `maxwell_internalEnergy` at the explicit state: `(∂T/∂V)ₛ = −(∂P/∂S)ᵥ`.
example : maxwellPartial₂ (Prod.snd : ℝ × ℝ → ℝ) (-2, 3) = -maxwellPartial₁ pressure (-2, 3) := by
  obtain ⟨hU, hT, hP⟩ := state_hyp
  exact maxwell_internalEnergy hU hT hP

-- The same potential read as an enthalpy with volume `−P`.
example : maxwellPartial₂ (Prod.snd : ℝ × ℝ → ℝ) (-2, 3) =
    maxwellPartial₁ (fun y => -pressure y) (-2, 3) := by
  obtain ⟨hH, hT, hV⟩ := state_hyp
  exact maxwell_enthalpy hH hT hV

end CoelestisTest.Thermodynamics
