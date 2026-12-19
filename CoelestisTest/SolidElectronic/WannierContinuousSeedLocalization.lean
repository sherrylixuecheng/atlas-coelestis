import Coelestis.SolidElectronic.WannierContinuousSeedLocalization

/-! # BS-10 · A constant atomic band meets the localization hypotheses -/

open Coelestis.SolidElectronic
open scoped Matrix

example : ∃ g : ℂ → Unit → ℂ, Function.Periodic g (2 * Real.pi : ℂ) ∧
    (∀ x : ℝ, ∑ i, ‖g x i‖ ^ 2 = 1) ∧
    ∃ d : ℝ, 0 < d ∧ ∀ i, ∃ M : ℝ, ∀ n : ℤ,
      ‖wannierStripCoeff (fun z => g z i) n‖ ≤ M * Real.exp (-d * |(n : ℝ)|) := by
  let P : ℂ → Matrix Unit Unit ℂ := fun _ => 1
  let u : Unit → C(UnitAddTorus Unit, ℂ) := fun _ => 1
  obtain ⟨g, hp, hu, hdecay⟩ := wannier_continuous_seed_exponential P u 1 1
    zero_lt_one zero_lt_one (fun _ _ => continuous_const) (fun _ => rfl)
    (fun _ _ _ _ => differentiableAt_const _) (fun _ => by simp [P])
    (fun _ v => by simp [P]) (fun _ => by simp [u])
    (fun _ => by simp [P])
  exact ⟨g, hp, fun x => (hu x).2, hdecay⟩
