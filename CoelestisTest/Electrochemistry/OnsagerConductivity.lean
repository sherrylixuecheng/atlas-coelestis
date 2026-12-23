import Coelestis.Electrochemistry.OnsagerConductivity

/-!
# EC-20 witnesses

The leading-order model with zero remainder supplies an exact instance of the hypotheses of the
Kohlrausch slope theorem. A reduced-unit conductivity checks the sign and factor of two of the
electrophoretic term and checks that relaxation acts on both ionic conductivities.
-/

set_option autoImplicit false

namespace Coelestis.Electrochemistry.Test

open Filter Stoodfast.Chemistry.DebyeHuckel
open scoped Topology

/-- Leading-order model with `Λ₊ = 5`, `Λ₋ = 7` and unit physical constants. -/
private noncomputable def modelConductivity (c : ℝ) : ℝ :=
  onsagerMolarConductivity 5 7 (onsagerElectrophoreticFactor 1 1 1)
    (onsagerRelaxationFactor 2 1 1 1 1) (kappa 2 1 1 1 1 1 c)

private lemma model_eq :
    ∀ᶠ c in 𝓝[Set.Ioi (0 : ℝ)] 0,
      modelConductivity c = onsagerMolarConductivity 5 7 (onsagerElectrophoreticFactor 1 1 1)
        (onsagerRelaxationFactor 2 1 1 1 1) (kappa 2 1 1 1 1 1 c) + (fun _ => (0 : ℝ)) c :=
  Eventually.of_forall (fun _ => (add_zero _).symm)

private lemma zero_remainder :
    Tendsto (fun c => (fun _ => (0 : ℝ)) c / Real.sqrt c) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  simpa only [zero_div] using tendsto_const_nhds (x := (0 : ℝ))

/-- The Kohlrausch slope theorem applied to the model with zero remainder. -/
private lemma model_slope :
    Tendsto (fun c => (modelConductivity c - (5 + 7)) / Real.sqrt c) (𝓝[Set.Ioi 0] 0)
      (𝓝 (-(2 * onsagerElectrophoreticFactor 1 1 1 * kappa 2 1 1 1 1 1 1 +
        onsagerRelaxationFactor 2 1 1 1 1 * kappa 2 1 1 1 1 1 1 * (5 + 7)))) :=
  onsager_kohlrausch_slope 2 1 1 1 1 1 1 5 7 modelConductivity (fun _ => 0) model_eq
    zero_remainder

/-- Infinite dilution: the model conductivity tends to `Λ₊ + Λ₋ = 12`. -/
example : Tendsto modelConductivity (𝓝[Set.Ioi 0] 0) (𝓝 12) := by
  have h := onsager_infinite_dilution 5 7 _ modelConductivity model_slope
  norm_num at h
  exact h

/-- Known answer in reduced units: `κ = 1`, electrophoretic factor `1`, relaxation `1/4` give
`5·(3/4) − 1 + 7·(3/4) − 1 = 7`. -/
example : onsagerMolarConductivity 5 7 1 (1 / 4) (kappa 2 1 1 1 1 1 1) = 7 := by
  norm_num [onsagerMolarConductivity, kappa]

end Coelestis.Electrochemistry.Test
