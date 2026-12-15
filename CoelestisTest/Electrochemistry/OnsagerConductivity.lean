import Coelestis.Electrochemistry.OnsagerConductivity

/-!
# EC-20 witnesses

The leading-order model with zero remainder supplies an exact instance of the hypotheses of the
Kohlrausch slope theorem. A reduced-unit conductivity checks the sign and factor of two of the
electrophoretic term and checks that relaxation acts on both ionic conductivities.
-/

namespace Coelestis.Electrochemistry.Test

open Filter Stoodfast.Chemistry.DebyeHuckel
open scoped Topology

example :
    ∃ conductivity remainder : ℝ → ℝ,
      (∀ᶠ c in 𝓝[Set.Ioi (0 : ℝ)] 0,
        conductivity c = onsagerMolarConductivity 5 7 (onsagerElectrophoreticFactor 1 1 1)
          (onsagerRelaxationFactor 2 1 1 1 1) (kappa 2 1 1 1 1 1 c) + remainder c) ∧
      Tendsto (fun c => remainder c / Real.sqrt c) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  refine ⟨fun c => onsagerMolarConductivity 5 7 (onsagerElectrophoreticFactor 1 1 1)
    (onsagerRelaxationFactor 2 1 1 1 1) (kappa 2 1 1 1 1 1 c), fun _ => 0, ?_, ?_⟩
  · exact Eventually.of_forall (fun _ => (add_zero _).symm)
  · simpa only [zero_div] using tendsto_const_nhds (x := (0 : ℝ))

example : onsagerMolarConductivity 5 7 1 (1 / 4) (kappa 2 1 1 1 1 1 1) = 7 := by
  norm_num [onsagerMolarConductivity, kappa]

end Coelestis.Electrochemistry.Test
