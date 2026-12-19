import Coelestis.CondensedMatter.OneHoleConfigurationGraph

open Coelestis.CondensedMatter
open scoped BigOperators

example (σ : oneHoleSpinConfig (false : Bool)) :
    ∑ τ : oneHoleSpinConfig (true : Bool),
      oneHoleConfigWeight (fun _ _ : Bool => (3 : ℝ)) ⟨false, σ⟩ ⟨true, τ⟩ = 3 :=
  oneHole_config_weight_fiber (fun _ _ => 3) ⟨false, σ⟩ true
