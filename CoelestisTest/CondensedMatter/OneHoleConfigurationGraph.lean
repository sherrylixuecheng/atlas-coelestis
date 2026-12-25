import Coelestis.CondensedMatter.OneHoleConfigurationGraph

/-! Tests for the one-hole configuration-graph hopping matrix (CD-77). -/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter.OneHoleConfigurationGraphTest

open Coelestis.CondensedMatter

/-- A nonconstant symmetric site hopping on three sites: `W i j = i + j`. -/
def W3 (i j : Fin 3) : ℝ := (i.val : ℝ) + j.val

lemma W3_symm : ∀ i j, W3 i j = W3 j i := by
  intro i j
  simp only [W3]
  ring

/-- Hole at site 0, spin up at site 1 and down at site 2. -/
def σ0 : oneHoleSpinConfig (0 : Fin 3) := fun k => decide (k.val.val = 1)

/-- After the hole hops to site 1, the spin from site 1 sits on site 0. -/
def τ1 : oneHoleSpinConfig (1 : Fin 3) := fun k => decide (k.val.val = 0)

/-- Known answer: the hop `0 → 1` sends `σ0` to `τ1`. -/
example : oneHoleSpinHop (0 : Fin 3) 1 σ0 = τ1 := by
  decide

/-- Known answer: a matching hop carries the scalar weight `W 0 1 = 1`. -/
example : oneHoleConfigWeight W3 ⟨0, σ0⟩ ⟨1, τ1⟩ = 1 := by
  have hHop : τ1 = oneHoleSpinHop (0 : Fin 3) 1 σ0 := by decide
  simp [oneHoleConfigWeight, hHop, W3]

/-- Known answer: a hop that does not restore the spins has weight zero. -/
example : oneHoleConfigWeight W3 ⟨0, σ0⟩ ⟨1, fun _ => false⟩ = 0 := by
  have hHop : (fun _ => false : oneHoleSpinConfig (1 : Fin 3)) ≠
      oneHoleSpinHop (0 : Fin 3) 1 σ0 := by decide
  simp [oneHoleConfigWeight, hHop]

/-- Witness of symmetry with the nonconstant symmetric `W3`. -/
example : oneHoleConfigWeight W3 ⟨1, τ1⟩ ⟨0, σ0⟩ = oneHoleConfigWeight W3 ⟨0, σ0⟩ ⟨1, τ1⟩ :=
  oneHole_config_weight_symmetric W3 W3_symm ⟨1, τ1⟩ ⟨0, σ0⟩

/-- Witness of the fiber sum: the configurations with the hole at site 2 receive
total weight `W 0 2 = 2` from `σ0`. -/
example : ∑ τ : oneHoleSpinConfig (2 : Fin 3), oneHoleConfigWeight W3 ⟨0, σ0⟩ ⟨2, τ⟩ = 2 := by
  rw [oneHole_config_weight_fiber W3 ⟨0, σ0⟩ 2]
  norm_num [W3]

end Coelestis.CondensedMatter.OneHoleConfigurationGraphTest
