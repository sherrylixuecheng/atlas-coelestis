import Coelestis.Thermodynamics.FiniteGibbsEntropyLimit
import Mathlib.Tactic

set_option autoImplicit false
open Filter Topology
namespace Coelestis.Thermodynamics

example : finiteGibbsProbability (fun b : Bool => if b then 1 else 0) 0 false = 1 / 2 := by
  norm_num [finiteGibbsProbability, Fintype.sum_bool]

example : Tendsto (finiteGibbsEntropy (fun b : Bool => if b then 1 else 0)) atTop (𝓝 0) := by
  have h := finite_gibbs_entropy_tendsto (fun b : Bool => if b then 1 else 0)
    (by intro b; cases b <;> norm_num) ⟨false, rfl⟩
  have hcard : (Finset.univ.filter (fun b : Bool => (if b then 1 else (0 : ℝ)) = 0)).card = 1 := by
    have he : Finset.univ.filter (fun b : Bool => (if b then 1 else (0 : ℝ)) = 0) = {false} := by
      ext b
      cases b <;> norm_num
    rw [he]; exact Finset.card_singleton _
  rw [hcard, Nat.cast_one, Real.log_one] at h
  exact h

end Coelestis.Thermodynamics
