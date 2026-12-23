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

/-- A doubly degenerate ground level: energies `(0, 0, 2)` give the residual entropy `log 2`
(third law with ground-state degeneracy two). -/
example : Tendsto (finiteGibbsEntropy ![(0 : ℝ), 0, 2]) atTop (𝓝 (Real.log 2)) := by
  have h := finite_gibbs_entropy_tendsto ![(0 : ℝ), 0, 2]
    (by intro i; fin_cases i <;> norm_num) ⟨0, rfl⟩
  have he : Finset.univ.filter (fun j : Fin 3 => ![(0 : ℝ), 0, 2] j = 0) = {0, 1} := by
    ext j
    fin_cases j <;> simp
  rw [he, Finset.card_pair (by decide)] at h
  simpa using h

/-- Known answer at infinite temperature `β = 0`: each of three levels has probability `1/3`. -/
example : finiteGibbsProbability ![(0 : ℝ), 0, 2] 0 2 = 1 / 3 := by
  norm_num [finiteGibbsProbability, Fin.sum_univ_three]

end Coelestis.Thermodynamics
