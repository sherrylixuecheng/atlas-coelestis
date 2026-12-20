import Coelestis.Thermodynamics.CoolingWorkLadder

open Coelestis.Thermodynamics

private def swapLevels : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]

example : coolingLadder (fun i : Fin 2 => i.val) swapLevels 0 4 1 3 = 1 := by
  norm_num [coolingLadder,swapLevels]

example : coolingLadder (fun i : Fin 2 => i.val) swapLevels 0 3 1 3 = 0 := by
  norm_num [coolingLadder,swapLevels]

example : (∑' m : ℤ, Complex.normSq
    (coolingLadder (fun i : Fin 2 => i.val) swapLevels 0 m 1 3)) = 1 := by
  rw [cooling_ladder_marginal]
  simp [swapLevels]

example {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {N : ℕ} (β Δ W J T : ℝ)
    (ε : Fin N → ι → ℝ) (lo : Fin N → ℝ) (e : Bool × ι → ℤ)
    (U : Matrix (Bool × ι) (Bool × ι) ℂ) (n : ℤ)
    (hu : U ∈ Matrix.unitaryGroup (Bool × ι) ℂ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT : 0 < T)
    (he : ∀ j i, lo j ≤ ε j i ∧ ε j i ≤ lo j + J)
    (hgrid : ∀ x, (e x : ℝ) = coolingJointEnergy Δ (fun i => ∑ j, ε j i) x)
    (hw : ∀ y m x, coolingLadder e U y m x n ≠ 0 → |(m : ℝ) - n| ≤ W)
    (hg : coolingExcitedPopulation β Δ (fun i => ∑ j, ε j i)
      (Matrix.of fun y x => ∑' m : ℤ, Complex.normSq (coolingLadder e U y m x n)) =
      Real.exp (-Δ/T) / (1 + Real.exp (-Δ/T))) :
    Δ / T ≤ min (β * (Δ + N*J)) (β*W + Real.log (1 + Real.exp (β*Δ))) := by
  exact cooling_ladder_finite_gibbs_resource_bound β Δ W J T ε lo e U n hu hβ hΔ hT he hgrid hw hg
