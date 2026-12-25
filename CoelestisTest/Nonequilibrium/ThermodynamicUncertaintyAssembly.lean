import Coelestis.Nonequilibrium.ThermodynamicUncertaintyAssembly
import CoelestisTest.Nonequilibrium.JumpGeneratorUncertaintyWitness

/-!
# NE-16 assembly: witnesses for both branches

The network branch is instantiated on the uniformly biased three-state ring of
`CoelestisTest.Nonequilibrium.JumpGeneratorUncertaintyWitness` (one-way fluxes `2` and `1`,
unit counting weight), for which we build the full `JumpMomentLaw`. The parallel branch is
instantiated on two independent channels with distinct rates.
-/

set_option autoImplicit false
open Set
open scoped InnerProductSpace

namespace CoelestisTest.Nonequilibrium.ThermodynamicUncertaintyAssemblyTest

open Coelestis.Nonequilibrium
open CoelestisTest.Nonequilibrium.JumpGeneratorWitness

lemma hasDerivAt_eventually_linear {f : ℝ → ℝ} {c t : ℝ} (ht : 0 < t)
    (hf : ∀ s, 0 < s → f s = c * s) : HasDerivAt f c t := by
  have hlin : HasDerivAt (fun s : ℝ => c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact hf s hs

/-- The biased three-state ring satisfies every field of `JumpMomentLaw`. -/
lemma ring_law : JumpMomentLaw src dst a b w (fun e => networkScore (a e) (b e)) π e₀ X Z m dm where
  unit := norm_e₀
  initial := by simp [X, Z]
  score_initial := by simp [Z]
  cond_initial := fun _ => rfl
  cond_cont := fun _ => continuousOn_const
  cond_deriv := fun _ _ _ => hasDerivAt_const _ _
  forward := by
    intro t _ u
    have hCoeff : ∀ e, a e * m t (src e) - b e * m t (dst e) +
        networkScore (a e) (b e) * (a e + b e) = a e - b e := by
      intro e
      simp only [a, b, m, score_val]
      norm_num
    simp only [hCoeff, hstat u]
    simp [dm]
  total := fun t _ => by simp [inner_one_Z, m]
  mean_cont := (continuous_const.inner continuous_X).continuousOn
  mean := by
    intro t ht
    refine hasDerivAt_eventually_linear ht fun s _ => ?_
    rw [inner_one_X]
    simp only [w, a, b, Fin.sum_univ_three]
    ring
  bracket_cont := (continuous_Z.norm.pow 2).continuousOn
  bracket := by
    intro t ht
    refine hasDerivAt_eventually_linear ht fun s hs => ?_
    rw [norm_Z_sq hs.le]
    simp only [a, b, score_val, Fin.sum_univ_three]
    ring
  mixed_cont := (continuous_X.inner continuous_Z).continuousOn
  mixed := by
    intro t ht
    refine hasDerivAt_eventually_linear ht fun s hs => ?_
    rw [inner_X_Z hs.le]
    simp only [w, a, b, m, score_val, Fin.sum_univ_three]
    ring

/-- Witness of the network branch on the biased ring at time `T = 2`: all hypotheses
hold together, including a nonzero mean current. -/
example : 2 * ⟪e₀, X 2⟫_ℝ ^ 2 ≤
    ‖X 2 - ⟪e₀, X 2⟫_ℝ • e₀‖ ^ 2 * (2 * ∑ e, (a e - b e) * Real.log (a e / b e)) :=
  thermodynamic_uncertainty_assembly src dst a b w π e₀ X Z m dm
    (fun _ => by norm_num [a]) (fun _ => by norm_num [b]) (fun _ => by norm_num [π])
    hstat ring_law 2 (by norm_num)

/-- Known answer from the network branch: with mean `6`, variance `18` and entropy
production `6 log 2` at `T = 2`, the bound reads `72 ≤ 108 log 2`, i.e. `log 2 ≥ 2/3`. -/
example : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have h := thermodynamic_uncertainty_assembly src dst a b w π e₀ X Z m dm
    (fun _ => by norm_num [a]) (fun _ => by norm_num [b]) (fun _ => by norm_num [π])
    hstat ring_law 2 (by norm_num)
  rw [ring_variance (by norm_num), inner_one_X, ring_entropy_production] at h
  nlinarith [h]

/-- Witness of the parallel branch: two channels with rates `(2, 1)` and `(1, 3)`,
weights `1` and `-1`, at time `T = 1/2`. -/
example : 2 * ((1 / 2 : ℝ) * ∑ i, ![1, -1] i * (![2, 1] i - ![1, 3] i)) ^ 2 ≤
    ((1 / 2 : ℝ) * ∑ i, ![1, -1] i ^ 2 * (![2, 1] i + ![1, 3] i)) *
      ((1 / 2 : ℝ) * ∑ i, (![2, 1] i - ![1, 3] i) * Real.log (![2, 1] i / ![1, 3] i)) :=
  thermodynamic_uncertainty_parallel_assembly (ι := Fin 2) ![2, 1] ![1, 3] ![1, -1]
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (by norm_num)

/-- Known answer from a single parallel channel with rates `2` and `1` at `T = 1`:
mean `1`, variance `3`, entropy production `log 2`, so `2 ≤ 3 log 2`. -/
example : (2 : ℝ) ≤ 3 * Real.log 2 := by
  have h := thermodynamic_uncertainty_parallel_assembly (ι := Unit) (fun _ => 2) (fun _ => 1)
    (fun _ => 1) (fun _ => by norm_num) (fun _ => by norm_num) (T := 1) (by norm_num)
  norm_num at h
  linarith

end CoelestisTest.Nonequilibrium.ThermodynamicUncertaintyAssemblyTest
