import Coelestis.CriticalPhenomena.YangLeeZerosMomentFree

/-! CP-37 · Tests for the moment-free Yang–Lee theorems.

* The constant one-site family with root −1 (partition polynomial 1 + z) meets the
  hypotheses of `yangLee_analyticPressure_subseq`, and the subsequential limit is
  identified: its real part is log ‖1 + z‖ on the disk.
* The constant one-site family with root 2 meets the degree, center and real-limit
  hypotheses of `yangLee_frequentRoots_of_not_analytic_momentFree`; since its only
  root lies outside the disk, the theorem forces the known answer that the limit
  x ↦ log ‖1 − x/2‖ is analytic at 0.
-/

namespace Coelestis.CriticalPhenomena

open Filter Metric
open scoped Topology

example :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, (P z).re = Real.log ‖1 + z‖ := by
  let roots (_ : ℕ) (_ : Fin 1) : ℂ := -1
  obtain ⟨φ, hφ, P, hP, hconv⟩ := yangLee_analyticPressure_subseq roots (fun _ => 1)
    (M := 1) (Eventually.of_forall fun _ => by norm_num)
    (Eventually.of_forall fun _ _ => by simp [roots])
  refine ⟨φ, hφ, P, hP, fun z hz => ?_⟩
  have h := hconv z hz
  simp only [roots, yangLeePartition, Fin.prod_univ_one, div_neg, div_one, sub_neg_eq_add,
    one_mul] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

example : AnalyticAt ℝ (fun x : ℝ => Real.log ‖1 - (x : ℂ) / 2‖) 0 := by
  by_contra hsing
  have hfreq := yangLee_frequentRoots_of_not_analytic_momentFree (d := fun _ => 1)
    (fun _ _ => (2 : ℂ)) (fun _ => 1) (M := 1)
    (Eventually.of_forall fun _ => by norm_num)
    (Eventually.of_forall fun _ _ => by norm_num)
    (p := fun x : ℝ => Real.log ‖1 - (x : ℂ) / 2‖)
    (fun x _ => by simp [yangLeePartition]) hsing
  obtain ⟨_, _, hj, _⟩ := hfreq.exists
  norm_num at hj

end Coelestis.CriticalPhenomena
