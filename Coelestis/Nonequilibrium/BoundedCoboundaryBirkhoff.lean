import Mathlib.Dynamics.BirkhoffSum.NormedSpace

/-!
# NE-17 · Pointwise Birkhoff limits of an invariant part plus a bounded coboundary

For a self-map, an invariant real observable and a perturbation bounded along the
specified forward orbit, the average of the invariant observable plus the perturbation's
coboundary converges to the invariant value at the starting point. The bounded endpoint
difference divided by sample size vanishes. Almost-everywhere convergence for general
integrable observables and the conditional expectation remain open.
-/

open Filter
open scoped Topology

namespace Coelestis.Nonequilibrium
set_option autoImplicit false

theorem birkhoffAverage_invariant_add_bounded_coboundary {α : Type*} (f : α → α)
    (g u : α → ℝ) (x : α) (hg : ∀ y, g (f y) = g y)
    (hu : Bornology.IsBounded (Set.range (fun n : ℕ => u (f^[n] x)))) :
    Tendsto (fun n => birkhoffAverage ℝ f (fun y => g y + (u (f y) - u y)) n x)
      atTop (𝓝 (g x)) := by
  have hinv : ∀ n : ℕ, g (f^[n] x) = g x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hg, ih]
  have havg (n : ℕ) (hn : n ≠ 0) : birkhoffAverage ℝ f g n x = g x := by
    simp [birkhoffAverage, birkhoffSum, hinv, Nat.cast_ne_zero.mpr hn]
  have hconst : Tendsto (fun n => birkhoffAverage ℝ f g n x) atTop (𝓝 (g x)) :=
    tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn => (havg n hn).symm)
  have hsub := tendsto_birkhoffAverage_apply_sub_birkhoffAverage ℝ hu
  have hadd := hconst.add hsub
  rw [add_zero] at hadd
  convert hadd using 2
  rename_i n
  change birkhoffAverage ℝ f (g + (u ∘ f - u)) n x = _
  rw [birkhoffAverage_add_apply, birkhoffAverage_sub_apply, birkhoffAverage_comp_apply]

end Coelestis.Nonequilibrium
