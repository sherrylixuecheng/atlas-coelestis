import Coelestis.SoftMatter.FixedTubeAbsorption

/-!
# PS-11 · Finite-horizon construction of the fixed-tube exit mean

At each transient site a symmetric step is chosen with probabilities 1/2
and 1/2 and incurs mean holding time δ ≥ 0. The accumulated mean holding
time when stopped at an end or at a prescribed step horizon is evaluated
by backwards conditioning. The finite-horizon values increase, and the
quadratic solution bounds them. We take the limit in the first-step equation
and apply discrete Poisson uniqueness. Independent renewal cycles and
the physical Rouse law are outside this construction.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open Filter
open scoped Topology

/-- Accumulated mean time with the number of steps capped at the horizon. -/
noncomputable def tubeTruncatedMean (m : ℕ) (δ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, i =>
      if 0 < i ∧ i < m then
        δ + (tubeTruncatedMean m δ n (i - 1) + tubeTruncatedMean m δ n (i + 1)) / 2
      else 0

/-- The limit of finite-horizon conditioning is the uncapped Poisson mean. -/
theorem tube_truncatedMean_tendsto (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 ≤ δ)
    (i : ℕ) (hi : i ≤ m) :
    Tendsto (fun n => tubeTruncatedMean m δ n i) atTop
      (𝓝 (δ * (i : ℝ) * ((m : ℝ) - i))) := by
  let q : ℕ → ℝ := fun i => δ * (i : ℝ) * ((m : ℝ) - i)
  have qStep (i : ℕ) (hi : 0 < i ∧ i < m) :
      δ + (q (i - 1) + q (i + 1)) / 2 = q i := by
    have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
    simp only [q, hcast, Nat.cast_add, Nat.cast_one]
    ring
  have hMonoStep (n : ℕ) : ∀ j, tubeTruncatedMean m δ n j ≤ tubeTruncatedMean m δ (n + 1) j := by
    induction n with
    | zero =>
      intro j
      by_cases hj : 0 < j ∧ j < m <;> simp [tubeTruncatedMean, hj, hδ]
    | succ n ih =>
      intro j
      by_cases hj : 0 < j ∧ j < m
      · change
          (if 0 < j ∧ j < m then
            δ + (tubeTruncatedMean m δ n (j - 1) + tubeTruncatedMean m δ n (j + 1)) / 2
            else 0) ≤
          (if 0 < j ∧ j < m then
            δ + (tubeTruncatedMean m δ (n + 1) (j - 1) +
              tubeTruncatedMean m δ (n + 1) (j + 1)) / 2
            else 0)
        simp only [if_pos hj]
        linarith [ih (j - 1), ih (j + 1)]
      · simp [tubeTruncatedMean, hj]
  have hUpper (n : ℕ) : ∀ j ≤ m, tubeTruncatedMean m δ n j ≤ q j := by
    induction n with
    | zero =>
      intro j hj
      have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
      change 0 ≤ δ * (j : ℝ) * ((m : ℝ) - j)
      positivity
    | succ n ih =>
      intro j hj
      by_cases hInterior : 0 < j ∧ j < m
      · rw [tubeTruncatedMean, if_pos hInterior, ← qStep j hInterior]
        linarith [ih (j - 1) (by omega), ih (j + 1) (by omega)]
      · have hEnd : j = 0 ∨ j = m := by omega
        rcases hEnd with rfl | rfl <;> simp [tubeTruncatedMean, q]
  let u : ℕ → ℝ := fun j => ⨆ n, tubeTruncatedMean m δ n j
  have hu (j : ℕ) (hj : j ≤ m) :
      Tendsto (fun n => tubeTruncatedMean m δ n j) atTop (𝓝 (u j)) := by
    apply tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => hMonoStep n j)
    exact ⟨q j, by rintro _ ⟨n, rfl⟩; exact hUpper n j hj⟩
  have hEnd (j : ℕ) (hj : j ≤ m) (hOutside : ¬ (0 < j ∧ j < m)) : u j = 0 := by
    apply tendsto_nhds_unique (hu j hj)
    have hz (n : ℕ) : tubeTruncatedMean m δ n j = 0 := by
      cases n <;> simp [tubeTruncatedMean, hOutside]
    simpa only [hz] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hRec : IsTubeExitMean m δ u := by
    refine ⟨hEnd 0 (by omega) (by omega), hEnd m le_rfl (by omega), ?_⟩
    intro k hk
    have hMid : 0 < k + 1 ∧ k + 1 < m := by omega
    have hv := (hu (k + 1) (by omega)).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun n => tubeTruncatedMean m δ (n + 1) (k + 1)) atTop
      (𝓝 (u (k + 1))) at hv
    simp only [tubeTruncatedMean, if_pos hMid, Nat.add_sub_cancel] at hv
    have hw := ((hu k (by omega)).add (hu (k + 2) hk)).div_const (2 : ℝ)
    have h := tendsto_nhds_unique hv (tendsto_const_nhds.add hw)
    linarith
  have hValue := (tubeExitMean_iff m hm δ u).mp hRec i hi
  rw [← hValue]
  exact hu i hi

end Coelestis.SoftMatter
