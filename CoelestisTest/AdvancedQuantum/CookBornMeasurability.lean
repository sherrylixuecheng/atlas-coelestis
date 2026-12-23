import Coelestis.AdvancedQuantum.CookBornMeasurability

/-! # QA-54 tests

* `cook_iterate_measurable` for the non-zero Gaussian potential `V(y) = exp(-y²)`, and the known
  answer that the first Born iterate is the plane wave for every potential.
* `cook_iterate_tendsto` and `cook_borel_packet_bound` with every hypothesis discharged for the
  free problem `V = 0`: cutoff `a = 1`, momentum `k = 2`, the plane waves as outgoing solutions,
  and the non-zero energy profile equal to `1` on `[1, 2]` (zero below the cutoff).
* The same two theorems for the non-zero Gaussian potential with cutoff `a = 6`, using the outgoing
  solutions supplied by `cook_distorted_family`. -/

open Coelestis.AdvancedQuantum MeasureTheory Filter
open scoped Topology FourierTransform BoundedContinuousFunction

example (right : Bool) (n : ℕ) (k x : ℝ) :
    cookIterate (fun _ => 0) right (n+1) k x = cookPlaneWave right k x := by
  simp [cookIterate]

example (right : Bool) (n : ℕ) :
    Measurable (fun z : ℝ × ℝ => cookIterate (fun _ => 0) right n z.1 z.2) :=
  cook_iterate_measurable measurable_const right n

namespace CoelestisTest.AdvancedQuantum.CookBornMeasurability

/-- Headline measurability for a non-zero Borel potential. -/
example (right : Bool) (n : ℕ) :
    Measurable (fun z : ℝ × ℝ =>
      cookIterate (fun y => Real.exp (-y ^ 2)) right n z.1 z.2) :=
  cook_iterate_measurable (by fun_prop) right n

/-- Known answer: the first Born iterate is the incident plane wave, for any potential. -/
example (right : Bool) (k x : ℝ) :
    cookIterate (fun y => Real.exp (-y ^ 2)) right 1 k x = cookPlaneWave right k x := by
  simp [cookIterate]

/-- Known answer: the plane wave equals `1` at the origin. -/
example (right : Bool) (k : ℝ) : cookPlaneWave right k 0 = 1 := by
  simp [cookPlaneWave]

private theorem free_weak : Real.pi * (∫ y, |(fun _ : ℝ => (0 : ℝ)) y|) < 1 := by
  simp

private theorem free_solution (right : Bool) (k : ℝ) (x : ℝ) :
    cookPlaneWave right k x =
      cookPlaneWave right k x + cookInteraction (fun _ => 0) k (cookPlaneWave right k) x := by
  simp [cookInteraction]

/-- Born series convergence with every hypothesis discharged (`V = 0`, `a = 1`, `k = 2`). -/
example (right : Bool) (x : ℝ) :
    Tendsto (fun n => cookIterate (fun _ => 0) right n 2 x) atTop
      (𝓝 (cookPlaneWave right 2 x)) :=
  cook_iterate_tendsto (by simp) one_pos one_le_two free_weak right
    (cookPlaneWave right 2) (free_solution right 2) x

/-- The energy profile `1` on `[1, 2]`. -/
private noncomputable def profile : ℝ → ℂ := (Set.Icc (1 : ℝ) 2).indicator fun _ => 1

private theorem profile_memLp : MemLp profile 2 volume :=
  memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ) (Or.inr measure_Icc_lt_top.ne)

private theorem profile_cut : ∀ E < (1 : ℝ) ^ 2, profile E = 0 := by
  intro E hE
  exact if_neg fun h => by norm_num at hE; linarith [h.1]

/-- Headline packet bound with every hypothesis discharged (`V = 0`, `a = 1`, `profile ≠ 0`). -/
example (right : Bool) (x : ℝ) :
    ∃ hg : MemLp (fun E => cookPlaneWave right (Real.sqrt E) x * profile E) 2 volume,
      ‖𝓕 (hg.toLp _)‖ ≤
        1 / (1 - Real.pi * (∫ y, |(fun _ : ℝ => (0 : ℝ)) y|)) * ‖profile_memLp.toLp profile‖ :=
  cook_borel_packet_bound (by simp) measurable_const one_pos free_weak right
    (fun k => cookPlaneWave right k) (fun k _ x => free_solution right k x) x profile
    profile_memLp profile_cut

/-! ## Non-zero potential

The Gaussian `V(y) = exp(-y²)` has `∫ |V| = √π`, so `π ∫ |V| = π^{3/2} ≈ 5.57 < 6`. With the cutoff
`a = 6` the weak-coupling hypothesis holds, `cook_distorted_family` supplies genuine outgoing
solutions of the Lippmann–Schwinger equation for `V ≠ 0`, and both headline theorems apply. -/

private noncomputable def gauss (y : ℝ) : ℝ := Real.exp (-y ^ 2)

private theorem gauss_integrable : Integrable gauss := by
  have h := integrable_exp_neg_mul_sq (b := 1) one_pos
  simp only [neg_mul, one_mul] at h
  exact h

private theorem gauss_abs_integral : (∫ y, |gauss y|) = Real.sqrt Real.pi := by
  simp_rw [gauss, abs_of_pos (Real.exp_pos _)]
  simpa using integral_gaussian 1

private theorem gauss_weak : Real.pi * (∫ y, |gauss y|) < 6 := by
  rw [gauss_abs_integral]
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hsq : Real.sqrt Real.pi < 1.78 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  nlinarith [Real.sqrt_nonneg Real.pi]

/-- Known answer: the weak-coupling quantity of the Gaussian is `π √π`, which is non-zero. -/
example : Real.pi * (∫ y, |gauss y|) = Real.pi * Real.sqrt Real.pi ∧
    0 < Real.pi * (∫ y, |gauss y|) := by
  rw [gauss_abs_integral]
  exact ⟨rfl, mul_pos Real.pi_pos (Real.sqrt_pos.2 Real.pi_pos)⟩

/-- Born series convergence for the non-zero Gaussian potential (`a = k = 6`), to the outgoing
solution built by `cook_distorted_family`. -/
example (right : Bool) (x : ℝ) : ∃ u : ℝ →ᵇ ℂ,
    (∀ y, u y = cookPlaneWave right 6 y + cookInteraction gauss 6 u y) ∧
    Tendsto (fun n => cookIterate gauss right n 6 x) atTop (𝓝 (u x)) := by
  obtain ⟨u, hu⟩ := cook_distorted_family gauss_integrable (by norm_num : (0 : ℝ) < 6) gauss_weak
    right
  have hfix := (hu 6 le_rfl).1
  exact ⟨u 6, hfix, cook_iterate_tendsto gauss_integrable (by norm_num) le_rfl gauss_weak right
    (u 6) hfix x⟩

/-- The energy profile `1` on `[36, 37]`, zero below the cutoff `a² = 36`. -/
private noncomputable def profile6 : ℝ → ℂ := (Set.Icc (36 : ℝ) 37).indicator fun _ => 1

private theorem profile6_memLp : MemLp profile6 2 volume :=
  memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
    (Or.inr measure_Icc_lt_top.ne)

private theorem profile6_cut : ∀ E < (6 : ℝ) ^ 2, profile6 E = 0 := by
  intro E hE
  exact Set.indicator_of_notMem (fun h => by norm_num at hE; linarith [h.1]) _

/-- Known answer: the profile is `1` at the energy `E = 36` (momentum `6`). -/
example : profile6 36 = 1 := by
  norm_num [profile6]

/-- Headline packet bound for the non-zero Gaussian potential (`a = 6`, profile on `[36, 37]`),
with the distorted plane waves of `cook_distorted_family`. -/
example (right : Bool) (x : ℝ) : ∃ u : ℝ → ℝ →ᵇ ℂ,
    ∃ hg : MemLp (fun E => u (Real.sqrt E) x * profile6 E) 2 volume,
      ‖𝓕 (hg.toLp _)‖ ≤
        6 / (6 - Real.pi * (∫ y, |gauss y|)) * ‖profile6_memLp.toLp profile6‖ := by
  obtain ⟨u, hu⟩ := cook_distorted_family gauss_integrable (by norm_num : (0 : ℝ) < 6) gauss_weak
    right
  exact ⟨u, cook_borel_packet_bound gauss_integrable (by unfold gauss; fun_prop) (by norm_num)
    gauss_weak right u (fun k hk => (hu k hk).1) x profile6 profile6_memLp profile6_cut⟩

end CoelestisTest.AdvancedQuantum.CookBornMeasurability
