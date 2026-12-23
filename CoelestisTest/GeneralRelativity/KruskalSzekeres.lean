import Coelestis.GeneralRelativity.KruskalSzekeres

/-!
# Tests for GR-22 · Kruskal–Szekeres extension of the Schwarzschild metric

* **Horizon radius.** `r(0) = 2M`: the horizon `X = ±T` (`UV = 0`) is at `r = 2M`.
* **Metric on the horizon.** At the bifurcation sphere `T = X = 0`, `θ = π/2`, the metric is
  `diag(−16 M²/e, 16 M²/e, 4M², 4M²)`, with nonzero determinant: the horizon is a regular point
  of the chart (a point that `schU` excludes).
* **Kretschmann on the horizon.** At the horizon point `T = X = 1`, `K = 48 M²/(2M)⁶ = 3/(4 M⁴)`.
* **Exterior map.** `(t, r, θ, φ) = (0, 4M, π/2, 0)` lies in the Schwarzschild exterior and is sent
  to `(T, X) = (0, e)`, a point of the right wedge (witness for the pullback and bijection
  hypotheses).
* **Singularity approach.** The point `(T, X) = (1, 0)`, `θ = π/2`, satisfies `T² − X² = 1` and
  is a limit of domain points, so the filter in `kretschmann_kruskal_tendsto_atTop` is nontrivial.
-/

set_option autoImplicit false

open Lightlike Matrix Real Filter Topology Set

noncomputable section

namespace Coelestis.GeneralRelativity.Test

/-- The horizon `X² − T² = 0` sits at `r = 2M`. -/
private theorem kruskalR_zero {M : ℝ} (hM : 0 < M) : kruskalR M 0 = 2 * M := by
  have h := kruskalR_kruskalH hM (by positivity : (0 : ℝ) < 2 * M)
  rwa [kruskalH_two_M hM] at h

/-- The bifurcation sphere point `T = X = 0`, `θ = π/2` lies in the Kruskal domain. -/
private theorem bifurcation_mem : (![0, 0, π / 2, 0] : Fin 4 → ℝ) ∈ kruskalDomain := by
  refine ⟨by simp, by simp [pi_pos], by simp; linarith [pi_pos]⟩

/-- Known answer: the metric at the bifurcation sphere is `diag(−16M²/e, 16M²/e, 4M², 4M²)`. -/
example {M : ℝ} (hM : 0 < M) :
    kruskalD M ![0, 0, π / 2, 0] = ![-(16 * M ^ 2 * exp (-1)), 16 * M ^ 2 * exp (-1),
      4 * M ^ 2, 4 * M ^ 2] := by
  have hM' := hM.ne'
  have hr := kruskalR_zero hM
  have he : -(2 * M) / (2 * M) = -1 := by field_simp
  simp only [kruskalD, kruskalF]
  simp [hr]
  rw [he]
  constructor
  · field_simp; ring
  · ring

/-- The horizon is a regular point: the Kruskal metric is invertible at `T = X = 0`. -/
example {M : ℝ} (hM : 0 < M) : IsUnit (kruskalMetric M ![0, 0, π / 2, 0]).det :=
  (kruskal_isLorentzian hM).1.isUnit_det _ bifurcation_mem

/-- Known answer: on the horizon point `T = X = 1`, `K = 48 M² / (2M)⁶ = 3 / (4 M⁴)`. -/
example {M : ℝ} (hM : 0 < M) :
    kretschmann (kruskalMetric M) ![1, 1, π / 2, 0] = 3 / (4 * M ^ 4) := by
  have hmem : (![1, 1, π / 2, 0] : Fin 4 → ℝ) ∈ kruskalDomain :=
    ⟨by simp, by simp [pi_pos], by simp; linarith [pi_pos]⟩
  rw [kretschmann_kruskal hM hmem]
  have : (![1, 1, π / 2, 0] : Fin 4 → ℝ) 1 ^ 2 - (![1, 1, π / 2, 0] : Fin 4 → ℝ) 0 ^ 2 = 0 := by
    simp
  rw [this, kruskalR_zero hM]
  have hM' := hM.ne'
  field_simp
  ring

/-- Witness: `(t, r, θ, φ) = (0, 4M, π/2, 0)` is in the Schwarzschild exterior. -/
private theorem ext_point_mem {M : ℝ} (hM : 0 < M) : (![0, 4 * M, π / 2, 0] : Fin 4 → ℝ) ∈ schU M :=
  ⟨by simp; linarith, by simp [pi_pos], by simp; linarith [pi_pos]⟩

/-- Known answer: the exterior map sends `(0, 4M, π/2, 0)` to `(T, X, θ, φ) = (0, e, π/2, 0)`. -/
private theorem ext_point_image {M : ℝ} (hM : 0 < M) :
    kruskalExt M ![0, 4 * M, π / 2, 0] = ![0, exp 1, π / 2, 0] := by
  have hM' := hM.ne'
  have h1 : 4 * M / (2 * M) - 1 = 1 := by field_simp; ring
  have h2 : 4 * M / (4 * M) = 1 := by field_simp
  funext i; fin_cases i <;> simp [kruskalExt, h1, h2]

/-- The image point lies in the right wedge, as `kruskalExt_bijOn` requires. -/
example {M : ℝ} (hM : 0 < M) : kruskalExt M ![0, 4 * M, π / 2, 0] ∈ kruskalRight := by
  rw [ext_point_image hM]
  exact ⟨by simp [exp_pos], by simp [pi_pos], by simp; linarith [pi_pos]⟩

/-- Non-vacuity of GR-22.10: `(T, X) = (1, 0)` is on `T² − X² = 1` and is approached from inside
the Kruskal domain. -/
example : (![1, 0, π / 2, 0] : Fin 4 → ℝ) 0 ^ 2 - (![1, 0, π / 2, 0] : Fin 4 → ℝ) 1 ^ 2 = 1 ∧
    (𝓝[kruskalDomain] (![1, 0, π / 2, 0] : Fin 4 → ℝ)).NeBot := by
  refine ⟨by simp, mem_closure_iff_nhdsWithin_neBot.mp ?_⟩
  let c : ℝ → Fin 4 → ℝ := fun t => ![t, 0, π / 2, 0]
  have hc : Continuous c := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [c] <;> fun_prop
  have h1 : (1 : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.mpr zero_le_one
  have hmem := hc.continuousWithinAt.mem_closure_image h1
  refine closure_mono ?_ hmem
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨?_, by simp [c, pi_pos], by simp [c]; linarith [pi_pos]⟩
  simp only [c]
  simp [abs_of_pos ht.1, ht.2]

/-- Concrete mass `M = 1`: the horizon radius is `2`. -/
example : kruskalR 1 0 = 2 := by
  simpa using kruskalR_zero (M := 1) one_pos

/-- Concrete mass `M = 1`: the Kruskal metric solves the vacuum equations on its domain. -/
example : IsVacuumSolution 0 (kruskalMetric 1) kruskalDomain :=
  kruskal_isVacuumSolution one_pos

/-- Concrete mass `M = 1`: the Kretschmann scalar diverges approaching `(T, X) = (1, 0)`. -/
example : Tendsto (kretschmann (kruskalMetric 1)) (𝓝[kruskalDomain] ![1, 0, π / 2, 0]) atTop :=
  kretschmann_kruskal_tendsto_atTop one_pos (by simp)

end Coelestis.GeneralRelativity.Test
