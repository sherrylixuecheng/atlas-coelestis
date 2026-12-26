import Coelestis.ChemicalEngineering.GraetzSeriesNusselt
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# The inlet profile and the wall value in a Graetz expansion (CE-10)

Theory. Graetz problem with a zero (reduced) wall temperature. Every radial mode vanishes at the
wall `r = 1`.

Main results.
* `graetz_inlet_wall_value`: if the modal series sums to the inlet profile at `r = 1` as well,
  the profile vanishes there. No majorant and no convergence elsewhere is needed. A uniform inlet
  temperature is therefore excluded by the hypothesis on the closed interval.
* `graetz_half_open_expansion_tendsto`: with a summable majorant, an expansion on `[0, 1)` alone
  already forces the profile to tend to `0` at the wall, so a uniform inlet is still excluded.
* `graetz_inlet_not_uniform`: a field with zero wall value cannot converge to an inlet profile
  with nonzero wall value uniformly on `[0, 1]`, nor pointwise at `r = 1`.

So for a uniform inlet the correct mode of convergence is weighted `L²` on `[0, 1]`, or locally
uniform on `[0, 1)`, not uniform convergence on the closed interval.

Proof sketch. All terms vanish at `r = 1`; sums are unique. A uniformly convergent series of
continuous functions is continuous. Uniform convergence would give convergence at `r = 1`.

Not covered: local uniform convergence on `[0, 1)` for a uniform inlet.

Catalogue id: CE-10. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open Set Filter Topology

/-- A pointwise modal expansion at the wall forces a zero wall value of the inlet profile. -/
theorem graetz_inlet_wall_value (q c : ℕ → ℝ) (f : ℝ → ℝ)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0)
    (hExpWall : HasSum (fun i => c i * graetzMode (q i) 1) (f 1)) : f 1 = 0 := by
  have hZero : (fun i => c i * graetzMode (q i) 1) = fun _ => 0 := by
    funext i
    rw [graetzMode_one, hWall i, mul_zero]
  rw [hZero] at hExpWall
  exact hExpWall.unique hasSum_zero

/-- With a summable majorant, an expansion on `[0, 1)` forces the profile to `0` at the wall. -/
theorem graetz_half_open_expansion_tendsto (q c B : ℕ → ℝ) (f : ℝ → ℝ)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0)
    (hB : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, |graetzMode (q i) r| ≤ B i)
    (hcB : Summable fun i => |c i| * B i)
    (hExp : ∀ r ∈ Ico (0 : ℝ) 1, HasSum (fun i => c i * graetzMode (q i) r) (f r)) :
    Tendsto f (𝓝[Ico 0 1] 1) (𝓝 0) := by
  have hCont : ContinuousOn (fun r => ∑' i, c i * graetzMode (q i) r) (Icc (0 : ℝ) 1) := by
    refine continuousOn_tsum
      (fun i => (continuous_const.mul (graetzMode_continuous (q i))).continuousOn)
      hcB (fun i r hr => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB i r hr) (abs_nonneg _)
  have hAtWall : (∑' i, c i * graetzMode (q i) 1) = 0 := by
    have hZero : (fun i => c i * graetzMode (q i) 1) = fun _ => 0 := by
      funext i
      rw [graetzMode_one, hWall i, mul_zero]
    rw [hZero, tsum_zero]
  have hLimit : Tendsto (fun r => ∑' i, c i * graetzMode (q i) r) (𝓝[Ico 0 1] 1) (𝓝 0) := by
    have h := (hCont 1 (right_mem_Icc.mpr zero_le_one)).tendsto
    simp only [hAtWall] at h
    exact h.mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
  refine hLimit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hExp r hr).tsum_eq

/-- **Uniform convergence to a uniform inlet is impossible.** A field that vanishes at the wall
for every `z > 0` does not converge to a profile with `f 1 ≠ 0`, neither at `r = 1` nor uniformly
on `[0, 1]`. -/
theorem graetz_inlet_not_uniform (θ : ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (hWall : ∀ z, 0 < z → θ 1 z = 0) (hf : f 1 ≠ 0) :
    ¬ Tendsto (fun z => θ 1 z) (𝓝[>] 0) (𝓝 (f 1)) ∧
      ¬ TendstoUniformlyOn (fun z r => θ r z) f (𝓝[>] 0) (Icc 0 1) := by
  have hPoint : ¬ Tendsto (fun z => θ 1 z) (𝓝[>] 0) (𝓝 (f 1)) := by
    intro hLim
    have hZero : Tendsto (fun z => θ 1 z) (𝓝[>] 0) (𝓝 0) := by
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hWall z hz).symm
    exact hf (tendsto_nhds_unique hLim hZero)
  exact ⟨hPoint, fun hUnif =>
    hPoint (hUnif.tendsto_at (right_mem_Icc.mpr zero_le_one))⟩

end Coelestis.ChemicalEngineering
