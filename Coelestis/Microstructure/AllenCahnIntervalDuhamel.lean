import PDE.Parabolic.Heat.Spectral.L2Evolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# MK-14 · Forced interval heat evolution in Fourier `L²`

Use the verified PDEAtlas Hilbert spectral heat construction on the
period-two Fourier circle. The odd real sector represents Dirichlet
interval data. For physical interval length `ell`, the heat
eigenvalues are `(k π / ell)^2` in the normalized interval
coordinate. The causal Bochner integral gives the zero-initial-data
response to a continuous force. Its mode formula, norm estimate,
continuity, and preservation of the odd real sector give the
linear input for a mild contraction.

The construction concerns the linear forced equation in `L²`.
Classical traces of the forced solution and a nonlinear fixed point
require further arguments.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal NNReal Topology Interval ComplexConjugate

namespace Coelestis.Microstructure

/-- Fourier `L²` space containing the odd extensions of interval data. -/
noncomputable abbrev AllenCahnIntervalL2 := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))

/-- Time advance of the interval heat equation, represented in the Fourier circle. -/
noncomputable def allenCahnIntervalHeat (ell t : ℝ) (f : AllenCahnIntervalL2) : AllenCahnIntervalL2 :=
  HeatEquation.spectralHeatEvolution AddCircle.fourierBasis
    (fun k : ℤ => ((k : ℝ) * Real.pi / ell) ^ 2) (fun _ => sq_nonneg _) f t.toNNReal

/-- Causal heat response to a continuous force with zero initial condition. -/
noncomputable def allenCahnIntervalDuhamel (ell : ℝ) (g : ℝ → AllenCahnIntervalL2)
    (t : ℝ) : AllenCahnIntervalL2 :=
  ∫ s in 0..t, allenCahnIntervalHeat ell (t - s) (g s)

/-- Fourier coordinates of an interval state in its period-two representation. -/
noncomputable def allenCahnIntervalFourier (v : AllenCahnIntervalL2) (k : ℤ) : ℂ :=
  AddCircle.fourierBasis.repr v k

private theorem interval_heat_mode (ell t : ℝ) (f : AllenCahnIntervalL2) (k : ℤ) :
    allenCahnIntervalFourier (allenCahnIntervalHeat ell t f) k =
      (Real.exp (-((k : ℝ) * Real.pi / ell) ^ 2 * (t.toNNReal : ℝ)) : ℂ) *
        allenCahnIntervalFourier f k :=
  HeatEquation.spectralHeatEvolution_repr _ _ _ _ _ _

private theorem interval_heat_norm_le (ell t : ℝ) (f : AllenCahnIntervalL2) :
    ‖allenCahnIntervalHeat ell t f‖ ≤ ‖f‖ :=
  HeatEquation.norm_spectralHeatEvolution_le _ _ _ _ _

private theorem interval_heat_map_sub (ell t : ℝ) (f g : AllenCahnIntervalL2) :
    allenCahnIntervalHeat ell t (f - g) =
      allenCahnIntervalHeat ell t f - allenCahnIntervalHeat ell t g := by
  apply AddCircle.fourierBasis.repr.injective
  ext k
  change allenCahnIntervalFourier (allenCahnIntervalHeat ell t (f - g)) k =
    allenCahnIntervalFourier (allenCahnIntervalHeat ell t f - allenCahnIntervalHeat ell t g) k
  have hSub (u v : AllenCahnIntervalL2) :
      allenCahnIntervalFourier (u - v) k =
        allenCahnIntervalFourier u k - allenCahnIntervalFourier v k := by
    simp [allenCahnIntervalFourier, map_sub]
  rw [interval_heat_mode, hSub, hSub, interval_heat_mode, interval_heat_mode, mul_sub]

set_option maxHeartbeats 1000000 in
private theorem interval_heat_continuous (ell : ℝ) :
    Continuous (fun p : ℝ × AllenCahnIntervalL2 => allenCahnIntervalHeat ell p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hFixed : Continuous (fun t : ℝ => allenCahnIntervalHeat ell t p.2) :=
    (HeatEquation.continuous_spectralHeatEvolution AddCircle.fourierBasis
      (fun k : ℤ => ((k : ℝ) * Real.pi / ell) ^ 2) (fun _ => sq_nonneg _) p.2).comp
      continuous_real_toNNReal
  have hConst (v : AllenCahnIntervalL2) :
      Tendsto (fun _ : ℝ × AllenCahnIntervalL2 => v) (𝓝 p) (𝓝 v) := tendsto_const_nhds
  have hFirst : Filter.Tendsto (fun q : ℝ × AllenCahnIntervalL2 => ‖q.2 - p.2‖)
      (𝓝 p) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((continuous_snd.tendsto p).sub (hConst p.2)).norm
  have hSecond : Filter.Tendsto
      (fun q : ℝ × AllenCahnIntervalL2 =>
        ‖allenCahnIntervalHeat ell q.1 p.2 - allenCahnIntervalHeat ell p.1 p.2‖)
      (𝓝 p) (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, norm_zero] using
      (((hFixed.comp continuous_fst).tendsto p).sub (hConst (allenCahnIntervalHeat ell p.1 p.2))).norm
  have hBound (q : ℝ × AllenCahnIntervalL2) :
      ‖allenCahnIntervalHeat ell q.1 q.2 - allenCahnIntervalHeat ell p.1 p.2‖ ≤
        ‖q.2 - p.2‖ + ‖allenCahnIntervalHeat ell q.1 p.2 - allenCahnIntervalHeat ell p.1 p.2‖ := calc
      _ = ‖(allenCahnIntervalHeat ell q.1 q.2 - allenCahnIntervalHeat ell q.1 p.2) +
          (allenCahnIntervalHeat ell q.1 p.2 - allenCahnIntervalHeat ell p.1 p.2)‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ ‖allenCahnIntervalHeat ell q.1 q.2 - allenCahnIntervalHeat ell q.1 p.2‖ +
          ‖allenCahnIntervalHeat ell q.1 p.2 - allenCahnIntervalHeat ell p.1 p.2‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [← interval_heat_map_sub]
        exact add_le_add (interval_heat_norm_le _ _ _) le_rfl
  exact squeeze_zero (fun _ => norm_nonneg _) hBound (by simpa only [add_zero] using hFirst.add hSecond)

private theorem causal_history_continuous {E : Type*} [TopologicalSpace E]
    (S : ℝ → E → E) (hS : Continuous (fun p : ℝ × E => S p.1 p.2))
    (t : ℝ) (g : ℝ → E) (hg : Continuous g) :
    Continuous (fun s : ℝ => S (t - s) (g s)) := by
  have hArg : Continuous (fun s : ℝ => (t - s, g s)) :=
    (continuous_const.sub continuous_id).prodMk hg
  exact hS.comp hArg

private theorem interval_heat_history_continuous (ell t : ℝ) (g : ℝ → AllenCahnIntervalL2)
    (hg : Continuous g) :
    Continuous (fun s : ℝ => allenCahnIntervalHeat ell (t - s) (g s)) :=
  causal_history_continuous (allenCahnIntervalHeat ell) (interval_heat_continuous ell) t g hg

set_option maxHeartbeats 800000 in
private theorem causal_convolution_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (S : ℝ → E → E)
    (hS : Continuous (fun p : ℝ × E => S p.1 p.2)) (hNorm : ∀ t x, ‖S t x‖ ≤ ‖x‖)
    (T : ℝ) (g : ℝ → E) (hg : Continuous g) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, S (t - s) (g s)) (Icc 0 T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hg.continuousOn
  let F := fun (t : Icc (0 : ℝ) T) (r : ℝ) =>
    S ((t : ℝ) - (t : ℝ) * r) (g ((t : ℝ) * r))
  have hTime : Continuous (fun p : Icc (0 : ℝ) T × ℝ => (p.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  have hMul : Continuous (fun p : Icc (0 : ℝ) T × ℝ => (p.1 : ℝ) * p.2) :=
    hTime.mul continuous_snd
  have hArgument : Continuous (fun p : Icc (0 : ℝ) T × ℝ =>
      ((p.1 : ℝ) - (p.1 : ℝ) * p.2, g ((p.1 : ℝ) * p.2))) :=
    (hTime.sub hMul).prodMk (hg.comp hMul)
  have hJoint : Continuous (fun p : Icc (0 : ℝ) T × ℝ => F p.1 p.2) :=
    hS.comp hArgument
  have hIntegral : Continuous (fun t => ∫ r in (0 : ℝ)..1, F t r) := by
    apply intervalIntegral.continuous_of_dominated_interval (F := F) (μ := volume) (bound := fun _ => C)
    · intro t
      have hArg : Continuous (fun r : ℝ => (t, r)) := continuous_const.prodMk continuous_id
      have hSlice : Continuous (F t) := hJoint.comp hArg
      exact hSlice.aestronglyMeasurable
    · intro t
      filter_upwards with r hr
      rw [uIoc_of_le zero_le_one] at hr
      exact (hNorm _ _).trans (hC _ ⟨mul_nonneg t.property.1 hr.1.le,
        (mul_le_of_le_one_right t.property.1 hr.2).trans t.property.2⟩)
    · exact intervalIntegrable_const
    · filter_upwards with r _
      have hArg : Continuous (fun t : Icc (0 : ℝ) T => (t, r)) := continuous_id.prodMk continuous_const
      exact hJoint.comp hArg
  apply continuousOn_iff_continuous_restrict.mpr
  have hEq (t : Icc (0 : ℝ) T) :
      (∫ s in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - s) (g s)) = (t : ℝ) • (∫ r in (0 : ℝ)..1, F t r) := by
    simpa only [F, mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left
        (f := fun s : ℝ => S ((t : ℝ) - s) (g s))
        (a := 0) (b := 1) (t : ℝ)).symm
  change Continuous (fun t : Icc (0 : ℝ) T => ∫ s in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - s) (g s))
  rw [show (fun t : Icc (0 : ℝ) T => ∫ s in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - s) (g s)) =
    (fun t : Icc (0 : ℝ) T => (t : ℝ) • (∫ r in (0 : ℝ)..1, F t r)) from funext hEq]
  exact continuous_subtypeVal.smul hIntegral

set_option maxHeartbeats 1000000 in
/-- The forced heat trajectory is continuous on each nonnegative closed
time interval and has zero initial value. -/
theorem allenCahn_interval_duhamel_continuous (ell T : ℝ) (g : ℝ → AllenCahnIntervalL2)
    (hg : Continuous g) :
    ContinuousOn (allenCahnIntervalDuhamel ell g) (Icc 0 T) ∧
      allenCahnIntervalDuhamel ell g 0 = 0 := by
  exact ⟨causal_convolution_continuousOn (allenCahnIntervalHeat ell)
    (interval_heat_continuous ell) (interval_heat_norm_le ell) T g hg,
    by simp [allenCahnIntervalDuhamel]⟩

/-- At time `t` the force-to-state map has norm at most `t` for the
supremum norm of the forcing history. -/
theorem allenCahn_interval_duhamel_sub_le (ell t C : ℝ) (ht : 0 ≤ t)
    (g h : ℝ → AllenCahnIntervalL2) (hg : Continuous g) (hh : Continuous h)
    (hBound : ∀ s ∈ Icc 0 t, ‖g s - h s‖ ≤ C) :
    ‖allenCahnIntervalDuhamel ell g t - allenCahnIntervalDuhamel ell h t‖ ≤ C * t := by
  rw [allenCahnIntervalDuhamel, allenCahnIntervalDuhamel, ← intervalIntegral.integral_sub
    ((interval_heat_history_continuous ell t g hg).intervalIntegrable 0 t)
    ((interval_heat_history_continuous ell t h hh).intervalIntegrable 0 t)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => allenCahnIntervalHeat ell (t - s) (g s) - allenCahnIntervalHeat ell (t - s) (h s))
    (a := 0) (b := t) (C := C) (fun s hs => by
      rw [uIoc_of_le ht] at hs
      rw [← interval_heat_map_sub]
      exact (interval_heat_norm_le _ _ _).trans (hBound s ⟨hs.1.le, hs.2⟩))
  simpa only [sub_zero, abs_of_nonneg ht] using h

set_option maxHeartbeats 1000000 in
/-- Each Fourier coordinate of the response is the scalar causal
integral with its own heat damping factor. -/
theorem allenCahn_interval_duhamel_mode (ell t : ℝ) (ht : 0 ≤ t)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g) (k : ℤ) :
    allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k =
      ∫ s in 0..t, (Real.exp (-((k : ℝ) * Real.pi / ell) ^ 2 * (t - s)) : ℂ) *
        allenCahnIntervalFourier (g s) k := by
  let c : AllenCahnIntervalL2 →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k).comp
      AddCircle.fourierBasis.repr.toLinearIsometry.toContinuousLinearMap
  change c (∫ s in (0 : ℝ)..t, allenCahnIntervalHeat ell (t - s) (g s)) = _
  rw [← c.intervalIntegral_comp_comm ((interval_heat_history_continuous ell t g hg).intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  change allenCahnIntervalFourier (allenCahnIntervalHeat ell (t - s) (g s)) k = _
  rw [interval_heat_mode, Real.coe_toNNReal _ (sub_nonneg.mpr hs.2)]

set_option maxHeartbeats 1000000 in
/-- The forced response preserves the antisymmetric imaginary Fourier
coordinates of real sine data. -/
theorem allenCahn_interval_duhamel_odd_real (ell t : ℝ) (ht : 0 ≤ t)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g)
    (hOdd : ∀ s ∈ Icc 0 t, ∀ k,
      allenCahnIntervalFourier (g s) (-k) = -allenCahnIntervalFourier (g s) k)
    (hReal : ∀ s ∈ Icc 0 t, ∀ k,
      conj (allenCahnIntervalFourier (g s) k) = -allenCahnIntervalFourier (g s) k) :
    ∀ k, allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) (-k) =
        -allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k ∧
      conj (allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k) =
        -allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k := by
  intro k
  rw [allenCahn_interval_duhamel_mode ell t ht g hg (-k), allenCahn_interval_duhamel_mode ell t ht g hg k]
  constructor
  · rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [uIcc_of_le ht] at hs
    have hEigen : (((-k : ℤ) : ℝ) * Real.pi / ell) ^ 2 = ((k : ℝ) * Real.pi / ell) ^ 2 := by
      push_cast
      ring
    rw [hOdd s hs k, hEigen, mul_neg]
  · rw [← intervalIntegral.intervalIntegral_conj, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [uIcc_of_le ht] at hs
    rw [map_mul, Complex.conj_ofReal, hReal s hs k, mul_neg]

end Coelestis.Microstructure
