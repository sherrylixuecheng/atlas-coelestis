import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# SF-20 · Campbell's degree of rate control: sum rule and the serial catalytic cycle

**Theory.** For a catalytic mechanism with steps `i` and forward rate constants `kᵢ`, Campbell's
degree of rate control of step `i` is `X_i = (kᵢ / r) ∂r/∂kᵢ`, the derivative being taken with
the equilibrium constant of every step held fixed (so the reverse rate constant `kᵢ/Kᵢ` moves with
`kᵢ`). Multiplying every rate constant by the same factor `t` at fixed equilibrium constants only
rescales time, so the steady turnover rate is homogeneous of degree one in `k`; Euler's relation
then gives the sum rule `Σᵢ X_i = 1`. For an irreversible serial cycle the turnover is
`r = (Σᵢ 1/kᵢ)⁻¹` and `X_i = r/kᵢ`, the fraction of the cycle time spent waiting on step `i`.

**Setting and assumptions.** A finite set of steps; the turnover is a function `r` of the
vector of forward rate constants (equilibrium constants fixed and absorbed into `r`). Explicit
hypotheses: `r` is differentiable at `k`, `r k ≠ 0`, and uniform rescaling of all rate constants
rescales the rate (`hScale : ∀ t > 0, r (t • k) = t * r k`). For the serial cycle all `kᵢ > 0`.

**Version.** The sum rule for rate constants (Campbell 2001; the transition-state free-energy form
of Stegelmann, Andreasen and Campbell 2009 is the same derivative in logarithmic variables and is
not restated). The serial cycle is the irreversible version with first-order steps.

**Proof sketch.** Differentiate `t ↦ r (t • k)` at `t = 1` in two ways: by the chain rule it is
`Dr(k) k = Σᵢ kᵢ ∂r/∂kᵢ`, and by homogeneity it is `r k`. For the serial cycle the partial
derivative of `(Σ 1/kⱼ)⁻¹` in `kᵢ` is `r² / kᵢ²`.

**Not covered.** Degrees of thermodynamic rate control for intermediates, the free-energy
(`−RT ∂ ln r/∂G_i`) formulation, reversible serial cycles, and the derivation of the steady-state
rate from a microkinetic model (it is supplied as the function `r`).

Direction 23 (surface science and catalysis). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Surface

open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Campbell's degree of rate control of step `i`: `X_i = (kᵢ / r) ∂r/∂kᵢ`, with the partial
derivative realized as the Fréchet derivative of `r` at `k` along the `i`-th coordinate. -/
noncomputable def degreeOfRateControl (r : (ι → ℝ) → ℝ) (k : ι → ℝ) (i : ι) : ℝ :=
  k i / r k * fderiv ℝ r k (Pi.single i 1)

/-- Turnover of an irreversible serial catalytic cycle, `r = (Σᵢ 1/kᵢ)⁻¹`. -/
noncomputable def serialTurnover (k : ι → ℝ) : ℝ :=
  (∑ i, (k i)⁻¹)⁻¹

/-- **Sum rule for the degree of rate control.** If the turnover rate is differentiable and
nonzero at `k`, and uniformly rescaling all rate constants by `t > 0` rescales it by `t`, then
the degrees of rate control sum to one. -/
theorem degreeOfRateControl_sum (r : (ι → ℝ) → ℝ) (k : ι → ℝ) (hDiff : DifferentiableAt ℝ r k)
    (hRate : r k ≠ 0) (hScale : ∀ t : ℝ, 0 < t → r (t • k) = t * r k) :
    ∑ i, degreeOfRateControl r k i = 1 := by
  set L := fderiv ℝ r k
  have hline : HasDerivAt (fun t : ℝ => t • k) k 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const k
  have hfd : HasFDerivAt r L ((1 : ℝ) • k) := by
    rw [one_smul]; exact hDiff.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => r (t • k)) (L k) 1 := hfd.comp_hasDerivAt 1 hline
  have h2 : HasDerivAt (fun t : ℝ => r (t • k)) (r k) 1 := by
    have h := (hasDerivAt_id (1 : ℝ)).mul_const (r k)
    simp only [id, one_mul] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds one_pos] with t ht
    exact hScale t ht
  have hEuler : L k = r k := h1.unique h2
  have hexpand : L k = ∑ i, k i * L (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single k]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (k i) : ι → ℝ) = k i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
  unfold degreeOfRateControl
  calc ∑ i, k i / r k * L (Pi.single i 1)
      = (∑ i, k i * L (Pi.single i 1)) / r k := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = 1 := by rw [← hexpand, hEuler, div_self hRate]

omit [DecidableEq ι] in
/-- The serial turnover is homogeneous of degree one in the rate constants. -/
theorem serialTurnover_smul (k : ι → ℝ) (t : ℝ) :
    serialTurnover (t • k) = t * serialTurnover k := by
  unfold serialTurnover
  simp only [Pi.smul_apply, smul_eq_mul, mul_inv]
  rw [← Finset.mul_sum, mul_inv, inv_inv]

omit [DecidableEq ι] in
/-- The serial turnover is differentiable at positive rate constants. -/
theorem serialTurnover_differentiableAt [Nonempty ι] {k : ι → ℝ} (hk : ∀ i, 0 < k i) :
    DifferentiableAt ℝ serialTurnover k := by
  have hS : 0 < ∑ i, (k i)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.2 (hk i)) Finset.univ_nonempty
  unfold serialTurnover
  refine DifferentiableAt.inv ?_ hS.ne'
  refine DifferentiableAt.fun_sum fun i _ => ?_
  exact (differentiableAt_apply i k).inv (hk i).ne'

/-- **Degree of rate control in a serial cycle.** For an irreversible serial catalytic cycle with
positive rate constants, `X_i = r / kᵢ`. -/
theorem serial_degreeOfRateControl [Nonempty ι] {k : ι → ℝ} (hk : ∀ i, 0 < k i) (i : ι) :
    degreeOfRateControl serialTurnover k i = serialTurnover k / k i := by
  have hS : 0 < ∑ j, (k j)⁻¹ :=
    Finset.sum_pos (fun j _ => inv_pos.2 (hk j)) Finset.univ_nonempty
  set e : ι → ℝ := Pi.single i 1
  have hline : HasDerivAt (fun t : ℝ => k + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add k
  have hfd : HasFDerivAt serialTurnover (fderiv ℝ serialTurnover k) (k + (0 : ℝ) • e) := by
    simpa using (serialTurnover_differentiableAt hk).hasFDerivAt
  have h1 := hfd.comp_hasDerivAt (0 : ℝ) hline
  have hinner : HasDerivAt (fun t : ℝ => ∑ j, (k j + t * e j)⁻¹)
      (∑ j, -(e j) / (k j + 0 * e j) ^ 2) 0 := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hj : HasDerivAt (fun t : ℝ => k j + t * e j) (e j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e j)).const_add (k j)
    exact hj.inv (by simpa using (hk j).ne')
  have hsum : ∑ j, -(e j) / (k j + 0 * e j) ^ 2 = -((k i) ^ 2)⁻¹ := by
    simp only [zero_mul, add_zero]
    rw [Finset.sum_eq_single i]
    · simp [e]; ring
    · intro j _ hji; simp [e, hji]
    · simp
  rw [hsum] at hinner
  have h2 : HasDerivAt (fun t : ℝ => (∑ j, (k j + t * e j)⁻¹)⁻¹)
      (-(-((k i) ^ 2)⁻¹) / (∑ j, (k j + 0 * e j)⁻¹) ^ 2) 0 :=
    hinner.inv (by simpa using hS.ne')
  have hfun : (fun t : ℝ => (∑ j, (k j + t * e j)⁻¹)⁻¹) = serialTurnover ∘ fun t => k + t • e := by
    funext t; simp [serialTurnover, Function.comp]
  rw [hfun] at h2
  have hval := h1.unique h2
  unfold degreeOfRateControl
  rw [hval]
  simp only [zero_mul, add_zero]
  unfold serialTurnover
  have hki := (hk i).ne'
  field_simp

/-- **Serial cycle: degrees of rate control are positive and sum to one.** -/
theorem serial_degreeOfRateControl_pos_sum [Nonempty ι] {k : ι → ℝ} (hk : ∀ i, 0 < k i) :
    (∀ i, 0 < degreeOfRateControl serialTurnover k i) ∧
      ∑ i, degreeOfRateControl serialTurnover k i = 1 := by
  have hS : 0 < ∑ j, (k j)⁻¹ :=
    Finset.sum_pos (fun j _ => inv_pos.2 (hk j)) Finset.univ_nonempty
  refine ⟨fun i => ?_, ?_⟩
  · rw [serial_degreeOfRateControl hk i]
    unfold serialTurnover
    exact div_pos (inv_pos.2 hS) (hk i)
  · exact degreeOfRateControl_sum serialTurnover k (serialTurnover_differentiableAt hk)
      (by unfold serialTurnover; exact (inv_pos.2 hS).ne')
      (fun t _ => serialTurnover_smul k t)

end Coelestis.Surface
