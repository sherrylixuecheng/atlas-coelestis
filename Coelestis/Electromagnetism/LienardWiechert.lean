import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# EL-14 · Liénard–Wiechert potentials of a moving point charge

The charge follows a trajectory `z : ℝ → EuclideanSpace ℝ (Fin 3)` with a global Lipschitz
bound strictly below the vacuum light speed `c > 0`. The observation event `(x,t)` is
off the worldline, and the velocity is the derivative of `z` at the emission time.

The retarded time is the unique fixed point of `s ↦ t - ‖x - z s‖ / c`. The derivative
of the arrival time at that root is the positive factor `1 - (x - z s) · v / (c R)`,
where `R = ‖x - z s‖`. The vacuum retarded Green-function representation in Lorenz
gauge with no added homogeneous wave is the starting point. After the spatial point-source
integration its remaining time delta is interpreted by the simple-root pullback rule,
represented here by a reciprocal-Jacobian-weighted Dirac measure. Integration against
this measure gives the scalar and vector potentials in SI units, using
`μ₀ = 1 / (ε₀ c²)`. The wave equations and the Lorenz gauge condition are not derived here.
-/

namespace Coelestis.Electromagnetism

open MeasureTheory
open scoped NNReal InnerProductSpace

set_option autoImplicit false

/-- Arrival time at `x` of a light signal emitted by the charge at time `s`. -/
noncomputable def lwArrivalTime (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (c s : ℝ) : ℝ :=
  s + ‖x - z s‖ / c

/-- The simple-root pullback of the arrival-time delta. The caller supplies its unique
source-time root `s`; the absolute derivative gives the positive measure weight. -/
noncomputable def lwEmissionMeasure (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (c s : ℝ) : Measure ℝ :=
  ENNReal.ofReal |deriv (lwArrivalTime z x c) s|⁻¹ • Measure.dirac s

/-- Scalar retarded potential from the point-source Green-function representation in Lorenz gauge. -/
noncomputable def lwRetardedScalar (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (c ε₀ q s : ℝ) : ℝ :=
  (q / (4 * Real.pi * ε₀)) *
    ∫ u, ‖x - z u‖⁻¹ ∂lwEmissionMeasure z x c s

/-- Vector retarded potential from the same representation, with vacuum `μ₀ = 1 / (ε₀ c²)`. -/
noncomputable def lwRetardedVector (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (c ε₀ q s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (q / (4 * Real.pi * ε₀ * c ^ 2)) •
    ∫ u, ‖x - z u‖⁻¹ • deriv z u ∂lwEmissionMeasure z x c s

/-- The past light cone of an off-worldline event meets the uniformly subluminal trajectory
at exactly one source time, which is strictly before the observation time. -/
theorem lw_retarded_time_exists_unique
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c : ℝ} {k : ℝ≥0} (t : ℝ)
    (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z) (hx : x ≠ z t) :
    ∃ s, lwArrivalTime z x c s = t ∧ s < t ∧
      ∀ u, lwArrivalTime z x c u = t → u = s := by
  let emit : ℝ → ℝ := fun u => t - ‖x - z u‖ / c
  have hcontract : ContractingWith (k / ⟨c, hc.le⟩) emit := by
    constructor
    · exact (show ((k / ⟨c, hc.le⟩ : ℝ≥0) : ℝ) < (1 : ℝ) by
        change (k : ℝ) / c < 1
        rw [div_lt_one hc]
        exact hk)
    · apply LipschitzWith.of_dist_le_mul
      intro u w
      have hLip := hz.dist_le_mul u w
      have hdist : |‖x - z w‖ - ‖x - z u‖| ≤ dist (z u) (z w) := by
        have h := abs_norm_sub_norm_le (x - z w) (x - z u)
        rwa [show x - z w - (x - z u) = z u - z w by abel, ← dist_eq_norm] at h
      calc
        dist (emit u) (emit w) = |‖x - z w‖ - ‖x - z u‖| / c := by
          simp only [emit, Real.dist_eq]
          rw [show t - ‖x - z u‖ / c - (t - ‖x - z w‖ / c) =
              (‖x - z w‖ - ‖x - z u‖) / c by ring, abs_div, abs_of_pos hc]
        _ ≤ ((k : ℝ) * dist u w) / c :=
          div_le_div_of_nonneg_right (hdist.trans hLip) hc.le
        _ = ((k / ⟨c, hc.le⟩ : ℝ≥0) : ℝ) * dist u w := by
          change (k : ℝ) * dist u w / c = ((k : ℝ) / c) * dist u w
          ring
  let s := hcontract.fixedPoint emit
  have hfixed : emit s = s := hcontract.fixedPoint_isFixedPt
  have hroot : lwArrivalTime z x c s = t := by
    dsimp [lwArrivalTime]
    dsimp [emit] at hfixed
    linarith
  have hR : 0 < ‖x - z s‖ := by
    by_contra! h
    have hzero : x = z s := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
    have hst : s = t := by simpa [lwArrivalTime, hzero] using hroot
    exact hx (hst ▸ hzero)
  refine ⟨s, hroot, ?_, ?_⟩
  · have := div_pos hR hc
    unfold lwArrivalTime at hroot
    linarith
  · intro u hu
    apply hcontract.fixedPoint_unique
    change t - ‖x - z u‖ / c = u
    unfold lwArrivalTime at hu
    linarith

/-- The arrival-time Jacobian is the positive Liénard–Wiechert factor. -/
theorem lw_arrival_time_derivative
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c s : ℝ} {k : ℝ≥0}
    (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : DifferentiableAt ℝ z s) (hx : x ≠ z s) :
    HasDerivAt (lwArrivalTime z x c)
        (1 - ⟪x - z s, deriv z s⟫_ℝ / (c * ‖x - z s‖)) s ∧
      0 < 1 - ⟪x - z s, deriv z s⟫_ℝ / (c * ‖x - z s‖) := by
  have hR : 0 < ‖x - z s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hdisp : HasDerivAt (fun u => x - z u) (-deriv z s) s := HasDerivAt.const_sub x hd.hasDerivAt
  have hsq := hdisp.norm_sq.sqrt (pow_ne_zero 2 hR.ne')
  simp only [Real.sqrt_sq (norm_nonneg _), inner_neg_right] at hsq
  have hnorm : HasDerivAt (fun u => ‖x - z u‖)
      (-⟪x - z s, deriv z s⟫_ℝ / ‖x - z s‖) s := by
    convert hsq using 1
    field_simp
  constructor
  · unfold lwArrivalTime
    convert HasDerivAt.add (hasDerivAt_id' s) (HasDerivAt.div_const hnorm c) using 1
    ring
  · have hspeed : ‖deriv z s‖ ≤ k := norm_deriv_le_of_lipschitz hz
    have hinner := real_inner_le_norm (x - z s) (deriv z s)
    have hlt : ⟪x - z s, deriv z s⟫_ℝ < c * ‖x - z s‖ := by
      calc
        _ ≤ ‖x - z s‖ * ‖deriv z s‖ := hinner
        _ < ‖x - z s‖ * c := mul_lt_mul_of_pos_left (hspeed.trans_lt hk) hR
        _ = _ := mul_comm _ _
    exact sub_pos.mpr ((div_lt_one (mul_pos hc hR)).mpr hlt)

/-- Evaluating the retarded Green-function representation yields the Liénard–Wiechert
scalar and vector potentials at the off-worldline observation event. -/
theorem lienard_wiechert_potentials
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c ε₀ t s : ℝ} {k : ℝ≥0} (q : ℝ)
    (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : DifferentiableAt ℝ z s) (hx : x ≠ z t) (hs : lwArrivalTime z x c s = t) :
    lwRetardedScalar z x c ε₀ q s =
        q / (4 * Real.pi * ε₀ * (‖x - z s‖ - ⟪x - z s, deriv z s⟫_ℝ / c)) ∧
      lwRetardedVector z x c ε₀ q s =
        (lwRetardedScalar z x c ε₀ q s / c ^ 2) • deriv z s := by
  have hxs : x ≠ z s := by
    intro h
    have hst : s = t := by simpa [lwArrivalTime, h] using hs
    exact hx (hst ▸ h)
  have hR : ‖x - z s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxs)
  let κ := 1 - ⟪x - z s, deriv z s⟫_ℝ / (c * ‖x - z s‖)
  obtain ⟨hderiv, hκ⟩ := lw_arrival_time_derivative z x hc hk hz hd hxs
  change HasDerivAt (lwArrivalTime z x c) κ s at hderiv
  change 0 < κ at hκ
  have hmeasure : lwEmissionMeasure z x c s = ENNReal.ofReal κ⁻¹ • Measure.dirac s := by
    simp [lwEmissionMeasure, hderiv.deriv, abs_of_pos hκ]
  have hdenom : ‖x - z s‖ - ⟪x - z s, deriv z s⟫_ℝ / c = ‖x - z s‖ * κ := by
    dsimp [κ]
    field_simp
  constructor
  · rw [hdenom]
    simp [lwRetardedScalar, hmeasure, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hκ.le), smul_eq_mul]
    field_simp [hε₀.ne', Real.pi_ne_zero]
  · simp [lwRetardedVector, lwRetardedScalar, hmeasure, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hκ.le), smul_eq_mul, smul_smul]
    congr 1
    ring

end Coelestis.Electromagnetism
