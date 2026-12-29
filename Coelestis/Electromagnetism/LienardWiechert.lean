import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique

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


-- ==== appended: R-LEDGER-C (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ### The time-delta pullback in the distributional sense

The model `lwEmissionMeasure` above takes the simple-root rule for `δ(t − s − R(s)/c)` as given.
Here it is derived. The retarded Green representation of the potentials of a point charge,
with its spatial delta integrated (Dirac measure at `z s`) and the time delta
`δ(t − s − ‖x − y‖/c)` tested against an observation-time test function `ψ`, is the pairing
`ψ ↦ ∫ ds ∫ dδ_{z s}(y) ψ(s + ‖x − y‖/c) q/(4π ε₀ ‖x − y‖)`. For an observer `x` that is never on
the worldline, this pairing equals `∫ ψ(t) Φ(x, t) dt` with the Liénard–Wiechert function
`Φ(x, t) = q / (4π ε₀ (R − (x − z(s)) · v(s)/c))` at the retarded time `s = s(t)`, and the same for
the vector potential. So the potentials are the Liénard–Wiechert functions as distributions in `t`;
the proof is the one-dimensional change of variables `t = s + R(s)/c`, whose Jacobian is the
Liénard–Wiechert factor. Version: everywhere-differentiable trajectory with global Lipschitz bound
`k < c`, observer off the whole worldline, Lorenz gauge with no incoming wave, test functions in
the observation time only (at fixed `x`). -/

/-- The retarded time at `(x, t)`: the inverse of the arrival-time map `s ↦ s + ‖x − z s‖/c`. -/
noncomputable def lwRetardedTime (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (c t : ℝ) : ℝ :=
  Function.invFun (lwArrivalTime z x c) t

/-- The retarded Green representation of the scalar potential at `x`, tested against the
observation-time test function `ψ`: the charge density `q δ³(y − z s)` is integrated against the
retarded kernel `δ(t − s − ‖x − y‖/c) / (4π ε₀ ‖x − y‖)` and against `ψ(t)`. -/
noncomputable def lwScalarPairing (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (c ε₀ q : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  ∫ s, ∫ y, ψ (s + ‖x - y‖ / c) * (q / (4 * Real.pi * ε₀) * ‖x - y‖⁻¹) ∂Measure.dirac (z s)

/-- The same representation of the vector potential, with current density `q ż(s) δ³(y − z s)`
and vacuum `μ₀ = 1 / (ε₀ c²)`. -/
noncomputable def lwVectorPairing (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (c ε₀ q : ℝ) (ψ : ℝ → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ∫ s, ∫ y, ψ (s + ‖x - y‖ / c) •
    ((q / (4 * Real.pi * ε₀ * c ^ 2) * ‖x - y‖⁻¹) • deriv z s) ∂Measure.dirac (z s)

/-- The Liénard–Wiechert scalar potential at `x` as a function of the observation time. -/
noncomputable def lwScalarField (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (c ε₀ q t : ℝ) : ℝ :=
  q / (4 * Real.pi * ε₀ * (‖x - z (lwRetardedTime z x c t)‖ -
    ⟪x - z (lwRetardedTime z x c t), deriv z (lwRetardedTime z x c t)⟫_ℝ / c))

/-- The Liénard–Wiechert vector potential at `x` as a function of the observation time. -/
noncomputable def lwVectorField (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (c ε₀ q t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (lwScalarField z x c ε₀ q t / c ^ 2) • deriv z (lwRetardedTime z x c t)

/-- Proof auxiliary: the arrival-time map is a bijection of `ℝ` with the positive
Liénard–Wiechert derivative. -/
theorem lw_arrival_bijective (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c : ℝ} {k : ℝ≥0} (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hx : ∀ s, x ≠ z s) :
    Function.Injective (lwArrivalTime z x c) ∧ Function.Surjective (lwArrivalTime z x c) := by
  constructor
  · intro u w huw
    obtain ⟨s, -, -, huniq⟩ := lw_retarded_time_exists_unique z x (lwArrivalTime z x c w)
      hc hk hz (hx _)
    rw [huniq u huw, huniq w rfl]
  · intro t
    obtain ⟨s, hs, -, -⟩ := lw_retarded_time_exists_unique z x t hc hk hz (hx t)
    exact ⟨s, hs⟩

theorem lwRetardedTime_arrival (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c : ℝ} {k : ℝ≥0} (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hx : ∀ s, x ≠ z s) (s : ℝ) : lwRetardedTime z x c (lwArrivalTime z x c s) = s :=
  Function.leftInverse_invFun (lw_arrival_bijective z x hc hk hz hx).1 s

/-- **Distributional Liénard–Wiechert scalar potential.** For a differentiable trajectory with
Lipschitz bound `k < c` and an observer never on the worldline, the retarded Green representation
tested against any `ψ` is `∫ ψ(t) Φ_LW(x, t) dt`. -/
theorem lw_scalar_pairing_eq (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c ε₀ : ℝ} {k : ℝ≥0} (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hd : Differentiable ℝ z) (hx : ∀ s, x ≠ z s) (ψ : ℝ → ℝ) :
    lwScalarPairing z x c ε₀ q ψ = ∫ t, ψ t * lwScalarField z x c ε₀ q t := by
  obtain ⟨hinj, hsurj⟩ := lw_arrival_bijective z x hc hk hz hx
  have hcov := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun s _ => (lw_arrival_time_derivative z x hc hk hz (hd s) (hx s)).1.hasDerivWithinAt)
    hinj.injOn (fun t => ψ t * lwScalarField z x c ε₀ q t)
  simp only [Set.image_univ, hsurj.range_eq, Measure.restrict_univ] at hcov
  rw [hcov, lwScalarPairing]
  congr 1
  funext s
  have hκ := (lw_arrival_time_derivative z x hc hk hz (hd s) (hx s)).2
  have hR : ‖x - z s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx s))
  have hRpos : 0 < ‖x - z s‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hR)
  have hlt : ⟪x - z s, deriv z s⟫_ℝ < c * ‖x - z s‖ :=
    (div_lt_one (mul_pos hc hRpos)).1 (by linarith)
  have hne : ‖x - z s‖ * c - ⟪x - z s, deriv z s⟫_ℝ ≠ 0 := by
    have : 0 < ‖x - z s‖ * c - ⟪x - z s, deriv z s⟫_ℝ := by linarith [mul_comm c ‖x - z s‖]
    exact this.ne'
  rw [integral_dirac]
  simp only [lwScalarField]
  rw [lwRetardedTime_arrival z x hc hk hz hx s, smul_eq_mul, abs_of_pos hκ]
  have hdenom : ‖x - z s‖ - ⟪x - z s, deriv z s⟫_ℝ / c =
      ‖x - z s‖ * (1 - ⟪x - z s, deriv z s⟫_ℝ / (c * ‖x - z s‖)) := by
    field_simp
  rw [hdenom, lwArrivalTime]
  field_simp [hε₀.ne', Real.pi_ne_zero, hκ.ne', hne]

/-- **Distributional Liénard–Wiechert vector potential**, under the same hypotheses. -/
theorem lw_vector_pairing_eq (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c ε₀ : ℝ} {k : ℝ≥0} (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hd : Differentiable ℝ z) (hx : ∀ s, x ≠ z s) (ψ : ℝ → ℝ) :
    lwVectorPairing z x c ε₀ q ψ = ∫ t, ψ t • lwVectorField z x c ε₀ q t := by
  obtain ⟨hinj, hsurj⟩ := lw_arrival_bijective z x hc hk hz hx
  have hcov := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun s _ => (lw_arrival_time_derivative z x hc hk hz (hd s) (hx s)).1.hasDerivWithinAt)
    hinj.injOn (fun t => ψ t • lwVectorField z x c ε₀ q t)
  simp only [Set.image_univ, hsurj.range_eq, Measure.restrict_univ] at hcov
  rw [hcov, lwVectorPairing]
  congr 1
  funext s
  have hκ := (lw_arrival_time_derivative z x hc hk hz (hd s) (hx s)).2
  have hR : ‖x - z s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx s))
  have hRpos : 0 < ‖x - z s‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hR)
  have hlt : ⟪x - z s, deriv z s⟫_ℝ < c * ‖x - z s‖ :=
    (div_lt_one (mul_pos hc hRpos)).1 (by linarith)
  have hne : ‖x - z s‖ * c - ⟪x - z s, deriv z s⟫_ℝ ≠ 0 := by
    have : 0 < ‖x - z s‖ * c - ⟪x - z s, deriv z s⟫_ℝ := by linarith [mul_comm c ‖x - z s‖]
    exact this.ne'
  rw [integral_dirac]
  simp only [lwVectorField, lwScalarField]
  rw [lwRetardedTime_arrival z x hc hk hz hx s, abs_of_pos hκ, smul_smul, smul_smul, smul_smul]
  congr 1
  have hdenom : ‖x - z s‖ - ⟪x - z s, deriv z s⟫_ℝ / c =
      ‖x - z s‖ * (1 - ⟪x - z s, deriv z s⟫_ℝ / (c * ‖x - z s‖)) := by
    field_simp
  rw [hdenom, lwArrivalTime]
  field_simp [hε₀.ne', Real.pi_ne_zero, hκ.ne', hc.ne', hne]

/-- The Liénard–Wiechert functions agree with the reciprocal-Jacobian model `lwRetardedScalar`,
`lwRetardedVector` of EL-14.3 evaluated at the retarded time. -/
theorem lwField_eq_retarded (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c ε₀ : ℝ} {k : ℝ≥0} (q t : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hd : Differentiable ℝ z) (hx : ∀ s, x ≠ z s) :
    lwScalarField z x c ε₀ q t = lwRetardedScalar z x c ε₀ q (lwRetardedTime z x c t) ∧
      lwVectorField z x c ε₀ q t = lwRetardedVector z x c ε₀ q (lwRetardedTime z x c t) := by
  obtain ⟨-, hsurj⟩ := lw_arrival_bijective z x hc hk hz hx
  obtain ⟨u, hu⟩ := hsurj t
  have hsu : lwRetardedTime z x c t = u := by
    rw [← hu]; exact lwRetardedTime_arrival z x hc hk hz hx u
  obtain ⟨h1, h2⟩ := lienard_wiechert_potentials z x (ε₀ := ε₀) q hc hε₀ hk hz (hd u) (hx t) hu
  simp only [lwScalarField, lwVectorField, hsu]
  exact ⟨h1.symm, by rw [h2, h1]⟩

-- ==== appended: R-EL14 (Claude Opus 5.5 medium, 2026-12-26) ====

/-! ### The retarded time as a function of the observation event

For a trajectory with Lipschitz bound `k < c`, the arrival-time map `s ↦ s + ‖x − z s‖/c` is
strictly increasing and onto for every `x` (on or off the worldline), so the retarded time
`t_r(x, t)` is defined everywhere and satisfies `t_r + ‖x − z t_r‖/c = t`. It obeys
`(1 − k/c) |t_r(x,t) − t_r(x',t')| ≤ |t − t'| + ‖x − x'‖/c`, hence is continuous. Where `z` is
differentiable at `t_r` and `x ≠ z t_r`, it is differentiable in `(x, t)` with
`∂t_r/∂t = 1/κ` and `∇ₓ t_r = −(x − z t_r)/(c R κ)`, where `R = ‖x − z t_r‖` and
`κ = 1 − (x − z t_r)·ż(t_r)/(c R)` is the Liénard–Wiechert factor. These are the derivatives
used to differentiate the Liénard–Wiechert potentials into fields. -/

/-- The arrival time increases at least at the rate `1 − k/c`. -/
theorem lwArrivalTime_sub_ge (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c : ℝ} {k : ℝ≥0} (hc : 0 < c) (hz : LipschitzWith k z) {u w : ℝ} (huw : u ≤ w) :
    (1 - (k : ℝ) / c) * (w - u) ≤ lwArrivalTime z x c w - lwArrivalTime z x c u := by
  have hL := hz.dist_le_mul w u
  rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 huw)] at hL
  have h := abs_norm_sub_norm_le (x - z u) (x - z w)
  rw [show x - z u - (x - z w) = z w - z u by abel] at h
  have hA : ‖x - z u‖ - ‖x - z w‖ ≤ k * (w - u) := ((abs_le.1 h).2).trans hL
  have key : -((k : ℝ) * (w - u)) / c ≤ (‖x - z w‖ - ‖x - z u‖) / c :=
    div_le_div_of_nonneg_right (by linarith) hc.le
  rw [sub_div] at key
  unfold lwArrivalTime
  rw [show (1 - (k : ℝ) / c) * (w - u) = (w - u) + -((k : ℝ) * (w - u)) / c by ring]
  linarith

/-- For a Lipschitz bound below `c` the arrival-time map is strictly increasing. -/
theorem lwArrivalTime_strictMono (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c : ℝ} {k : ℝ≥0} (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z) :
    StrictMono (lwArrivalTime z x c) := fun u w huw => by
  have h := lwArrivalTime_sub_ge z x hc hz huw.le
  have hpos : 0 < (1 - (k : ℝ) / c) * (w - u) :=
    mul_pos (by rw [sub_pos, div_lt_one hc]; exact hk) (sub_pos.2 huw)
  linarith

/-- For a Lipschitz bound below `c` every observation time has an emission time, for every `x`. -/
theorem lwArrivalTime_surjective (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) {c : ℝ} {k : ℝ≥0} (hc : 0 < c) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) : Function.Surjective (lwArrivalTime z x c) := by
  intro t
  by_cases hx : x = z t
  · exact ⟨t, by simp [lwArrivalTime, hx]⟩
  · obtain ⟨s, hs, -⟩ := lw_retarded_time_exists_unique z x t hc hk hz hx
    exact ⟨s, hs⟩

/-- The retarded time solves the light-cone equation `t_r + ‖x − z t_r‖/c = t` at every event. -/
theorem lwArrivalTime_lwRetardedTime (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) {c : ℝ} {k : ℝ≥0} (hc : 0 < c) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (t : ℝ) :
    lwArrivalTime z x c (lwRetardedTime z x c t) = t :=
  Function.invFun_eq (lwArrivalTime_surjective z x hc hk hz t)

/-- The retarded time of the arrival event of a signal emitted at `s` is `s`, for every `x`. -/
theorem lwRetardedTime_lwArrivalTime (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) {c : ℝ} {k : ℝ≥0} (hc : 0 < c) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (s : ℝ) :
    lwRetardedTime z x c (lwArrivalTime z x c s) = s :=
  Function.leftInverse_invFun (lwArrivalTime_strictMono z x hc hk hz).injective s

/-- **Lipschitz dependence of the retarded time on the event.**
`(1 − k/c) |t_r(x,t) − t_r(x',t')| ≤ |t − t'| + ‖x − x'‖/c`. -/
theorem lwRetardedTime_dist_le (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c : ℝ} {k : ℝ≥0}
    (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (x x' : EuclideanSpace ℝ (Fin 3)) (t t' : ℝ) :
    (1 - (k : ℝ) / c) * |lwRetardedTime z x c t - lwRetardedTime z x' c t'| ≤
      |t - t'| + ‖x - x'‖ / c := by
  set s := lwRetardedTime z x c t
  set s' := lwRetardedTime z x' c t'
  have hs : lwArrivalTime z x c s = t := lwArrivalTime_lwRetardedTime z x hc hk hz t
  have hs' : lwArrivalTime z x' c s' = t' := lwArrivalTime_lwRetardedTime z x' hc hk hz t'
  have hmove : |lwArrivalTime z x c s' - lwArrivalTime z x' c s'| ≤ ‖x - x'‖ / c := by
    unfold lwArrivalTime
    rw [show s' + ‖x - z s'‖ / c - (s' + ‖x' - z s'‖ / c) = (‖x - z s'‖ - ‖x' - z s'‖) / c by
      ring, abs_div, abs_of_pos hc]
    apply div_le_div_of_nonneg_right _ hc.le
    have := abs_norm_sub_norm_le (x - z s') (x' - z s')
    rwa [show x - z s' - (x' - z s') = x - x' by abel] at this
  have hmono : (1 - (k : ℝ) / c) * |s - s'| ≤
      |lwArrivalTime z x c s - lwArrivalTime z x c s'| := by
    rcases le_total s' s with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact (lwArrivalTime_sub_ge z x hc hz h).trans (le_abs_self _)
    · rw [abs_sub_comm s s', abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm]
      exact (lwArrivalTime_sub_ge z x hc hz h).trans (le_abs_self _)
  rw [hs] at hmono
  have hmove' : |t' - lwArrivalTime z x c s'| ≤ ‖x - x'‖ / c := by
    rw [← hs', abs_sub_comm]; exact hmove
  calc _ ≤ _ := hmono
    _ = |(t - t') + (t' - lwArrivalTime z x c s')| := by congr 1; ring
    _ ≤ |t - t'| + |t' - lwArrivalTime z x c s'| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- The retarded time is jointly continuous in the observation event `(x, t)`. -/
theorem continuous_lwRetardedTime (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c : ℝ} {k : ℝ≥0}
    (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => lwRetardedTime z p.1 c p.2) := by
  have hδ : 0 < 1 - (k : ℝ) / c := by rw [sub_pos, div_lt_one hc]; exact hk
  rw [continuous_iff_continuousAt]
  intro p0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_)
    (g := fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      (|p.2 - p0.2| + ‖p.1 - p0.1‖ / c) / (1 - (k : ℝ) / c)) ?_
  · rw [Real.norm_eq_abs, le_div_iff₀ hδ, mul_comm]
    exact lwRetardedTime_dist_le z hc hk hz p.1 p0.1 p.2 p0.2
  · have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
        (|p.2 - p0.2| + ‖p.1 - p0.1‖ / c) / (1 - (k : ℝ) / c)) := by fun_prop
    simpa using hcont.tendsto p0

/-- **Time derivative of the retarded time**: `∂t_r/∂t = 1/κ`, the reciprocal of the
Liénard–Wiechert factor, wherever `z` is differentiable at `t_r` and `x ≠ z t_r`. -/
theorem hasDerivAt_lwRetardedTime (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) {c t : ℝ} {k : ℝ≥0} (hc : 0 < c) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hd : DifferentiableAt ℝ z (lwRetardedTime z x c t))
    (hx : x ≠ z (lwRetardedTime z x c t)) :
    HasDerivAt (lwRetardedTime z x c)
      (1 - ⟪x - z (lwRetardedTime z x c t), deriv z (lwRetardedTime z x c t)⟫_ℝ /
        (c * ‖x - z (lwRetardedTime z x c t)‖))⁻¹ t := by
  obtain ⟨hderiv, hκ⟩ := lw_arrival_time_derivative z x hc hk hz hd hx
  have hcont : ContinuousAt (lwRetardedTime z x c) t :=
    ((continuous_lwRetardedTime z hc hk hz).comp
      (Continuous.prodMk continuous_const continuous_id)).continuousAt
  exact HasDerivAt.of_local_left_inverse hcont hderiv hκ.ne'
    (Filter.Eventually.of_forall fun t' => lwArrivalTime_lwRetardedTime z x hc hk hz t')

/-- **Space-time derivative of the retarded time.** With `w = x − z t_r`, `R = ‖w‖`,
`v = ż(t_r)` and `κ = 1 − w·v/(c R)`, the retarded time has Fréchet derivative
`(h, θ) ↦ κ⁻¹ (θ − w·h/(c R))` at `(x, t)`. -/
theorem hasFDerivAt_lwRetardedTime (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) {c t : ℝ} {k : ℝ≥0} (hc : 0 < c) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hd : DifferentiableAt ℝ z (lwRetardedTime z x c t))
    (hx : x ≠ z (lwRetardedTime z x c t)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => lwRetardedTime z p.1 c p.2)
      ((1 - ⟪x - z (lwRetardedTime z x c t), deriv z (lwRetardedTime z x c t)⟫_ℝ /
          (c * ‖x - z (lwRetardedTime z x c t)‖))⁻¹ •
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ -
          (c * ‖x - z (lwRetardedTime z x c t)‖)⁻¹ •
            (innerSL ℝ (x - z (lwRetardedTime z x c t))).comp
              (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))) (x, t) := by
  set s := lwRetardedTime z x c t with hs_def
  set w := x - z s with hw
  set v := deriv z s with hv
  set R := ‖w‖ with hR_def
  set κ := 1 - ⟪w, v⟫_ℝ / (c * R) with hκ_def
  have hRpos : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hκ : 0 < κ := (lw_arrival_time_derivative z x hc hk hz hd hx).2
  have hcR : c * R ≠ 0 := (mul_pos hc hRpos).ne'
  -- the derivative of the event map `(y, σ) ↦ (y, σ + ‖y − z σ‖/c)` at `(x, s)`
  have hzs : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => z p.2)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) (x, s) :=
    HasFDerivAt.comp (x, s) hd.hasDerivAt.hasFDerivAt hasFDerivAt_snd
  have hdisp : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 - z p.2)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ -
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) (x, s) :=
    hasFDerivAt_fst.sub hzs
  have hsq := hdisp.norm_sq
  have hroot := hsq.sqrt (pow_pos hRpos 2).ne'
  have hnorm := hroot.congr_of_eventuallyEq (f₁ := fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      ‖p.1 - z p.2‖) (Filter.Eventually.of_forall fun p => (Real.sqrt_sq (norm_nonneg _)).symm)
  have harr0 := (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ)
    (p := (x, s))).add (hnorm.const_mul c⁻¹)
  have harr := harr0.congr_of_eventuallyEq (f₁ := fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      p.2 + ‖p.1 - z p.2‖ / c) (Filter.Eventually.of_forall fun p => by
        simp [div_eq_inv_mul])
  have hG := (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ)
    (p := (x, s))).prodMk harr
  let L : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).prod
      (κ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ +
        (c * R)⁻¹ • (innerSL ℝ w).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))
  let M : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).prod
      (κ⁻¹ • (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ -
        (c * R)⁻¹ • (innerSL ℝ w).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)))
  have hGL : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, p.2 + ‖p.1 - z p.2‖ / c)) L (x, s) := by
    refine hG.congr_fderiv ?_
    ext p <;> simp [L, inner_sub_left, κ, R, w, v] <;> field_simp <;> ring
  have hML : Function.LeftInverse M L := fun p => by
    ext <;> simp [M, L, hκ.ne']
  have hg : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      (p.1, lwRetardedTime z p.1 c p.2)) (M.comp (ContinuousLinearMap.id ℝ _)) (x, t) := by
    refine HasFDerivAt.of_comp_of_leftInverse (f := fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      (p.1, p.2 + ‖p.1 - z p.2‖ / c)) ?_ hGL (hasFDerivAt_id _) ?_ hML
    · exact continuous_fst.prodMk (continuous_lwRetardedTime z hc hk hz) |>.continuousAt
    · exact Filter.Eventually.of_forall fun p => by
        simp only [Function.comp, id]
        exact Prod.ext rfl (lwArrivalTime_lwRetardedTime z p.1 hc hk hz p.2)
  have h2 := (hasFDerivAt_snd (p := (x, lwRetardedTime z x c t))).comp (x, t) hg
  refine h2.congr_fderiv ?_
  ext p <;> simp [M]

/-- **Spatial gradient of the retarded time**: `∇ₓ t_r = −(x − z t_r)/(c R κ)`. -/
theorem hasFDerivAt_lwRetardedTime_space (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) {c t : ℝ} {k : ℝ≥0} (hc : 0 < c) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hd : DifferentiableAt ℝ z (lwRetardedTime z x c t))
    (hx : x ≠ z (lwRetardedTime z x c t)) :
    HasFDerivAt (fun y => lwRetardedTime z y c t)
      (-((1 - ⟪x - z (lwRetardedTime z x c t), deriv z (lwRetardedTime z x c t)⟫_ℝ /
          (c * ‖x - z (lwRetardedTime z x c t)‖))⁻¹ *
          (c * ‖x - z (lwRetardedTime z x c t)‖)⁻¹) •
        innerSL ℝ (x - z (lwRetardedTime z x c t))) x := by
  have hpair : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => (y, t))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have h := HasFDerivAt.comp x (hasFDerivAt_lwRetardedTime z x hc hk hz hd hx) hpair
  refine h.congr_fderiv ?_
  ext y
  simp
  ring

/-! ### The potentials as distributions on space-time

The worldline `range z` of a Lipschitz trajectory has Hausdorff dimension at most `1 < 3`, so it
is Lebesgue-null in space. Hence almost every observation point `x` is never on the worldline, and
integrating the observation-time identities over `x` gives the space-time pairing: for every
space-time test function `φ(x, t)`, the retarded Green representation of the point charge, tested
against `φ`, equals `∫ dx ∫ dt φ(x, t) Φ_LW(x, t)` (iterated, `x` outer). -/

/-- The worldline of a Lipschitz trajectory is a Lebesgue-null subset of space. -/
theorem volume_range_eq_zero_of_lipschitz (z : ℝ → EuclideanSpace ℝ (Fin 3)) {k : ℝ≥0}
    (hz : LipschitzWith k z) : volume (Set.range z) = 0 := by
  have hac : (volume : Measure (EuclideanSpace ℝ (Fin 3))) ≪
      μH[(((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0)) : ℝ)] := by
    rw [NNReal.coe_natCast]
    exact Measure.absolutelyContinuous_isAddHaarMeasure _ _
  apply measure_zero_of_dimH_lt hac
  calc dimH (Set.range z) ≤ dimH (Set.univ : Set ℝ) := hz.dimH_range_le
    _ = 1 := Real.dimH_univ
    _ < _ := by rw [finrank_euclideanSpace_fin]; norm_num

/-- Almost every point of space is never on the worldline. -/
theorem ae_ne_worldline (z : ℝ → EuclideanSpace ℝ (Fin 3)) {k : ℝ≥0}
    (hz : LipschitzWith k z) : ∀ᵐ x : EuclideanSpace ℝ (Fin 3), ∀ s, x ≠ z s := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_range_eq_zero_of_lipschitz z hz)]
    with x hx s hxs
  exact hx ⟨s, hxs.symm⟩

/-- **Space-time distributional Liénard–Wiechert scalar potential.** For every space-time test
function `φ`, `∫ dx ⟨G_ret ∗ ρ, φ(x, ·)⟩ = ∫ dx ∫ dt φ(x, t) Φ_LW(x, t)`. -/
theorem lw_scalar_spacetime_pairing_eq (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ}
    {k : ℝ≥0} (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hd : Differentiable ℝ z)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    ∫ x, lwScalarPairing z x c ε₀ q (φ x) = ∫ x, ∫ t, φ x t * lwScalarField z x c ε₀ q t := by
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_worldline z hz] with x hx
  exact lw_scalar_pairing_eq z x q hc hε₀ hk hz hd hx (φ x)

/-- **Space-time distributional Liénard–Wiechert vector potential**, under the same hypotheses. -/
theorem lw_vector_spacetime_pairing_eq (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ}
    {k : ℝ≥0} (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hd : Differentiable ℝ z)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    ∫ x, lwVectorPairing z x c ε₀ q (φ x) = ∫ x, ∫ t, φ x t • lwVectorField z x c ε₀ q t := by
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_worldline z hz] with x hx
  exact lw_vector_pairing_eq z x q hc hε₀ hk hz hd hx (φ x)

end Coelestis.Electromagnetism
