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
  sorry

/-- The arrival-time Jacobian is the positive Liénard–Wiechert factor. -/
theorem lw_arrival_time_derivative
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c s : ℝ} {k : ℝ≥0}
    (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hd : DifferentiableAt ℝ z s) (hx : x ≠ z s) :
    HasDerivAt (lwArrivalTime z x c)
        (1 - ⟪x - z s, deriv z s⟫_ℝ / (c * ‖x - z s‖)) s ∧
      0 < 1 - ⟪x - z s, deriv z s⟫_ℝ / (c * ‖x - z s‖) := by
  sorry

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
  sorry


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

/-- **Distributional Liénard–Wiechert scalar potential.** For a differentiable trajectory with
Lipschitz bound `k < c` and an observer never on the worldline, the retarded Green representation
tested against any `ψ` is `∫ ψ(t) Φ_LW(x, t) dt`. -/
theorem lw_scalar_pairing_eq (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c ε₀ : ℝ} {k : ℝ≥0} (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hd : Differentiable ℝ z) (hx : ∀ s, x ≠ z s) (ψ : ℝ → ℝ) :
    lwScalarPairing z x c ε₀ q ψ = ∫ t, ψ t * lwScalarField z x c ε₀ q t := by
  sorry

/-- **Distributional Liénard–Wiechert vector potential**, under the same hypotheses. -/
theorem lw_vector_pairing_eq (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c ε₀ : ℝ} {k : ℝ≥0} (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hd : Differentiable ℝ z) (hx : ∀ s, x ≠ z s) (ψ : ℝ → ℝ) :
    lwVectorPairing z x c ε₀ q ψ = ∫ t, ψ t • lwVectorField z x c ε₀ q t := by
  sorry

/-- The Liénard–Wiechert functions agree with the reciprocal-Jacobian model `lwRetardedScalar`,
`lwRetardedVector` of EL-14.3 evaluated at the retarded time. -/
theorem lwField_eq_retarded (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c ε₀ : ℝ} {k : ℝ≥0} (q t : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hd : Differentiable ℝ z) (hx : ∀ s, x ≠ z s) :
    lwScalarField z x c ε₀ q t = lwRetardedScalar z x c ε₀ q (lwRetardedTime z x c t) ∧
      lwVectorField z x c ε₀ q t = lwRetardedVector z x c ε₀ q (lwRetardedTime z x c t) := by
  sorry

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
  sorry

/-- For a Lipschitz bound below `c` the arrival-time map is strictly increasing. -/
theorem lwArrivalTime_strictMono (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c : ℝ} {k : ℝ≥0} (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z) :
    StrictMono (lwArrivalTime z x c) := by
  sorry

/-- For a Lipschitz bound below `c` every observation time has an emission time, for every `x`. -/
theorem lwArrivalTime_surjective (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) {c : ℝ} {k : ℝ≥0} (hc : 0 < c) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) : Function.Surjective (lwArrivalTime z x c) := by
  sorry

/-- The retarded time solves the light-cone equation `t_r + ‖x − z t_r‖/c = t` at every event. -/
theorem lwArrivalTime_lwRetardedTime (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) {c : ℝ} {k : ℝ≥0} (hc : 0 < c) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (t : ℝ) :
    lwArrivalTime z x c (lwRetardedTime z x c t) = t := by
  sorry

/-- The retarded time of the arrival event of a signal emitted at `s` is `s`, for every `x`. -/
theorem lwRetardedTime_lwArrivalTime (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) {c : ℝ} {k : ℝ≥0} (hc : 0 < c) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (s : ℝ) :
    lwRetardedTime z x c (lwArrivalTime z x c s) = s := by
  sorry

/-- **Lipschitz dependence of the retarded time on the event.**
`(1 − k/c) |t_r(x,t) − t_r(x',t')| ≤ |t − t'| + ‖x − x'‖/c`. -/
theorem lwRetardedTime_dist_le (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c : ℝ} {k : ℝ≥0}
    (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (x x' : EuclideanSpace ℝ (Fin 3)) (t t' : ℝ) :
    (1 - (k : ℝ) / c) * |lwRetardedTime z x c t - lwRetardedTime z x' c t'| ≤
      |t - t'| + ‖x - x'‖ / c := by
  sorry

/-- The retarded time is jointly continuous in the observation event `(x, t)`. -/
theorem continuous_lwRetardedTime (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c : ℝ} {k : ℝ≥0}
    (hc : 0 < c) (hk : (k : ℝ) < c) (hz : LipschitzWith k z) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => lwRetardedTime z p.1 c p.2) := by
  sorry

/-- **Time derivative of the retarded time**: `∂t_r/∂t = 1/κ`, the reciprocal of the
Liénard–Wiechert factor, wherever `z` is differentiable at `t_r` and `x ≠ z t_r`. -/
theorem hasDerivAt_lwRetardedTime (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) {c t : ℝ} {k : ℝ≥0} (hc : 0 < c) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hd : DifferentiableAt ℝ z (lwRetardedTime z x c t))
    (hx : x ≠ z (lwRetardedTime z x c t)) :
    HasDerivAt (lwRetardedTime z x c)
      (1 - ⟪x - z (lwRetardedTime z x c t), deriv z (lwRetardedTime z x c t)⟫_ℝ /
        (c * ‖x - z (lwRetardedTime z x c t)‖))⁻¹ t := by
  sorry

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
  sorry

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
  sorry

/-! ### The potentials as distributions on space-time

The worldline `range z` of a Lipschitz trajectory has Hausdorff dimension at most `1 < 3`, so it
is Lebesgue-null in space. Hence almost every observation point `x` is never on the worldline, and
integrating the observation-time identities over `x` gives the space-time pairing: for every
space-time test function `φ(x, t)`, the retarded Green representation of the point charge, tested
against `φ`, equals `∫ dx ∫ dt φ(x, t) Φ_LW(x, t)` (iterated, `x` outer). -/

/-- The worldline of a Lipschitz trajectory is a Lebesgue-null subset of space. -/
theorem volume_range_eq_zero_of_lipschitz (z : ℝ → EuclideanSpace ℝ (Fin 3)) {k : ℝ≥0}
    (hz : LipschitzWith k z) : volume (Set.range z) = 0 := by
  sorry

/-- Almost every point of space is never on the worldline. -/
theorem ae_ne_worldline (z : ℝ → EuclideanSpace ℝ (Fin 3)) {k : ℝ≥0}
    (hz : LipschitzWith k z) : ∀ᵐ x : EuclideanSpace ℝ (Fin 3), ∀ s, x ≠ z s := by
  sorry

/-- **Space-time distributional Liénard–Wiechert scalar potential.** For every space-time test
function `φ`, `∫ dx ⟨G_ret ∗ ρ, φ(x, ·)⟩ = ∫ dx ∫ dt φ(x, t) Φ_LW(x, t)`. -/
theorem lw_scalar_spacetime_pairing_eq (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ}
    {k : ℝ≥0} (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hd : Differentiable ℝ z)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    ∫ x, lwScalarPairing z x c ε₀ q (φ x) = ∫ x, ∫ t, φ x t * lwScalarField z x c ε₀ q t := by
  sorry

/-- **Space-time distributional Liénard–Wiechert vector potential**, under the same hypotheses. -/
theorem lw_vector_spacetime_pairing_eq (z : ℝ → EuclideanSpace ℝ (Fin 3)) {c ε₀ : ℝ}
    {k : ℝ≥0} (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hd : Differentiable ℝ z)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    ∫ x, lwVectorPairing z x c ε₀ q (φ x) = ∫ x, ∫ t, φ x t • lwVectorField z x c ε₀ q t := by
  sorry

end Coelestis.Electromagnetism
