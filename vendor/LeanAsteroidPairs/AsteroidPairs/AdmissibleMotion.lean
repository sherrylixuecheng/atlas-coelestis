module

public import AsteroidPairs.EuclideanGeometry

public section

/-!
# M001: admissible relative-motion problems and state-consistent trajectories

This module separates three obligations:
* the admissible family of masses, initial data, tidal fields, and vector NG fields;
* a noncolliding trajectory satisfying the complete relative ODE at every time
  of the chosen window;
* the question whether such a trajectory exists for actual physical data.

The last obligation is NOT proved here. The structure below packages a
solution and its regularity as hypotheses; R027 subsequently derives a
local phase solution under mathematical force regularity, and R029
constructs this `RelativeMotion` interface from it to apply R016's torque
identity (Lean run #73). R030 proves local existence and the torque derivative for a mathematically
explicit fixed-linear-plus-continuous-offset tidal class (Lean run #77),
still without calibrating observational admissibility. Neither result establishes
a numerical orbit certificate or physical non-vacuity for a real pair.
R031 broadens the mathematical benchmark to continuous operator-valued
tidal histories with zero force at zero separation (Lean runs #79/#81);
observational admissibility remains unverified.
R032 gives symmetric/trace-free Cartesian operator histories with a
Lean-compiled nonzero mathematical example (run #85, postmerge #87), not calibrated admissible forces.
R033 adds a Lean-compiled inverse-cube point-source formula and
mathematical source example (run #89), not observational admissibility.
-/

open Matrix

namespace AsteroidPairs

/-- Uncertainty envelopes for the physical problem. The sets are inputs,
not yet derived from observational or dynamical error analyses. -/
structure RelativeAdmissibility where
  gravitationalConstants : Set ℝ
  firstMasses : Set ℝ
  secondMasses : Set ℝ
  initialData : Set (Vec3 × Vec3)
  tidalFields : Set (ℝ → Vec3 → Vec3)
  firstNGFields : Set (ℝ → Vec3)
  secondNGFields : Set (ℝ → Vec3)

/-- Membership of a physical model in an explicit uncertainty family. -/
def RelativeAdmissibility.AllowsModel
    (a : RelativeAdmissibility) (p : RelativeModel) : Prop :=
  p.gravitationalConstant ∈ a.gravitationalConstants ∧
  p.firstMass ∈ a.firstMasses ∧
  p.secondMass ∈ a.secondMasses ∧
  p.tidal ∈ a.tidalFields ∧
  p.ngFirst ∈ a.firstNGFields ∧
  p.ngSecond ∈ a.secondNGFields

/-- A position/velocity pair satisfying the two coupled relative equations
throughout a time window. Noncollision is required *on that window*.
The derivative conditions are strong pointwise `HasDerivAt` hypotheses,
including at endpoints if the window contains them; existence of a motion
with these fields is an outstanding M001 obligation. -/
structure RelativeMotion (p : RelativeModel) (window : Set ℝ) where
  position : ℝ → Vec3
  velocity : ℝ → Vec3
  noncollision : ∀ t ∈ window, position t ≠ 0
  position_hasDerivAt : ∀ t ∈ window, HasDerivAt position (velocity t) t
  velocity_hasDerivAt : ∀ (t : ℝ) (ht : t ∈ window),
    HasDerivAt velocity
      (p.acceleration t {
        separation := position t
        velocity := velocity t
        separation_ne_zero := noncollision t ht
      }) t

/-- Construct a consistent physical state at a time inside the certified
noncollision window. Unlike a global `ℝ → RelativeState` function,
this requires no extension of noncollision beyond the examined interval. -/
def RelativeMotion.stateAt {p : RelativeModel} {window : Set ℝ}
    (m : RelativeMotion p window) (t : ℝ) (ht : t ∈ window) : RelativeState where
  separation := m.position t
  velocity := m.velocity t
  separation_ne_zero := m.noncollision t ht

/-- A time window, reference epoch, and the uncertainty family against
which trajectories are assessed. -/
structure RelativeProblem where
  window : Set ℝ
  referenceTime : ℝ
  referenceTime_mem : referenceTime ∈ window
  uncertainty : RelativeAdmissibility

/-- A model/trajectory is admissible if the model belongs to the declared
uncertainty family and its initial phase-space state belongs to the
declared set. This is a definition, not an existence or nonemptiness claim. -/
def RelativeProblem.AllowsMotion (problem : RelativeProblem)
    (p : RelativeModel) (m : RelativeMotion p problem.window) : Prop :=
  problem.uncertainty.AllowsModel p ∧
  (m.position problem.referenceTime, m.velocity problem.referenceTime) ∈
    problem.uncertainty.initialData

/-- R016: for a single *state-consistent, noncolliding* relative ODE
solution, the time derivative of angular momentum is exactly the torque
of the external tidal and differential non-gravitational accelerations.
The state/velocity agreement and collision domain are packaged together
instead of being supplied as unrelated hypotheses. This proves no
existence or continuation of that solution. -/
theorem RelativeMotion.angularMomentum_hasDerivAt
    {p : RelativeModel} {window : Set ℝ}
    (m : RelativeMotion p window) (t : ℝ) (ht : t ∈ window) :
    HasDerivAt (relativeAngularMomentum m.position m.velocity)
      (m.position t ⨯₃ p.tidal t (m.position t) +
        m.position t ⨯₃ (p.ngSecond t - p.ngFirst t)) t := by
  exact p.relativeAngularMomentum_hasDerivAt
    m.position m.velocity (m.stateAt t ht) t rfl
    (m.position_hasDerivAt t ht) (m.velocity_hasDerivAt t ht)

end AsteroidPairs
