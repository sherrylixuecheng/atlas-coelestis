import LandauDamping.Limit.EpsilonLimit.DissBounds
import LandauDamping.Limit.Profile.Mild
import LandauDamping.Limit.Admissible

/-!
# P15 Layer E — time-regularity data for the epsilon-limit equation

The regularized construction proves interval-integrability of its right-hand side before it
proves the Duhamel identity.  `EpsilonLimitSetup` deliberately contains only the estimates needed
for compactness, so this module records the additional *construction output* separately.  It is
not an analytic estimate and it does not replace any hypothesis used by the Cauchy argument.

Keeping this licence separate also prevents the invalid inference that pointwise differentiability
alone supplies a fundamental theorem of calculus.  The actual Picard/gluing construction supplies
the field below in `Limit/Existence/Gevrey/FieldsGlobalHi.lean`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- The additional time-integrability output of the regularized construction.

Only retained velocity moments and the compact limit window are recorded.  The corresponding
Duhamel identity is derived below from `RegProfileSolution.heqn`; it is not stored as a second
hypothesis.

The second field records that the (scale-independent) equilibrium is admissible in the project's
own sense, `Limit.EquilibriumClass` — `ass:P07-f0` plus `ass:P10a-analytic` plus `eq:P10a-star`,
the same class the headline theorem quantifies over.  It is used here for exactly one consequence,
`EquilibriumClass.norm_f0_zeroMode_le`: the sup bound `‖f̂⁰₀(0, ξ)‖ ≤ C_{f⁰}` on the equilibrium's
velocity fibre, which is what bounds the background multiplier `(∇_v f̂⁰)₀` at the *moving*
evaluation point `η − s·k` of the limiting profile equation.  `RegClass` controls the equilibrium
only in `L²` (`hf0`, `hf0bound`, `hf0boundOne`), so no sup bound is available from the licence
bundle; it is available from the equilibrium admissibility the whole project already assumes. -/
structure EpsilonLimitEquationSetup (P : LDParameters d) extends EpsilonLimitSetup P where
  /-- The shared equilibrium is admissible: `ass:P07-f0` + `ass:P10a-analytic` + `eq:P10a-star`. -/
  equil : EquilibriumClass P toEpsilonLimitSetup.W toEpsilonLimitSetup.C_W
    (toEpsilonLimitSetup.S 0).f0
  rhs_intervalIntegrable : ∀ eps : ℝ, 0 < eps → ∀ t ∈ Icc (0 : ℝ) toEpsilonLimitSetup.T,
    ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable
        (fun s => regProfileRhs eps toEpsilonLimitSetup.W
          (toEpsilonLimitSetup.S eps).f0 s ((toEpsilonLimitSetup.S eps).a s) alpha k eta)
        volume 0 t

/-- The regularized Duhamel identity on the retained hierarchy, recovered from the equation and
the construction's interval-integrability licence. -/
theorem EpsilonLimitEquationSetup.regDuhamel {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {eps t : ℝ} (heps : 0 < eps)
    (ht : t ∈ Icc (0 : ℝ) D.toEpsilonLimitSetup.T) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    (D.toEpsilonLimitSetup.S eps).a t alpha k eta
      = (D.toEpsilonLimitSetup.S eps).a 0 alpha k eta
        + ∫ s in (0 : ℝ)..t,
            regProfileRhs eps D.toEpsilonLimitSetup.W
              (D.toEpsilonLimitSetup.S eps).f0 s
              ((D.toEpsilonLimitSetup.S eps).a s) alpha k eta := by
  apply profile_duhamel (D.toEpsilonLimitSetup.S eps) halpha k eta ht.1
  simpa only [regProfileRhs_apply] using
    D.rhs_intervalIntegrable eps heps t ht alpha halpha k eta

/-- The unregularized right-hand side for the finite retained moment hierarchy. -/
def unregProfileRhs (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) :
    (Fin d → ℕ) → MixedCoeffField d d :=
  fun alpha k eta =>
    -(shearDot t (bareFieldCoeff W (a 0) t) (gradVCoeff f0 alpha)) k eta
      - unregQuad W t a alpha k eta

theorem unregProfileRhs_apply (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) (alpha : Fin d → ℕ)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    unregProfileRhs W f0 t a alpha k eta
      = -(shearDot t (bareFieldCoeff W (a 0) t) (gradVCoeff f0 alpha)) k eta
          - unregQuad W t a alpha k eta := rfl

/-! ## The equation on the completed carrier

The low carrier is an `L²` completion, so evaluation at a prescribed `(k,η)` and a pointwise
`HasDerivAt` assertion are not invariant under the representative of an `Lp` class.  The stable
equation notion at this layer is consequently the closure of the exact regularized Duhamel
equations along a positive scale sequence.  This is the same completion discipline used by
`IsClosedVelocityMomentFamily`: it records the equation satisfied by the approximants and uniform
convergence of their carrier curves, without asserting an unjustified strong limit for the
top-order nonlinear right-hand side.
-/

/-- A carrier curve satisfies the closed finite-moment equation when it is the uniform limit of
positive-scale regularized solutions whose retained coefficients satisfy their exact Duhamel
identities.  The chosen sequence tends to zero in the positive-scale filter, so no zero-scale
regularized solution is assumed. -/
def IsClosedFiniteMomentEquationOn {P : LDParameters d} (D : EpsilonLimitEquationSetup P)
    (u : Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T → XlowLp P) : Prop :=
  ∃ scale : ℕ → ℝ,
    Tendsto scale atTop (𝓝[Set.Ioi (0 : ℝ)] 0) ∧
    (∀ n, 0 < scale n) ∧
    TendstoUniformly
      (fun n (t : Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T) =>
        regXlowPoint P D.toEpsilonLimitSetup.S D.toEpsilonLimitSetup.C
          t t.property (scale n))
      u atTop ∧
    ∀ n (t : ℝ), t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T →
      ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ (k : LatticeVec d)
        (eta : EuclideanSpace ℝ (Fin d)),
        (D.toEpsilonLimitSetup.S (scale n)).a t alpha k eta
          = (D.toEpsilonLimitSetup.S (scale n)).a 0 alpha k eta
            + ∫ s in (0 : ℝ)..t,
                regProfileRhs (scale n) D.toEpsilonLimitSetup.W
                  (D.toEpsilonLimitSetup.S (scale n)).f0 s
                  ((D.toEpsilonLimitSetup.S (scale n)).a s) alpha k eta

/-- The canonical epsilon-limit curve satisfies the closed finite-moment equation.  Every
equation in the witnessing sequence is derived from `RegProfileSolution.heqn`; the only extra
construction datum used is interval integrability of that already-defined right-hand side. -/
theorem EpsilonLimitEquationSetup.limit_closedFiniteMomentEquation {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) :
    IsClosedFiniteMomentEquationOn D D.toEpsilonLimitSetup.limitCurve := by
  refine ⟨positiveScaleSeq, positiveScaleSeq_tendsto, positiveScaleSeq_pos, ?_, ?_⟩
  · exact (tendstoUniformly_iff_seq_tendstoUniformly.1
      D.toEpsilonLimitSetup.tendstoUniformly_limitCurve)
      positiveScaleSeq positiveScaleSeq_tendsto
  · intro n t ht alpha halpha k eta
    exact D.regDuhamel (positiveScaleSeq_pos n) ht halpha k eta

end

end Limit

end LandauDamping
