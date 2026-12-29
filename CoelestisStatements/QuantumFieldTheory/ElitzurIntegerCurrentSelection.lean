import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# QF-29 · Local U(1) selection rule for integer link currents

The exponent of a local vertex rotation in a link monomial is the outward
integer current minus the inward current. Thus a local character is trivial
exactly when the current is conserved at its vertex. If the volume law is
invariant under the rotations at a vertex of nonzero divergence, its expectation
of the monomial vanishes. This treats negative powers, multiple edges and
loops using the same incidence formula, for any finite oriented graph.

The local invariance of the measure is the physical hypothesis. The result
uses the finite link configuration space and does not construct a Gibbs law
or an infinite-lattice limit. The underlying local symmetry argument is
due to Elitzur (1975), DOI 10.1103/PhysRevD.12.3978.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.QuantumFieldTheory

/-- The sign of the contribution of an oriented edge to the outward current. -/
def wilsonCurrentIncidence {V L : Type*} [DecidableEq V]
    (source target : L → V) (v : V) (e : L) : ℤ :=
  (if source e = v then 1 else 0) - (if target e = v then 1 else 0)

/-- Net outgoing integer current at a vertex. -/
def wilsonCurrentDivergence {V L : Type*} [DecidableEq V] [Fintype L]
    (source target : L → V) (J : L → ℤ) (v : V) : ℤ :=
  ∑ e, wilsonCurrentIncidence source target v e * J e

/-- The ordinary U(1) link rotation, supported at one vertex.
Source links pick up the phase and target links its inverse. -/
noncomputable def wilsonCurrentRotate {V L : Type*} [DecidableEq V]
    (source target : L → V) (v : V) (a : Circle) (U : L → Circle) : L → Circle :=
  fun e => a ^ wilsonCurrentIncidence source target v e * U e

/-- Product of the link phases raised to the specified signed powers. -/
noncomputable def wilsonCurrentMonomial {L : Type*} [Fintype L] (J : L → ℤ) (U : L → Circle) : Circle :=
  ∏ e, U e ^ J e

/-- For an abelian link monomial the local gauge character is the divergence. -/
theorem wilson_current_local_covariance {V L : Type*} [DecidableEq V] [Fintype L]
    (source target : L → V) (J : L → ℤ) (v : V) (a : Circle) (U : L → Circle) :
    wilsonCurrentMonomial J (wilsonCurrentRotate source target v a U) =
      a ^ wilsonCurrentDivergence source target J v * wilsonCurrentMonomial J U := by
  sorry

/-- Local rotation invariance of a monomial is equivalent to conservation
at that vertex. -/
theorem wilson_current_local_invariant_iff {V L : Type*} [DecidableEq V] [Fintype L]
    (source target : L → V) (J : L → ℤ) (v : V) (U : L → Circle) :
    (∀ a : Circle, wilsonCurrentMonomial J (wilsonCurrentRotate source target v a U) =
      wilsonCurrentMonomial J U) ↔ wilsonCurrentDivergence source target J v = 0 := by
  sorry

/-- A finite link expectation invariant under the rotations at one vertex
annihilates any signed monomial with nonzero divergence at that vertex. -/
theorem wilson_current_gauge_expectation_zero {V L : Type*} [DecidableEq V] [Fintype L]
    (source target : L → V) (J : L → ℤ) (v : V) (μ : Measure (L → Circle))
    (hInvariant : ∀ a : Circle, MeasurePreserving (wilsonCurrentRotate source target v a) μ μ)
    (hCharged : wilsonCurrentDivergence source target J v ≠ 0) :
    (∫ U, (wilsonCurrentMonomial J U : ℂ) ∂μ) = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
