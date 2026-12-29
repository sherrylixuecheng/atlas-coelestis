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
  classical
  let exponent := fun e => wilsonCurrentIncidence source target v e * J e
  have hPower (s : Finset L) : (∏ e ∈ s, a ^ exponent e) = a ^ (∑ e ∈ s, exponent e) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert e s he ih => simp [he, ih, zpow_add]
  simp only [wilsonCurrentMonomial, wilsonCurrentRotate, mul_zpow, ← zpow_mul,
    Finset.prod_mul_distrib]
  rw [hPower Finset.univ] <;> rfl

private theorem circle_character_nontrivial {n : ℤ} (hn : n ≠ 0) :
    ∃ a : Circle, a ^ n ≠ 1 := by
  refine ⟨Circle.exp (Real.pi / (n : ℝ)), ?_⟩
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  rw [← Circle.exp_intCast_mul, mul_comm (n : ℝ), div_mul_cancel₀ _ hn']
  exact Circle.exp_pi_ne_one

/-- Local rotation invariance of a monomial is equivalent to conservation
at that vertex. -/
theorem wilson_current_local_invariant_iff {V L : Type*} [DecidableEq V] [Fintype L]
    (source target : L → V) (J : L → ℤ) (v : V) (U : L → Circle) :
    (∀ a : Circle, wilsonCurrentMonomial J (wilsonCurrentRotate source target v a U) =
      wilsonCurrentMonomial J U) ↔ wilsonCurrentDivergence source target J v = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨a, ha⟩ := circle_character_nontrivial hn
    have he := h a
    rw [wilson_current_local_covariance] at he
    exact ha (mul_right_cancel (he.trans (one_mul _).symm))
  · intro h a
    rw [wilson_current_local_covariance, h, zpow_zero, one_mul]

/-- A finite link expectation invariant under the rotations at one vertex
annihilates any signed monomial with nonzero divergence at that vertex. -/
theorem wilson_current_gauge_expectation_zero {V L : Type*} [DecidableEq V] [Fintype L]
    (source target : L → V) (J : L → ℤ) (v : V) (μ : Measure (L → Circle))
    (hInvariant : ∀ a : Circle, MeasurePreserving (wilsonCurrentRotate source target v a) μ μ)
    (hCharged : wilsonCurrentDivergence source target J v ≠ 0) :
    (∫ U, (wilsonCurrentMonomial J U : ℂ) ∂μ) = 0 := by
  obtain ⟨a, ha⟩ := circle_character_nontrivial hCharged
  let f : (L → Circle) → ℂ := fun U => (wilsonCurrentMonomial J U : ℂ)
  let c : ℂ := (a ^ wilsonCurrentDivergence source target J v : Circle)
  have hMonomial : Continuous (wilsonCurrentMonomial J) := by
    unfold wilsonCurrentMonomial
    exact continuous_finsetProd _ fun e _ => (continuous_apply e).zpow (J e)
  have hf : Continuous f := continuous_subtypeVal.comp hMonomial
  have hc : c ≠ 1 := fun h => ha (Circle.coe_eq_one.mp h)
  have hMap := integral_map (μ := μ) (hInvariant a).measurable.aemeasurable hf.aestronglyMeasurable
  rw [(hInvariant a).map_eq] at hMap
  have hpoint (U : L → Circle) : f (wilsonCurrentRotate source target v a U) = c * f U := by
    dsimp only [f, c]
    rw [wilson_current_local_covariance, Circle.coe_mul]
  simp_rw [hpoint] at hMap
  rw [integral_const_mul] at hMap
  have hZero : (c - 1) * (∫ U, f U ∂μ) = 0 := by
    rw [sub_mul, one_mul, ← hMap, sub_self]
  exact (mul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr hc)

end Coelestis.QuantumFieldTheory
