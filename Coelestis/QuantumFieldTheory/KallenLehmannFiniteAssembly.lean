import Coelestis.QuantumFieldTheory.FiniteMassSpectralMeasure

/-!
# Finite positive spectral measure and two-point kernel assembly

A finite collection of nonnegative mass-squared atoms and overlap amplitudes
assembles into a positive spectral measure and its Euclidean two-point kernel.
The kernel is a finite Stieltjes sum and is continuous for positive momentum
squared. This is a finite atomic model only. It does not construct a Wightman
two-point distribution, prove positivity or temperedness in the continuum, or
establish the interacting Källén--Lehmann theorem and mass-shell reconstruction.

Supporting module, not a catalogue entry since the 2026-12-24 retirement; the atomic
kernel identity is QF-76.1.
-/

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace Coelestis.QuantumFieldTheory

noncomputable def finiteKLTwoPoint {ι : Type*} [Fintype ι]
    (massSq : ι → ℝ≥0) (overlap : ι → ℂ) (q : ℝ) : ℝ :=
  ∑ i, ‖overlap i‖ ^ 2 * (q + (massSq i : ℝ))⁻¹

theorem finite_kl_two_point_representation {ι : Type*} [Fintype ι]
    (massSq : ι → ℝ≥0) (overlap : ι → ℂ) (q : ℝ) (hq : 0 < q) :
    finiteKLTwoPoint massSq overlap q =
      ∫ s, (q + (s : ℝ))⁻¹ ∂(finiteMassSpectralMeasure massSq overlap) := by
  rw [finiteKLTwoPoint, finite_mass_spectral_integral]

theorem finite_kl_two_point_nonneg {ι : Type*} [Fintype ι]
    (massSq : ι → ℝ≥0) (overlap : ι → ℂ) (q : ℝ) (hq : 0 < q) :
    0 ≤ finiteKLTwoPoint massSq overlap q := by
  classical
  unfold finiteKLTwoPoint
  apply Finset.sum_nonneg
  intro i hi
  positivity

theorem finite_kl_two_point_continuousOn {ι : Type*} [Fintype ι]
    (massSq : ι → ℝ≥0) (overlap : ι → ℂ) :
    ContinuousOn (finiteKLTwoPoint massSq overlap) (Set.Ioi 0) := by
  classical
  have hterm : ∀ i : ι, ContinuousOn
      (fun q : ℝ => ‖overlap i‖ ^ 2 * (q + (massSq i : ℝ))⁻¹) (Set.Ioi 0) := by
    intro i
    have hlin : ContinuousOn (fun q : ℝ => q + (massSq i : ℝ)) (Set.Ioi 0) :=
      continuousOn_id.add continuousOn_const
    have hne : ∀ q ∈ Set.Ioi (0 : ℝ), q + (massSq i : ℝ) ≠ 0 := by
      intro q hq
      exact ne_of_gt (add_pos_of_pos_of_nonneg hq (by positivity))
    exact continuousOn_const.mul (hlin.fun_inv₀ hne)
  have hsum : ∀ s : Finset ι, ContinuousOn (fun q : ℝ =>
      s.sum (fun i => ‖overlap i‖ ^ 2 * (q + (massSq i : ℝ))⁻¹)) (Set.Ioi 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact continuousOn_const
    | @insert i s his ih =>
        simp only [Finset.sum_insert his]
        exact (hterm i).add ih
  change ContinuousOn (fun q : ℝ => ∑ i, ‖overlap i‖ ^ 2 * (q + (massSq i : ℝ))⁻¹) (Set.Ioi 0)
  exact hsum (Finset.univ : Finset ι)

end Coelestis.QuantumFieldTheory
