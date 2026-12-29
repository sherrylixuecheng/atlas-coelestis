import AxQM.Postulates.Observable
import AxQM.Postulates.API.MeasurementModel

/-!
# Mixed-state Born probabilities at distinct eigenvalues (QM-01)

An AxQM state is a positive, trace-one operator on a finite-dimensional complex Hilbert space.
Given an orthonormal eigenbasis of a self-adjoint observable, measure the projectors onto the
blocks with equal real eigenvalues. The outcomes are the distinct eigenvalues. The grouped
probabilities are nonnegative and normalized, and their first moment is the real trace of the
density operator composed with the observable.

The trace of each basis-block projector against the state expands into the diagonal entries on
that block. Summing over the fibers of the eigenvalue map then recovers the trace expansion of
the observable expectation. The result concerns finite spectral measurement probabilities and
expectation values. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped BigOperators Classical InnerProductSpace
open AxQM InnerProductSpace

noncomputable section

namespace Coelestis.QuantumFoundations

variable {ι : Type*} [Fintype ι] {S : QSystem}

/-- The distinct labels attained by the eigenvalue map. -/
def spectralOutcomes (eigenvalue : ι → ℝ) : Finset ℝ :=
  Finset.univ.image eigenvalue

/-- The eigenvalue of a basis vector, viewed as a measurement outcome. -/
def spectralOutcome (eigenvalue : ι → ℝ) (i : ι) : spectralOutcomes eigenvalue :=
  ⟨eigenvalue i, Finset.mem_image_of_mem eigenvalue (Finset.mem_univ i)⟩

/-- The projective measurement obtained by grouping the eigenbasis by eigenvalue. -/
def groupedBornMeasurement (b : OrthonormalBasis ι ℂ S) (eigenvalue : ι → ℝ) :
    Measurement (spectralOutcomes eigenvalue) S :=
  Measurement.ofOrthonormalBasisFiber b (spectralOutcome eigenvalue)

/-- The probability of an eigenvalue is the real trace of its spectral projector
composed with the density operator. -/
theorem groupedBornProbability_eq_trace
    (b : OrthonormalBasis ι ℂ S) (eigenvalue : ι → ℝ) (ρ : State S)
    (a : spectralOutcomes eigenvalue) :
    (groupedBornMeasurement b eigenvalue).bornProb ρ a =
      (LinearMap.trace ℂ S
        (((groupedBornMeasurement b eigenvalue).op a).comp ρ.op : S →ₗ[ℂ] S)).re := by
  sorry

/-- A degenerate outcome has the total probability of the basis outcomes in its fiber. -/
theorem groupedBornProbability_eq_sum_basis
    (b : OrthonormalBasis ι ℂ S) (eigenvalue : ι → ℝ) (ρ : State S)
    (a : spectralOutcomes eigenvalue) :
    (groupedBornMeasurement b eigenvalue).bornProb ρ a =
      ∑ i ∈ Finset.univ.filter (fun i => spectralOutcome eigenvalue i = a),
        (Measurement.ofOrthonormalBasis b).bornProb ρ i := by
  sorry

/-- The probabilities form a normalized law on distinct outcomes. -/
theorem groupedBornProbability_normalized
    (b : OrthonormalBasis ι ℂ S) (eigenvalue : ι → ℝ) (ρ : State S) :
    (∀ a, 0 ≤ (groupedBornMeasurement b eigenvalue).bornProb ρ a) ∧
      ∑ a, (groupedBornMeasurement b eigenvalue).bornProb ρ a = 1 := by
  sorry

/-- The first moment over the distinct eigenvalues is the density-state trace expectation. -/
theorem groupedBornExpectation_eq_trace
    (A : Observable S) (b : OrthonormalBasis ι ℂ S) (eigenvalue : ι → ℝ)
    (hEigen : ∀ i, A.op (b i) = (eigenvalue i : ℂ) • b i) (ρ : State S) :
    ∑ a : spectralOutcomes eigenvalue,
        a.val * (groupedBornMeasurement b eigenvalue).bornProb ρ a =
      (LinearMap.trace ℂ S (ρ.op.comp A.op : S →ₗ[ℂ] S)).re := by
  sorry

end Coelestis.QuantumFoundations
