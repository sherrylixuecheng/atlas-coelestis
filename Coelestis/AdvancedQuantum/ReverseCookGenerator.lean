import Coelestis.AdvancedQuantum.WaveOperatorRange
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Reverse Cook criterion with a short-range power bound (QA-15 supplement)

For comparison isometries with a supplied forward wave operator, a differentiable
reverse comparison orbit whose derivative is bounded by (C t^{-p}), (p>1),
has a strong asymptotic state. If such orbits occupy a set dense in the proposed
scattering sector and the forward range is contained in that sector, the wave
operator is complete there. The reverse propagation bound for specific
Schrödinger potentials and identification of the scattering sector remain open.

Convention: `H₀` and `V` are generators with the factor `-i` already absorbed, so
`d/ds T s = T s ∘ H₀` and `d/ds U s y = -(H₀ + V) (U s y)`. For a unitary family `H₀` is
skew-adjoint (`±i` times a Hermitian Hamiltonian, by time convention); do not substitute a
Hermitian Hamiltonian directly.
-/

section

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AdvancedQuantum

set_option autoImplicit false


/-- A measured derivative with an integrable short-range power bound makes a
reverse comparison orbit Cauchy at positive infinity. -/
theorem reverseCook_cauchy {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : ℝ → E ≃ₗᵢ[ℂ] F) (y : F) (velocity : ℝ → E)
    (C p : ℝ) (hp : 1 < p)
    (hVelocity : AEStronglyMeasurable velocity (volume.restrict (Ioi 1)))
    (hDeriv : ∀ t > 1, HasDerivAt (fun s => (A s).symm y) (velocity t) t)
    (hDecay : ∀ t > 1, ‖velocity t‖ ≤ C * t ^ (-p)) :
    Cauchy (Filter.map (fun t => (A t).symm y) atTop) := by
  have hMajor : IntegrableOn (fun t : ℝ => C * t ^ (-p)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (show -p < -1 by linarith) zero_lt_one).const_mul C
  have hInt : IntegrableOn velocity (Ioi 1) := by
    apply hMajor.mono' hVelocity
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hDecay t ht
  rw [cauchy_map_iff_exists_tendsto]
  exact ⟨_, tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 1)
    (fun t ht => hDeriv t (mem_Ioi.mp ht)) hInt⟩

/-- Reverse Cook bounds on a sector-dense set give asymptotic completeness for
the supplied forward operator. -/
theorem reverseCook_complete {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : ℝ → E ≃ₗᵢ[ℂ] F) (W : E →ₗᵢ[ℂ] F)
    (hForward : ∀ x, Tendsto (fun t => A t x) atTop (𝓝 (W x))) {D S : Set F}
    (hRange : Set.range W ⊆ S) (hDense : S ⊆ closure D)
    (hCook : ∀ y ∈ D, ∃ (velocity : ℝ → E) (C p : ℝ), 1 < p ∧
      AEStronglyMeasurable velocity (volume.restrict (Ioi 1)) ∧
      (∀ t > 1, HasDerivAt (fun s => (A s).symm y) (velocity t) t) ∧
      ∀ t > 1, ‖velocity t‖ ≤ C * t ^ (-p)) :
    Set.range W = S := by
  apply waveOperator_range_eq_of_dense_reverse_cauchy A W hForward hRange hDense
  intro y hy
  obtain ⟨velocity, C, p, hp, hVelocity, hDeriv, hDecay⟩ := hCook y hy
  exact reverseCook_cauchy A y velocity C p hp hVelocity hDeriv hDecay
end Coelestis.AdvancedQuantum

end

/-!
# QA-15 · Reverse Cook derivative from bounded propagator generators

For differentiable unitary free-backward and interacting-forward
propagators, the free generator cancels upon differentiation of the
reverse comparison orbit. The derivative norm is exactly the norm of the
perturbation applied to the interacting orbit. A dense-sector power bound
on this last quantity therefore implies completeness through the existing
reverse Cook criterion. Unbounded-generator domains and the physical
propagation bound and dense sector remain separate.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.AdvancedQuantum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- Forward family whose inverse is the free-backward/interacting-forward product. -/
def reverseCookComparison (T U : ℝ → E ≃ₗᵢ[ℂ] E) (t : ℝ) : E ≃ₗᵢ[ℂ] E :=
  (T t).symm.trans (U t).symm

/-- In the derivative of the reverse orbit, both free-generator contributions cancel. -/
theorem reverseCook_generator_derivative (T U : ℝ → E ≃ₗᵢ[ℂ] E)
    (H₀ V : E →L[ℂ] E) (y : E) (t : ℝ)
    (hT : HasDerivAt (fun s => (T s).toContinuousLinearEquiv.toContinuousLinearMap)
      ((T t).toContinuousLinearEquiv.toContinuousLinearMap.comp H₀) t)
    (hU : HasDerivAt (fun s => U s y) (-((H₀ + V) (U t y))) t) :
    HasDerivAt (fun s => (reverseCookComparison T U s).symm y)
      (-(T t (V (U t y)))) t := by
  change HasDerivAt (fun s => T s (U s y)) (-(T t (V (U t y)))) t
  let R := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hTR := R.hasFDerivAt.comp_hasDerivAt t hT
  refine (hTR.clm_apply hU).congr_deriv ?_
  change T t (H₀ (U t y)) + T t (-((H₀ + V) (U t y))) = _
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    map_neg, map_add]
  abel

/-- Completeness from a reverse propagation bound expressed directly in terms of the
interaction generator. The forward operator and the dense class of test vectors are supplied. -/
theorem reverseCook_complete_of_interaction_decay (T U : ℝ → E ≃ₗᵢ[ℂ] E) (H₀ V : E →L[ℂ] E)
    (W : E →ₗᵢ[ℂ] E)
    (hT : ∀ t, HasDerivAt (fun s => (T s).toContinuousLinearEquiv.toContinuousLinearMap)
      ((T t).toContinuousLinearEquiv.toContinuousLinearMap.comp H₀) t)
    (hU : ∀ y t, HasDerivAt (fun s => U s y) (-((H₀ + V) (U t y))) t)
    (hForward : ∀ y, Tendsto (fun t => reverseCookComparison T U t y) atTop (𝓝 (W y)))
    {D S : Set E} (hRange : Set.range W ⊆ S) (hDense : S ⊆ closure D)
    (hDecay : ∀ y ∈ D, ∃ C p : ℝ, 1 < p ∧
      ∀ t > 1, ‖V (U t y)‖ ≤ C * t ^ (-p)) :
    Set.range W = S := by
  apply reverseCook_complete (reverseCookComparison T U) W hForward hRange hDense
  intro y hy
  obtain ⟨C, p, hp, hBound⟩ := hDecay y hy
  let d (t : ℝ) := -(T t (V (U t y)))
  have hTc : Continuous (fun s => (T s).toContinuousLinearEquiv.toContinuousLinearMap) :=
    continuous_iff_continuousAt.mpr fun t => (hT t).continuousAt
  have hUc : Continuous (fun s => U s y) :=
    continuous_iff_continuousAt.mpr fun t => (hU y t).continuousAt
  have hd : Continuous d := by
    exact (hTc.clm_apply (V.continuous.comp hUc)).neg
  refine ⟨d, C, p, hp, hd.aestronglyMeasurable, fun t _ =>
    reverseCook_generator_derivative T U H₀ V y t (hT t) (hU y t), fun t ht => ?_⟩
  simpa [d] using hBound t ht

end Coelestis.AdvancedQuantum
