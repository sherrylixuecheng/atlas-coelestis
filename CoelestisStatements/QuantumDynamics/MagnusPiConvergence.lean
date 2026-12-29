import CoelestisStatements.QuantumDynamics.DysonEvolution
import CoelestisStatements.QuantumDynamics.MagnusLocalConvergence
import CoelestisStatements.QuantumDynamics.MagnusNegativeRay
import CoelestisStatements.QuantumDynamics.MagnusResolventAnalytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# QD-11 · Magnus convergence below π in the operator 2-norm

Setting: a finite-dimensional nontrivial complex inner-product space `E`, the algebra
`E →L[ℂ] E` with the operator norm (the operator 2-norm), a continuous generator
`A : ℝ → E →L[ℂ] E`, observation time `t ≥ 0` and a complex coupling `z` multiplying the
generator. The Magnus series is `magnusCouplingSeries A t` (QD-31): the formal logarithm of
the ordered Dyson coefficients, a power series in `z`.

Main result (`magnusCouplingSeries_radius_ge_pi`): its radius of convergence is at least
every `r ≥ 0` with `r · ∫₀ᵗ ‖A‖ < π`. Hence (`summable_norm_magnusCouplingSeries_pi`) the
Magnus series converges absolutely whenever `‖z‖ · ∫₀ᵗ ‖A‖ < π`; at `z = 1` this is the
criterion `∫₀ᵗ ‖A‖ < π`. The sum is the resolvent-integral logarithm of the propagator, and
(`exp_tsum_magnusCouplingSeries_pi`) its exponential is the propagator: `exp Ω(t) = Y(t)`.

Proof (Moan–Niesen, Blanes–Casas–Oteo–Ros §2.7.3):
1. The summed Dyson series of `z • A` is differentiable at every real time (a reflection
   identity gives the factorial majorant at negative times) and equals `1 + Σ zⁿ Dₙ(t)`.
2. QD-32/MagnusNegativeRay: while `‖z‖ ∫ ‖A‖ < π` the propagator has no nonpositive real
   eigenvalue, so the segment `1 + s (U − 1)`, `s ∈ [0, 1]`, is invertible.
3. QD-35: the resolvent integral `∫₀¹ (1 + s(U−1))⁻¹ (U−1) ds` is analytic there, so it is
   complex differentiable in `z` on the open disk.
4. For `‖U − 1‖ < 1` the resolvent integral equals the logarithm series (termwise
   integration of the Neumann series), so near `z = 0` it agrees with `log(1 + Σ zⁿ Dₙ)`,
   whose Taylor series is the Magnus series (QD-31).
5. Cauchy: a function holomorphic on a disk has its Taylor series converging on the disk;
   uniqueness of power series identifies that series with the Magnus series.
6. `exp (log (1 + X)) = 1 + X` for `‖X‖ < 1` (the path `s ↦ exp(-log(1+sX)) (1+sX)` has zero
   derivative; all terms are power series in `X` and commute). Hence `exp ∘ L = U` near `z = 0`,
   and the identity theorem on the connected disk gives `exp (L z) = U z` on the whole disk.

Not covered: real (non-complexified) matrices with the real operator norm are covered only
after embedding into the complex space (not formalized here); integrable but discontinuous
generators; infinite-dimensional Hilbert spaces (spectrum versus eigenvalues); sharpness of π.

The two lemmas `magnus_coupling_spectrum_avoids_nonpositive` and `magnus_resolvent_segment_isUnit`
are GPT-6.2 Sol medium code restored verbatim; the rest of the module is Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped Nat ENNReal NNReal unitInterval

namespace Coelestis.QuantumDynamics

section Real

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

omit [CompleteSpace B] in
/-- Reflection of time: the ordered coefficients at negative time are those of the
reflected generator `v ↦ -A(-v)` at positive time. -/
theorem dysonOrderedTerm_neg (A : ℝ → B) (n : ℕ) (s : ℝ) :
    dysonOrderedTerm A n (-s) = dysonOrderedTerm (fun v => -A (-v)) n s := by
  sorry

/-- The summed ordered Dyson series solves `U' = A U` at every real time. -/
theorem dysonEvolution_hasDerivAt_all [NormOneClass B] (A : ℝ → B) (hA : Continuous A)
    (t : ℝ) : HasDerivAt (dysonEvolution A) (A t * dysonEvolution A t) t := by
  sorry

end Real

section Coupling

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B]

omit [CompleteSpace B] [NormOneClass B] in
/-- A complex coupling multiplies the `n`-th ordered coefficient by `zⁿ`. -/
theorem dysonOrderedTerm_smul (A : ℝ → B) (z : ℂ) (n : ℕ) (s : ℝ) :
    dysonOrderedTerm (fun u => z • A u) n s = z ^ n • dysonOrderedTerm A n s := by
  sorry

/-- The coupled propagator is one plus the sum of the coupling increment. -/
theorem dysonEvolution_smul_eq (A : ℝ → B) (hA : Continuous A) (t : ℝ) (ht : 0 ≤ t) (z : ℂ) :
    dysonEvolution (fun u => z • A u) t = 1 + (dysonCouplingIncrement A t).sum z := by
  sorry

end Coupling

section Logarithm

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B]

/-- Near the identity the resolvent integral is the logarithm series. -/
theorem magnusResolventIntegral_one_add (X : B) (hX : ‖X‖ < 1) :
    magnusResolventIntegral (1 + X) = NormedSpace.log (1 + X) := by
  sorry

/-- `exp ∘ log = id` near the identity: for `‖X‖ < 1`, `exp (log (1 + X)) = 1 + X`. -/
theorem exp_log_one_add (X : B) (hX : ‖X‖ < 1) :
    NormedSpace.exp (NormedSpace.log (1 + X)) = 1 + X := by
  sorry

end Logarithm

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Complex coupling preserves the negative-ray exclusion up to the factor `‖z‖` in the
integrated operator norm (applied on the underlying real Hilbert space).
Author: GPT-6.2 Sol medium (verbatim from the former `MagnusCouplingResolvent.lean`). -/
theorem magnus_coupling_spectrum_avoids_nonpositive (A P : ℝ → E →L[ℂ] E)
    (z : ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P ((z • A t) * P t) t)
    (hId : P 0 = 1)
    (hπ : ‖z‖ * (∫ t in 0..T, ‖A t‖) < Real.pi)
    (r : ℝ) (hr : r ≤ 0) :
    (r : ℂ) ∉ spectrum ℂ (P T) := by
  sorry

omit [FiniteDimensional ℂ E] in
/-- An operator with spectrum off the nonpositive real axis has an invertible
identity-to-operator segment, including its two endpoints.
Author: GPT-6.2 Sol medium (verbatim from the former `MagnusCouplingResolvent.lean`). -/
theorem magnus_resolvent_segment_isUnit (U : E →L[ℂ] E)
    (hSpectrum : ∀ r : ℝ, r ≤ 0 → (r : ℂ) ∉ spectrum ℂ U)
    (s : ℝ) (hs : s ∈ Icc 0 1) :
    IsUnit (1 + (s : ℂ) • (U - 1)) := by
  sorry

variable [Nontrivial E]

/-- Below the π bound the coupled propagator has an invertible identity segment. -/
theorem magnus_coupled_segment_isUnit (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (z : ℂ) (hz : ‖z‖ * magnusIntegratedNorm A t < Real.pi) (s : I) :
    IsUnit (1 + ((s : ℝ) : ℂ) • (dysonEvolution (fun u => z • A u) t - 1)) := by
  sorry

/-- **Magnus convergence below π.** For a continuous generator on a finite-dimensional
complex Hilbert space, on every disk of couplings with `r · ∫₀ᵗ ‖A‖ < π` the Magnus series
is the convergent Taylor expansion of the resolvent-integral logarithm of the propagator. -/
theorem hasFPowerSeriesOnBall_magnusCouplingSeries_pi (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (r : ℝ≥0) (hrPos : 0 < r)
    (hr : (r : ℝ) * magnusIntegratedNorm A t < Real.pi) :
    HasFPowerSeriesOnBall
      (fun z : ℂ => magnusResolventIntegral (dysonEvolution (fun u => z • A u) t))
      (magnusCouplingSeries A t) 0 r := by
  sorry

/-- The Magnus series has radius at least every `r` with `r · ∫₀ᵗ ‖A‖ < π`. -/
theorem magnusCouplingSeries_radius_ge_pi (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (r : ℝ≥0)
    (hr : (r : ℝ) * magnusIntegratedNorm A t < Real.pi) :
    (r : ℝ≥0∞) ≤ (magnusCouplingSeries A t).radius := by
  sorry

/-- The Magnus series converges absolutely whenever `‖z‖ · ∫₀ᵗ ‖A‖ < π`; at `z = 1`,
whenever `∫₀ᵗ ‖A‖ < π`. -/
theorem summable_norm_magnusCouplingSeries_pi (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (z : ℂ)
    (hz : ‖z‖ * magnusIntegratedNorm A t < Real.pi) :
    Summable fun n => ‖magnusCouplingSeries A t n (fun _ => z)‖ := by
  sorry

/-- On the π disk the exponential of the resolvent-integral logarithm recovers the propagator. -/
theorem exp_magnusResolventIntegral_pi (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (z : ℂ) (hz : ‖z‖ * magnusIntegratedNorm A t < Real.pi) :
    NormedSpace.exp (magnusResolventIntegral (dysonEvolution (fun u => z • A u) t)) =
      dysonEvolution (fun u => z • A u) t := by
  sorry

/-- **Magnus–Moan–Niesen, exponential form.** When `‖z‖ · ∫₀ᵗ ‖A‖ < π`, the exponential of the
sum of the Magnus series equals the propagator `U_z(t)` of `U' = z A U`, `U(0) = 1`. At `z = 1`:
`exp Ω(t) = Y(t)` whenever `∫₀ᵗ ‖A‖ < π`. -/
theorem exp_tsum_magnusCouplingSeries_pi (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (z : ℂ) (hz : ‖z‖ * magnusIntegratedNorm A t < Real.pi) :
    NormedSpace.exp (∑' n, magnusCouplingSeries A t n (fun _ => z)) =
      dysonEvolution (fun u => z • A u) t := by
  sorry

end Operator

end Coelestis.QuantumDynamics
