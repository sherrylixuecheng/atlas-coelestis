import Coelestis.QuantumFieldTheory.LatticeWardEndpoint

/-!
# QF-33 · Ward identity under finite Wilson-weighted averaging

A finite ensemble of hopping kernels has a strictly positive partition sum
when the weight is the exponential of a sum of real closed-loop amplitudes.
Changing every configuration by a local U(1) phase preserves the interacting
weight and changes a normalized open-path insertion only by its endpoint phase.
The resulting infinitesimal identity includes the variation of the weight and
normalization. A continuum limit and the QED vertex are separate.
-/

set_option autoImplicit false

open Complex
open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

/-- Boltzmann weight for the specified list of closed paths. -/
noncomputable def wardWilsonWeight {ι : Type*} (β : ℝ)
    (loops : List (ι × List ι)) (K : ι → ι → ℂ) : ℝ :=
  Real.exp (β * (loops.map fun p => (wardPathAmplitude K p.1 p.1 p.2).re).sum)

/-- Normalized open-path insertion in the finite Wilson-weighted ensemble. -/
noncomputable def wardWilsonAverage {ι σ : Type*} [Fintype σ]
    (β : ℝ) (loops : List (ι × List ι)) (K : σ → ι → ι → ℂ) (i j : ι)
    (path : List ι) : ℂ :=
  (∑ s, (wardWilsonWeight β loops (K s) : ℂ) * wardPathAmplitude (K s) i j path) /
    ((∑ s, wardWilsonWeight β loops (K s) : ℝ) : ℂ)

/-- A nonempty ensemble has a nonzero normalization at any real coupling. -/
theorem ward_wilson_partition_pos {ι σ : Type*} [Fintype σ] [Nonempty σ]
    (β : ℝ) (loops : List (ι × List ι)) (K : σ → ι → ι → ℂ) :
    0 < ∑ s, wardWilsonWeight β loops (K s) := by
  classical
  exact Finset.sum_pos (fun s _ => Real.exp_pos _) Finset.univ_nonempty

/-- The closed-loop interaction is exactly invariant, even when loops revisit sites. -/
theorem ward_wilson_weight_invariant {ι : Type*} (β : ℝ)
    (loops : List (ι × List ι)) (K : ι → ι → ℂ) (θ : ι → ℝ) (t : ℝ) :
    wardWilsonWeight β loops (wardGaugeHop K θ t) = wardWilsonWeight β loops K := by
  simp [wardWilsonWeight, ward_path_gauge_covariance]

/-- Finite interacting open-path expectations retain exact endpoint covariance. -/
theorem ward_wilson_average_covariant {ι σ : Type*} [Fintype σ]
    (β : ℝ) (loops : List (ι × List ι)) (K : σ → ι → ι → ℂ) (θ : ι → ℝ)
    (t : ℝ) (i j : ι) (path : List ι) :
    wardWilsonAverage β loops (fun s => wardGaugeHop (K s) θ t) i j path =
      Complex.exp ((t : ℂ) * I * ((θ i : ℂ) - θ j)) *
        wardWilsonAverage β loops K i j path := by
  unfold wardWilsonAverage
  simp only [ward_wilson_weight_invariant, ward_path_gauge_covariance]
  rw [← mul_div_assoc, Finset.mul_sum]
  refine congrArg (fun z : ℂ => z / ((∑ s, wardWilsonWeight β loops (K s) : ℝ) : ℂ))
    (Finset.sum_congr rfl fun s _ => ?_)
  apply mul_left_comm

/-- The normalized interacting insertion obeys the endpoint Ward identity. -/
theorem ward_wilson_average_derivative {ι σ : Type*} [Fintype σ]
    (β : ℝ) (loops : List (ι × List ι)) (K : σ → ι → ι → ℂ) (θ : ι → ℝ)
    (i j : ι) (path : List ι) :
    HasDerivAt (fun t : ℝ => wardWilsonAverage β loops
      (fun s => wardGaugeHop (K s) θ t) i j path)
      ((I * ((θ i : ℂ) - θ j)) * wardWilsonAverage β loops K i j path) 0 := by
  let d : ℂ := I * ((θ i : ℂ) - θ j)
  have hReal : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa only [Complex.real_smul, mul_one, id_eq, Complex.ofReal_one] using
      (hasDerivAt_id' (0 : ℝ)).smul_const (1 : ℂ)
  have hPhase : HasDerivAt (fun t : ℝ => (t : ℂ) * d) d 0 := by
    simpa using hReal.mul_const d
  simpa only [ward_wilson_average_covariant, mul_assoc, d, ofReal_zero,
    zero_mul, exp_zero, one_mul] using
      hPhase.cexp.mul_const (wardWilsonAverage β loops K i j path)

end Coelestis.QuantumFieldTheory
