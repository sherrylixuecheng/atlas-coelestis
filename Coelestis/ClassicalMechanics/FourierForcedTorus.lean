import Mathlib

/-!
# CM-14 · Invariant graph for a finite nonresonant angular forcing

For H = ω·I + ∑ aₖ cos(k·θ), evaluate the periodic graph
Iⱼ = cⱼ − ∑ aₖ kⱼ cos(k·θ)/(k·ω) along θ = θ₀ + tω.
A quarter-period shift writes the correction as a sum of sine primitives.
Each mode contributes Hamilton's force after its frequency cancels.
The upper and lower bounds of the individual modes give a uniform
graph bound. The frequencies are fixed and independent of action.
-/

set_option autoImplicit false
open Set Filter Topology
namespace Coelestis.ClassicalMechanics

/-- Each action component along the graph solves Hamilton's equation. -/
theorem fourier_forced_torus_action {K : Type*} [Fintype K]
    (a k phase freq : K → ℝ) (hn : ∀ i, freq i ≠ 0) (c t : ℝ) :
    HasDerivAt (fun s => c - ∑ i, (a i * k i / freq i) * Real.cos (phase i + s * freq i))
      (∑ i, a i * k i * Real.sin (phase i + t * freq i)) t := by
  let mode (i : K) (s : ℝ) :=
    (a i * k i / freq i) * Real.sin (phase i + s * freq i - Real.pi / 2)
  have hMode (i : K) : HasDerivAt (mode i)
      (a i * k i * Real.sin (phase i + t * freq i)) t := by
    have hPhase :=
      (((hasDerivAt_id' t).mul_const (freq i)).const_add (phase i)).sub_const (Real.pi / 2)
    apply (hPhase.sin.const_mul (a i * k i / freq i)).congr_deriv
    rw [Real.cos_sub_pi_div_two]
    calc
      _ = ((a i * k i / freq i) * freq i) * Real.sin (phase i + t * freq i) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (hn i)]
  have hSum := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hMode i)).const_add c
  have hRewrite : (fun s => c + ∑ i, mode i s) =
      (fun s => c - ∑ i, (a i * k i / freq i) * Real.cos (phase i + s * freq i)) := by
    funext s
    simp only [mode, Real.sin_sub_pi_div_two, mul_neg, Finset.sum_neg_distrib]
    exact (sub_eq_add_neg c _).symm
  rw [← hRewrite]
  exact hSum

/-- The displacement is uniformly controlled by a weighted divisor sum. -/
theorem fourier_forced_torus_bound {K : Type*} [Fintype K]
    (a k phase freq : K → ℝ) (c t : ℝ) :
    |(c - ∑ i, (a i * k i / freq i) * Real.cos (phase i + t * freq i)) - c| ≤
      ∑ i, |a i * k i| / |freq i| := by
  let mode (i : K) := (a i * k i / freq i) * Real.cos (phase i + t * freq i)
  let bound (i : K) := |a i * k i| / |freq i|
  have hTerm (i : K) : -bound i ≤ mode i ∧ mode i ≤ bound i := by
    apply abs_le.mp
    change |(a i * k i / freq i) * Real.cos (phase i + t * freq i)| ≤ bound i
    rw [abs_mul, abs_div]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hLower : -(∑ i, bound i) ≤ ∑ i, mode i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => (hTerm i).1
  have hUpper : (∑ i, mode i) ≤ ∑ i, bound i :=
    Finset.sum_le_sum fun i _ => (hTerm i).2
  change |c - (∑ i, mode i) - c| ≤ ∑ i, bound i
  rw [show c - (∑ i, mode i) - c = -(∑ i, mode i) by ring, abs_neg]
  exact abs_le.2 ⟨hLower, hUpper⟩

/-- With vanishing forcing amplitudes the forced graph stays at its base action. -/
theorem fourier_forced_torus_zero_amplitude {K : Type*} [Fintype K]
    (k phase freq : K → ℝ) (c t : ℝ) :
    c - ∑ i, (0 * k i / freq i) * Real.cos (phase i + t * freq i) = c := by
  simp

end Coelestis.ClassicalMechanics
