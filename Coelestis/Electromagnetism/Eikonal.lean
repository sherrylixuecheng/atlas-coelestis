import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Eikonal equation from the scalar Helmholtz equation (EL-15)

In Cartesian coordinates on ℝᵈ, take a scalar monochromatic field
`uₖ(x) = A(x) exp(i k S(x))`, with real phase `S`, complex amplitude `A`, real
refractive index `n`, and vacuum wavenumber `k`. The amplitude, phase and index are
independent of `k`. At the observation point, the amplitude and phase are twice
continuously differentiable on each coordinate line through the point.

Twice differentiating the ansatz gives terms of orders `k²`, `k`, and `1`.
Removing the phase and dividing the Helmholtz residual by `k²` leaves a pointwise
limit `A(x) (n(x)² - ∑ⱼ (∂ⱼ S(x))²)` as `k → +∞`. Where the amplitude is nonzero,
vanishing of the normalized residual in the limit is equivalent to the eikonal
equation. The scalar Helmholtz model is the starting point. Frequency-dependent
amplitudes, construction of solutions and behavior at caustics are outside this model.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators

namespace Coelestis.Electromagnetism

/-- The scalar amplitude–phase ansatz at vacuum wavenumber `k`. -/
noncomputable def eikonalWave {d : ℕ} (A : (Fin d → ℝ) → ℂ) (S : (Fin d → ℝ) → ℝ)
    (k : ℝ) (x : Fin d → ℝ) : ℂ :=
  A x * Complex.exp (Complex.I * (k : ℂ) * (S x : ℂ))

/-- The sum of squared Cartesian line derivatives of the phase. For a differentiable
phase this is the squared Euclidean norm of its gradient. -/
noncomputable def eikonalGradientSq {d : ℕ} (S : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j, (deriv (fun t ↦ S (Function.update x j t)) (x j)) ^ 2

/-- The Helmholtz residual `Δuₖ + k² n² uₖ`, scaled by `k⁻²` and demodulated
by the inverse phase factor. The Cartesian Laplacian is the sum of second line derivatives. -/
noncomputable def eikonalResidual {d : ℕ} (A : (Fin d → ℝ) → ℂ)
    (S n : (Fin d → ℝ) → ℝ) (k : ℝ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (k : ℂ) * (S x : ℂ))) *
    (((k⁻¹ : ℝ) : ℂ) ^ 2 *
      (∑ j, deriv (deriv (fun t ↦ eikonalWave A S k (Function.update x j t))) (x j)) +
      (n x : ℂ) ^ 2 * eikonalWave A S k x)

private theorem deriv_deriv_amplitudePhase (A : ℝ → ℂ) (S : ℝ → ℝ) (c : ℂ)
    (hA : ContDiff ℝ 2 A) (hS : ContDiff ℝ 2 S) (x : ℝ) :
    deriv (deriv (fun t ↦ A t * Complex.exp (c * (S t : ℂ)))) x =
      Complex.exp (c * (S x : ℂ)) *
        (deriv (deriv A) x +
          c * (2 * deriv A x * (↑(deriv S x) : ℂ) + A x * (↑(deriv (deriv S) x) : ℂ)) +
          c ^ 2 * A x * (↑(deriv S x) : ℂ) ^ 2) := by
  have hAd := hA.differentiable (by norm_num)
  have hSd := hS.differentiable (by norm_num)
  have hExp (t : ℝ) :=
    (((hSd t).hasDerivAt.ofReal_comp).const_mul c).cexp
  have hFirst : deriv (fun t ↦ A t * Complex.exp (c * (S t : ℂ))) =
      fun t ↦ deriv A t * Complex.exp (c * (S t : ℂ)) +
        A t * (Complex.exp (c * (S t : ℂ)) * (c * (↑(deriv S t) : ℂ))) := by
    funext t
    exact ((hAd t).hasDerivAt.mul (hExp t)).deriv
  rw [hFirst]
  have hA₂ := (hA.differentiable_deriv_two x).hasDerivAt
  have hS₂ := (hS.differentiable_deriv_two x).hasDerivAt.ofReal_comp.const_mul c
  have hSecond := ((hA₂.mul (hExp x)).add ((hAd x).hasDerivAt.mul ((hExp x).mul hS₂))).deriv
  change deriv (fun t ↦ deriv A t * Complex.exp (c * (S t : ℂ)) +
    A t * (Complex.exp (c * (S t : ℂ)) * (c * ↑(deriv S t)))) x = _ at hSecond
  rw [hSecond]
  simp only [Pi.mul_apply]
  ring

/-- The demodulated, normalized Helmholtz residual converges to the amplitude times
the eikonal defect in the short-wavelength limit. -/
theorem tendsto_eikonalResidual {d : ℕ} (A : (Fin d → ℝ) → ℂ)
    (S n : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hA : ∀ j : Fin d, ContDiff ℝ 2 (fun t ↦ A (Function.update x j t)))
    (hS : ∀ j : Fin d, ContDiff ℝ 2 (fun t ↦ S (Function.update x j t))) :
    Tendsto (fun k ↦ eikonalResidual A S n k x) atTop
      (𝓝 (A x * (((n x) ^ 2 - eikonalGradientSq S x : ℝ) : ℂ))) := by
  let a := fun (j : Fin d) t ↦ A (Function.update x j t)
  let s := fun (j : Fin d) t ↦ S (Function.update x j t)
  let second := ∑ j, deriv (deriv (a j)) (x j)
  let first := ∑ j, Complex.I *
    (2 * deriv (a j) (x j) * (↑(deriv (s j) (x j)) : ℂ) +
      A x * (↑(deriv (deriv (s j)) (x j)) : ℂ))
  let defect := A x * (((n x) ^ 2 - eikonalGradientSq S x : ℝ) : ℂ)
  have hExpand (k : ℝ) (hNonzero : k ≠ 0) :
      eikonalResidual A S n k x =
        ((k⁻¹ : ℝ) : ℂ) ^ 2 * second + ((k⁻¹ : ℝ) : ℂ) * first + defect := by
    set c : ℂ := Complex.I * (k : ℂ) with hc
    set p : ℂ := Complex.exp (c * (S x : ℂ)) with hp
    have hpNonzero : p ≠ 0 := Complex.exp_ne_zero _
    have hLine (j : Fin d) :
        deriv (deriv (fun t ↦ eikonalWave A S k (Function.update x j t))) (x j) =
          p * (deriv (deriv (a j)) (x j) +
            c * (2 * deriv (a j) (x j) * (↑(deriv (s j) (x j)) : ℂ) +
              A x * (↑(deriv (deriv (s j)) (x j)) : ℂ)) +
            c ^ 2 * A x * (↑(deriv (s j) (x j)) : ℂ) ^ 2) := by
      simpa only [a, s, eikonalWave, ← hc, Function.update_eq_self, ← hp] using
        deriv_deriv_amplitudePhase (a j) (s j) c (hA j) (hS j) (x j)
    unfold eikonalResidual
    simp_rw [hLine, ← Finset.mul_sum, eikonalWave, ← hc, ← hp, Complex.exp_neg]
    have hCancel (z w : ℂ) : p⁻¹ * (z * (p * w) + (n x : ℂ) ^ 2 * (A x * p)) =
        z * w + (n x : ℂ) ^ 2 * A x := by
      field_simp
    rw [hCancel]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, second, first, defect,
      eikonalGradientSq, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_sum,
      Complex.ofReal_inv, hc, mul_pow, Complex.I_sq]
    have hk : (k : ℂ) ≠ 0 := by exact_mod_cast hNonzero
    field_simp
    ring
  have hInv : Tendsto (fun k : ℝ ↦ ((k⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero)
  have hPolynomial : Tendsto
      (fun k : ℝ ↦ ((k⁻¹ : ℝ) : ℂ) ^ 2 * second + ((k⁻¹ : ℝ) : ℂ) * first + defect)
      atTop (𝓝 defect) := by
    simpa using (((hInv.pow 2).mul_const second).add (hInv.mul_const first)).add_const defect
  apply hPolynomial.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  exact (hExpand k hk.ne').symm

/-- At a point of nonzero amplitude, the scaled Helmholtz residual tends to zero
if and only if the phase satisfies the eikonal equation. -/
theorem eikonal_of_shortWavelength_iff {d : ℕ} (A : (Fin d → ℝ) → ℂ)
    (S n : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hA : ∀ j : Fin d, ContDiff ℝ 2 (fun t ↦ A (Function.update x j t)))
    (hS : ∀ j : Fin d, ContDiff ℝ 2 (fun t ↦ S (Function.update x j t)))
    (hNonzero : A x ≠ 0) :
    Tendsto (fun k ↦ eikonalResidual A S n k x) atTop (𝓝 0) ↔
      eikonalGradientSq S x = (n x) ^ 2 := by
  have hLimit := tendsto_eikonalResidual A S n x hA hS
  constructor
  · intro hZero
    have hDefect := tendsto_nhds_unique hLimit hZero
    rcases mul_eq_zero.mp hDefect with hAZero | hDifference
    · exact (hNonzero hAZero).elim
    · exact (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hDifference)).symm
  · intro hEikonal
    simpa [hEikonal] using hLimit

end Coelestis.Electromagnetism
