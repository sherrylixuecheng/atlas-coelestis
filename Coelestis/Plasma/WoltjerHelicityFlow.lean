import Coelestis.Plasma.WoltjerSpectral
import Mathlib

/-!
# PL-12 · Invariance along a finite curl-mode induction flow

In a fixed orthonormal basis of nonzero curl modes the ideal induction
equation projects to x' = diag(λ) K(t) x, where K is the skew matrix
of v × (·). The inverse curl weights cancel λ. Skew symmetry conserves
helicity and the spectral energy bound applies at all times. No
completeness or convergence of the Galerkin approximation is assumed.
-/

set_option autoImplicit false
namespace Coelestis.Plasma

variable {ι : Type*} [Fintype ι]

theorem woltjer_induction_helicity (w curlEigenvalue : ι → ℝ) (x : ℝ → ι → ℝ)
    (K : ℝ → ι → ι → ℝ) (hinv : ∀ i, w i * curlEigenvalue i = 1)
    (hskew : ∀ t i j, K t i j = - K t j i)
    (hflow : ∀ t i, HasDerivAt (fun u => x u i) (curlEigenvalue i * ∑ j, K t i j * x t j) t)
    (s t : ℝ) :
    (∑ i, w i * x t i ^ 2) = ∑ i, w i * x s i ^ 2 := by
  let H := fun u => ∑ i, w i * x u i ^ 2
  have hD (u : ℝ) : HasDerivAt H 0 u := by
    let A := fun i j => x u i * K u i j * x u j
    have ha (i j : ι) : A i j = -A j i := by
      unfold A
      rw [hskew u i j]
      ring
    have hz : (∑ i, ∑ j, A i j) = 0 := by
      have h : (∑ i, ∑ j, A i j) = -(∑ i, ∑ j, A i j) := by
        conv => rhs; rw [Finset.sum_comm]
        simp only [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ha i j
      linarith
    have hterm (i : ι) : HasDerivAt (fun v => w i * x v i ^ 2)
        (2 * ∑ j, A i j) u := by
      convert ((hflow u i).pow 2).const_mul (w i) using 1
      norm_num
      simp only [A, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      linear_combination -2 * x u i * K u i j * x u j * hinv i
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
    simpa [H, ← Finset.mul_sum, hz] using hsum
  exact is_const_of_deriv_eq_zero (fun u => (hD u).differentiableAt)
    (fun u => (hD u).deriv) t s

theorem woltjer_induction_energy (w curlEigenvalue : ι → ℝ) (x : ℝ → ι → ℝ)
    (K : ℝ → ι → ι → ℝ) (hinv : ∀ i, w i * curlEigenvalue i = 1)
    (hskew : ∀ t i j, K t i j = -K t j i)
    (hflow : ∀ t i, HasDerivAt (fun u => x u i) (curlEigenvalue i * ∑ j, K t i j * x t j) t)
    {L : ℝ} (hL : 0 < L) (hmax : ∀ i, w i ≤ L) (t : ℝ) :
    (∑ i, w i * x 0 i ^ 2) / L ≤ ∑ i, x t i ^ 2 := by
  rw [← woltjer_induction_helicity w curlEigenvalue x K hinv hskew hflow 0 t]
  exact (woltjer_finite_energy_bound w (x t) L hL hmax).1

end Coelestis.Plasma
