import CoelestisStatements.Plasma.WoltjerSpectral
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
  sorry

theorem woltjer_induction_energy (w curlEigenvalue : ι → ℝ) (x : ℝ → ι → ℝ)
    (K : ℝ → ι → ι → ℝ) (hinv : ∀ i, w i * curlEigenvalue i = 1)
    (hskew : ∀ t i j, K t i j = -K t j i)
    (hflow : ∀ t i, HasDerivAt (fun u => x u i) (curlEigenvalue i * ∑ j, K t i j * x t j) t)
    {L : ℝ} (hL : 0 < L) (hmax : ∀ i, w i ≤ L) (t : ℝ) :
    (∑ i, w i * x 0 i ^ 2) / L ≤ ∑ i, x t i ^ 2 := by
  sorry

end Coelestis.Plasma
