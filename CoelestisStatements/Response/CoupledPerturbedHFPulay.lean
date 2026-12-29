import CoelestisStatements.MeanField.RoothaanHall

/-!
# RS-08 / MF-03 · Pulay correction for closed-shell Roothaan–Hall energy

In a finite possibly complex AO basis with variable overlap, the electronic
closed-shell energy derivative contains explicit one- and two-electron
integral terms and the energy-weighted overlap correction. The occupied
coefficient curve is given and overlap-normalized locally. Its self-consistent
Fock equation is used at the reference parameter.

The proof differentiates the AO energy and the overlap normalization,
then uses the Roothaan–Hall equation to cancel the coefficient derivative.
The integral and overlap derivatives are inputs. The result concerns
electronic energy alone.
-/

set_option autoImplicit false

open Filter Matrix Coelestis.MeanField
open scoped Matrix Topology

namespace Coelestis.Response

variable {ao occ : Type*} [Fintype ao] [Fintype occ] [DecidableEq occ]

/-- Electronic energy derivative on an overlap-normalized closed-shell
orbital curve that solves the self-consistent equations at the reference. -/
theorem closedShellEnergy_hasDerivAt_pulay
    (S h : ℝ → Matrix ao ao ℂ) (g : ℝ → ao → ao → ao → ao → ℂ)
    (C : ℝ → Matrix ao occ ℂ) (Λ : Matrix occ occ ℂ) (t₀ : ℝ)
    (dS dh : Matrix ao ao ℂ) (dg : ao → ao → ao → ao → ℂ)
    (dC : Matrix ao occ ℂ)
    (hS : ∀ p q, HasDerivAt (fun t => S t p q) (dS p q) t₀)
    (hh : ∀ p q, HasDerivAt (fun t => h t p q) (dh p q) t₀)
    (hg : ∀ p q r s, HasDerivAt (fun t => g t p q r s) (dg p q r s) t₀)
    (hC : ∀ p i, HasDerivAt (fun t => C t p i) (dC p i) t₀)
    (hMetric : (S t₀).IsHermitian) (hOneBody : (h t₀).IsHermitian)
    (hPair : ∀ p q r s, g t₀ p q r s = g t₀ r s p q)
    (hConj : ∀ p q r s, star (g t₀ p q r s) = g t₀ q p s r)
    (hΛ : Λ.IsHermitian)
    (hNormalized : ∀ᶠ t in 𝓝 t₀, (C t)ᴴ * S t * C t = 1)
    (hStationary :
      closedShellFock (h t₀) (g t₀) (C t₀ * (C t₀)ᴴ) * C t₀ = S t₀ * C t₀ * Λ) :
    let P₀ := C t₀ * (C t₀)ᴴ
    let W₀ := C t₀ * Λ * (C t₀)ᴴ
    HasDerivAt (fun t => closedShellEnergy (h t) (g t) (C t * (C t)ᴴ))
      ((((2 : ℂ) • dh + closedShellTwoElectron dg P₀) * P₀).trace.re -
        2 * (W₀ * dS).trace.re) t₀ := by
  sorry

end Coelestis.Response
