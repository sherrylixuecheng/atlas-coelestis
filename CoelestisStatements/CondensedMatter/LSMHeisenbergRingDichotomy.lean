import CoelestisStatements.CondensedMatter.LSMHeisenbergGroundSelection

/-!
# CD-09 · Finite variational Lieb–Schultz–Mattis dichotomy

The spin-half ring energy is a continuous quadratic form, so
a normalized minimizer exists in finite dimension. A
nonsimple ground ray gives a second ground vector. For a
simple ground ray, occupation decomposition, spin flip and
translation give the hypotheses of the explicit orthogonal
twist and its 2π²J/N energy bound. The result is stated via
the Rayleigh form and needs no assumed ground momentum or filling.
-/

set_option autoImplicit false
open Set Metric WithLp
open scoped BigOperators

namespace Coelestis.CondensedMatter

private theorem lsm_ring_real_scale {n : ℕ} (J a : ℝ) (ψ : LSMSiteConfig n → ℂ) :
    lsmHeisenbergRingEnergy J (fun σ => (a : ℂ) * ψ σ) =
      a ^ 2 * lsmHeisenbergRingEnergy J ψ := by
  sorry

theorem lsm_heisenberg_ring_ground_exists {n : ℕ} (J : ℝ) :
    ∃ ψ : LSMSiteConfig n → ℂ,
      (∑ σ, ‖ψ σ‖ ^ 2) = 1 ∧
      ∀ χ : LSMSiteConfig n → ℂ,
        lsmHeisenbergRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤ lsmHeisenbergRingEnergy J χ := by
  sorry

theorem lsm_heisenberg_ring_dichotomy {n : ℕ} (hn : 0 < n) (J : ℝ) (hJ : 0 ≤ J) :
    ∃ ψ : LSMSiteConfig n → ℂ, (∑ σ, ‖ψ σ‖ ^ 2) = 1 ∧
      (∀ χ : LSMSiteConfig n → ℂ, lsmHeisenbergRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤
        lsmHeisenbergRingEnergy J χ) ∧
      ((∃ χ : LSMSiteConfig n → ℂ,
        lsmHeisenbergRingEnergy J χ = lsmHeisenbergRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ∧
        ∀ a : ℂ, χ ≠ a • ψ) ∨
       (∃ χ : LSMSiteConfig n → ℂ, (∑ σ, ‖χ σ‖ ^ 2) = 1 ∧
        (∑ σ, star (ψ σ) * χ σ) = 0 ∧
        lsmHeisenbergRingEnergy J χ - lsmHeisenbergRingEnergy J ψ ≤
          J * (2 * Real.pi ^ 2 / ((n + 1 : ℕ) : ℝ)))) := by
  sorry

end Coelestis.CondensedMatter
