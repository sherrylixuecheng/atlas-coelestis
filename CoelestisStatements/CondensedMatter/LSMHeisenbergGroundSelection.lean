import CoelestisStatements.CondensedMatter.LSMHeisenbergSymmetries

/-!
# CD-09 · Half filling and momentum of a simple Heisenberg ground state

Down-spin number splits the ring form into orthogonal configuration
sectors. A simple global ground ray occupies one sector. Global spin
flip sends that sector to its complementary sector, forcing half
filling, and translation leaves the probabilities unchanged. The
physical twist then gives a normalized orthogonal trial state with
energy excess at most 2π²J/N.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

noncomputable def lsmOccupationProjection {n : ℕ} (k : Fin (n + 2))
    (ψ : LSMSiteConfig n → ℂ) (σ : LSMSiteConfig n) : ℂ :=
  if lsmOccupation σ = k.val then ψ σ else 0

private theorem lsm_occ_bound {n : ℕ} (σ : LSMSiteConfig n) :
    lsmOccupation σ ≤ n + 1 := by
  sorry

private theorem lsm_occ_select {n : ℕ} (σ : LSMSiteConfig n) (a : ℝ) :
    (∑ k : Fin (n + 2), if lsmOccupation σ = k.val then a else 0) = a := by
  sorry

private theorem lsm_projection_norm {n : ℕ} (k : Fin (n + 2))
    (ψ : LSMSiteConfig n → ℂ) (σ : LSMSiteConfig n) :
    ‖lsmOccupationProjection k ψ σ‖ ^ 2 =
      if lsmOccupation σ = k.val then ‖ψ σ‖ ^ 2 else 0 := by
  sorry

theorem lsm_heisenberg_sector_decomposition {n : ℕ} (J : ℝ) (ψ : LSMSiteConfig n → ℂ) :
    (∑ k : Fin (n + 2), ∑ σ, ‖lsmOccupationProjection k ψ σ‖ ^ 2) =
      (∑ σ, ‖ψ σ‖ ^ 2) ∧
    (∑ k : Fin (n + 2), lsmHeisenbergRingEnergy J (lsmOccupationProjection k ψ)) =
      lsmHeisenbergRingEnergy J ψ := by
  sorry

theorem lsm_heisenberg_simple_ground_sector {n : ℕ} (J : ℝ)
    (ψ : LSMSiteConfig n → ℂ) (hNorm : ∑ σ, ‖ψ σ‖ ^ 2 = 1)
    (hGround : ∀ χ : LSMSiteConfig n → ℂ,
      lsmHeisenbergRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤ lsmHeisenbergRingEnergy J χ)
    (hSimple : ∀ χ : LSMSiteConfig n → ℂ,
      lsmHeisenbergRingEnergy J χ = lsmHeisenbergRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) →
        ∃ a : ℂ, χ = a • ψ) :
    (∀ σ, ψ σ ≠ 0 → 2 * lsmOccupation σ = n + 1) ∧
    (∀ σ, ‖ψ (lsmShift σ)‖ = ‖ψ σ‖) := by
  sorry

theorem lsm_heisenberg_simple_ground_excitation {n : ℕ} (hn : 0 < n) (J : ℝ) (hJ : 0 ≤ J)
    (ψ : LSMSiteConfig n → ℂ) (hNorm : ∑ σ, ‖ψ σ‖ ^ 2 = 1)
    (hGround : ∀ χ : LSMSiteConfig n → ℂ,
      lsmHeisenbergRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤ lsmHeisenbergRingEnergy J χ)
    (hSimple : ∀ χ : LSMSiteConfig n → ℂ,
      lsmHeisenbergRingEnergy J χ = lsmHeisenbergRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) →
        ∃ a : ℂ, χ = a • ψ) :
    ∃ χ : LSMSiteConfig n → ℂ,
      (∑ σ, ‖χ σ‖ ^ 2) = 1 ∧ (∑ σ, star (ψ σ) * χ σ) = 0 ∧
      lsmHeisenbergRingEnergy J χ - lsmHeisenbergRingEnergy J ψ ≤
        J * (2 * Real.pi ^ 2 / ((n + 1 : ℕ) : ℝ)) := by
  sorry

end Coelestis.CondensedMatter
