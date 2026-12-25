import Coelestis.CondensedMatter.LSMHeisenbergRingDichotomy

/-! # CD-09 · LSM dichotomy on the two-site ring

Witness (W): `lsm_heisenberg_ring_dichotomy` at `n = 1` (two sites) and antiferromagnetic
coupling `J = 1`, which meets `0 < n` and `0 ≤ J`; the ground-state existence theorem is
applied at the same size.

Known answer (K): the fully polarized state `|↑↑⟩` has ring energy `J (n + 1)/4 = 1/2` at
`J = 1` — every bond is satisfied ferromagnetically and no flip-flop term acts on it.
-/

open Coelestis.CondensedMatter
open scoped BigOperators

/-- The fully polarized basis state `|↑↑⟩` on the two-site ring. -/
private noncomputable def lsmTestPolarized : LSMSiteConfig 1 → ℂ :=
  fun σ => if σ = fun _ => true then 1 else 0

-- Known answer: the polarized state has energy `1/2` at `J = 1`.
example : lsmHeisenbergRingEnergy 1 lsmTestPolarized = 1 / 2 := by
  have hhop : ∀ i : Fin 2,
      lsmOrientedHopping lsmTestPolarized (lsmBondSwap i) (lsmBondDownUp i) = 0 := by
    intro i
    unfold lsmOrientedHopping
    apply Finset.sum_eq_zero
    intro σ hσ
    have hne : σ ≠ fun _ => true := by
      intro h
      simp [lsmBondDownUp, h] at hσ
    simp [lsmTestPolarized, hne]
  have hdiag : (∑ σ : LSMSiteConfig 1, ‖lsmTestPolarized σ‖ ^ 2 *
      ∑ i : Fin 2, (if σ i = σ (lsmSiteNext i) then (1 : ℝ) else -1) / 4) = 1 / 2 := by
    rw [Finset.sum_eq_single (fun _ => true)]
    · simp [lsmTestPolarized]; norm_num
    · intro σ _ hσ
      simp [lsmTestPolarized, hσ]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold lsmHeisenbergRingEnergy
  simp only [hhop, Complex.zero_re, Finset.sum_const_zero, add_zero, one_mul]
  exact hdiag

-- Witness: the dichotomy at two sites and `J = 1`.
example : ∃ ψ : LSMSiteConfig 1 → ℂ, (∑ σ, ‖ψ σ‖ ^ 2) = 1 ∧
      (∀ χ : LSMSiteConfig 1 → ℂ, lsmHeisenbergRingEnergy 1 ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤
        lsmHeisenbergRingEnergy 1 χ) ∧
      ((∃ χ : LSMSiteConfig 1 → ℂ,
        lsmHeisenbergRingEnergy 1 χ = lsmHeisenbergRingEnergy 1 ψ * (∑ σ, ‖χ σ‖ ^ 2) ∧
        ∀ a : ℂ, χ ≠ a • ψ) ∨
       (∃ χ : LSMSiteConfig 1 → ℂ, (∑ σ, ‖χ σ‖ ^ 2) = 1 ∧
        (∑ σ, star (ψ σ) * χ σ) = 0 ∧
        lsmHeisenbergRingEnergy 1 χ - lsmHeisenbergRingEnergy 1 ψ ≤
          1 * (2 * Real.pi ^ 2 / ((1 + 1 : ℕ) : ℝ)))) :=
  lsm_heisenberg_ring_dichotomy (n := 1) (by norm_num) 1 (by norm_num)

-- Witness: a normalized ground state exists on the two-site ring at `J = 1`.
example :
    ∃ ψ : LSMSiteConfig 1 → ℂ, (∑ σ, ‖ψ σ‖ ^ 2) = 1 ∧
      ∀ χ : LSMSiteConfig 1 → ℂ, lsmHeisenbergRingEnergy 1 ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤
        lsmHeisenbergRingEnergy 1 χ :=
  lsm_heisenberg_ring_ground_exists 1
