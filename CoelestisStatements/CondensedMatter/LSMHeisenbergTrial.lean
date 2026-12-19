import CoelestisStatements.CondensedMatter.LSMOrthogonality
import CoelestisStatements.CondensedMatter.LSMExchangePhase

/-!
# CD-09 · Explicit low-energy spin-half twist on a periodic chain

Use the spin-1/2 Heisenberg ring in the occupation basis. For a
normalized half-filled state whose configuration probabilities
are translation invariant, the two fundamental twists preserve
normalization and half filling, are orthogonal to the reference
state, and at least one costs at most 2π²J/N. Thus the orthogonal
variational gap above such a ground state has this upper bound.
Obtaining a half-filled reference ground state from the full
spin-sector spectrum is separate.
-/

set_option autoImplicit false
open scoped BigOperators ComplexConjugate

namespace Coelestis.CondensedMatter

abbrev LSMSiteConfig (n : ℕ) := Fin (n + 1) → Bool

def lsmSiteNext {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : i.val < n then ⟨i.val + 1, by omega⟩ else 0

def lsmBondSwap {n : ℕ} (i : Fin (n + 1)) : LSMSiteConfig n ≃ LSMSiteConfig n :=
  Equiv.piCongrLeft' (fun _ => Bool) (Equiv.swap i (lsmSiteNext i))

def lsmBondDownUp {n : ℕ} (i : Fin (n + 1)) : Finset (LSMSiteConfig n) :=
  Finset.univ.filter fun σ => σ i = true ∧ σ (lsmSiteNext i) = false

noncomputable def lsmHeisenbergRingEnergy {n : ℕ} (J : ℝ) (ψ : LSMSiteConfig n → ℂ) : ℝ :=
  J * ((∑ σ, ‖ψ σ‖ ^ 2 *
    ∑ i : Fin (n + 1), (if σ i = σ (lsmSiteNext i) then (1 : ℝ) else -1) / 4) +
    ∑ i : Fin (n + 1), (lsmOrientedHopping ψ (lsmBondSwap i) (lsmBondDownUp i)).re)

noncomputable def lsmHeisenbergTrial {n : ℕ} (t : ℝ) (ψ : LSMSiteConfig n → ℂ) :
    LSMSiteConfig n → ℂ :=
  fun σ => lsmTwistPhase (Complex.exp ((t : ℂ) * Complex.I)) σ * ψ σ

private theorem lsm_trial_norm_apply {n : ℕ} (t : ℝ) (ψ : LSMSiteConfig n → ℂ)
    (σ : LSMSiteConfig n) :
    ‖lsmHeisenbergTrial t ψ σ‖ = ‖ψ σ‖ := by
  sorry

private theorem lsm_trial_overlap {n : ℕ} (t : ℝ) (ψ : LSMSiteConfig n → ℂ)
    (hprob : ∀ σ, ‖ψ (lsmShift σ)‖ = ‖ψ σ‖)
    (hperiodic : (Complex.exp ((t : ℂ) * Complex.I)) ^ (n + 1) = 1)
    (hsign : ∀ σ, ψ σ ≠ 0 →
      (Complex.exp ((t : ℂ) * Complex.I)) ^ lsmOccupation σ = -1) :
    (∑ σ, star (ψ σ) * lsmHeisenbergTrial t ψ σ) = 0 := by
  sorry

private theorem lsm_trial_hopping {n : ℕ} (hn : 0 < n)
    (t : ℝ) (ψ : LSMSiteConfig n → ℂ)
    (hperiodic : (Complex.exp ((t : ℂ) * Complex.I)) ^ (n + 1) = 1)
    (i : Fin (n + 1)) :
    lsmOrientedHopping (lsmHeisenbergTrial t ψ) (lsmBondSwap i) (lsmBondDownUp i) =
      Complex.exp ((t : ℂ) * Complex.I) * lsmOrientedHopping ψ (lsmBondSwap i) (lsmBondDownUp i) := by
  sorry

theorem lsm_heisenberg_ring_trial {n : ℕ} (hn : 0 < n) (J : ℝ) (hJ : 0 ≤ J)
    (ψ : LSMSiteConfig n → ℂ) (hNorm : ∑ σ, ‖ψ σ‖ ^ 2 = 1)
    (hprob : ∀ σ, ‖ψ (lsmShift σ)‖ = ‖ψ σ‖)
    (hHalf : ∀ σ, ψ σ ≠ 0 → 2 * lsmOccupation σ = n + 1) :
    ∃ χ : LSMSiteConfig n → ℂ,
      (∑ σ, ‖χ σ‖ ^ 2) = 1 ∧
      (∀ σ, χ σ ≠ 0 → 2 * lsmOccupation σ = n + 1) ∧
      (∑ σ, star (ψ σ) * χ σ) = 0 ∧
      lsmHeisenbergRingEnergy J χ - lsmHeisenbergRingEnergy J ψ ≤
        J * (2 * Real.pi ^ 2 / ((n + 1 : ℕ) : ℝ)) := by
  sorry

/-- Rayleigh-quotient gap within the half-filled space, relative to a normalized reference. -/
noncomputable def lsmHeisenbergVariationalGap {n : ℕ} (J : ℝ)
    (ψ : LSMSiteConfig n → ℂ) : ℝ :=
  sInf {g : ℝ | ∃ χ : LSMSiteConfig n → ℂ, (∑ σ, ‖χ σ‖ ^ 2) = 1 ∧
    (∀ σ, χ σ ≠ 0 → 2 * lsmOccupation σ = n + 1) ∧
    (∑ σ, star (ψ σ) * χ σ) = 0 ∧
    g = lsmHeisenbergRingEnergy J χ - lsmHeisenbergRingEnergy J ψ}

theorem lsm_heisenberg_ring_variational_gap {n : ℕ} (hn : 0 < n) (J : ℝ) (hJ : 0 ≤ J)
    (ψ : LSMSiteConfig n → ℂ) (hNorm : ∑ σ, ‖ψ σ‖ ^ 2 = 1)
    (hprob : ∀ σ, ‖ψ (lsmShift σ)‖ = ‖ψ σ‖)
    (hHalf : ∀ σ, ψ σ ≠ 0 → 2 * lsmOccupation σ = n + 1)
    (hGround : ∀ χ : LSMSiteConfig n → ℂ, (∑ σ, ‖χ σ‖ ^ 2) = 1 →
      (∀ σ, χ σ ≠ 0 → 2 * lsmOccupation σ = n + 1) →
      lsmHeisenbergRingEnergy J ψ ≤ lsmHeisenbergRingEnergy J χ) :
    0 ≤ lsmHeisenbergVariationalGap J ψ ∧
      lsmHeisenbergVariationalGap J ψ ≤ J * (2 * Real.pi ^ 2 / ((n + 1 : ℕ) : ℝ)) := by
  sorry

end Coelestis.CondensedMatter
