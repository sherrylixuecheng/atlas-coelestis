import Coelestis.CondensedMatter.LSMHeisenbergTrial

/-! Tests for the explicit LSM twist on the spin-half Heisenberg ring (CD-09). -/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter.LSMHeisenbergTrialTest

open Coelestis.CondensedMatter

/-- The two-site singlet `(|↓↑⟩ - |↑↓⟩)/√2` in the occupation basis. -/
noncomputable def singlet : LSMSiteConfig 1 → ℂ := fun σ =>
  if σ 0 = σ 1 then 0 else if σ 0 then ((Real.sqrt 2)⁻¹ : ℝ) else -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

lemma univ_two_sites : (Finset.univ : Finset (LSMSiteConfig 1)) =
    {![false, false], ![false, true], ![true, false], ![true, true]} := by
  decide

/-- Sums over the four two-site configurations. -/
lemma sum_two_sites {M : Type*} [AddCommMonoid M] (f : LSMSiteConfig 1 → M) :
    ∑ σ, f σ = f ![false, false] + (f ![false, true] + (f ![true, false] + f ![true, true])) := by
  rw [univ_two_sites, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

/-- Known answer: on the two-site ring the next site of `0` is `1` and of `1` is `0`. -/
example : lsmSiteNext (0 : Fin 2) = 1 ∧ lsmSiteNext (1 : Fin 2) = 0 := by
  decide

lemma shift_two_sites : ∀ σ : LSMSiteConfig 1, lsmShift σ = ![σ 1, σ 0] := by
  decide

lemma singlet_norm : ∑ σ, ‖singlet σ‖ ^ 2 = 1 := by
  rw [sum_two_sites]
  simp [singlet, inv_pow, Real.sq_sqrt]
  norm_num

lemma singlet_prob : ∀ σ, ‖singlet (lsmShift σ)‖ = ‖singlet σ‖ := by
  intro σ
  rw [shift_two_sites]
  cases h0 : σ 0 <;> cases h1 : σ 1 <;> simp [singlet, h0, h1]

lemma half_two_sites : ∀ σ : LSMSiteConfig 1, σ 0 ≠ σ 1 → 2 * lsmOccupation σ = 1 + 1 := by
  decide

lemma singlet_half : ∀ σ, singlet σ ≠ 0 → 2 * lsmOccupation σ = 1 + 1 := by
  intro σ hσ
  refine half_two_sites σ fun hEq => hσ ?_
  simp [singlet, hEq]

/-- Witness: the singlet is normalized, has translation-invariant configuration
probabilities and lives at half filling, so the LSM twist with `J = 1` on the
two-site ring gives an orthogonal half-filled state within `2π²/2 = π²`. -/
example : ∃ χ : LSMSiteConfig 1 → ℂ,
      (∑ σ, ‖χ σ‖ ^ 2) = 1 ∧
      (∀ σ, χ σ ≠ 0 → 2 * lsmOccupation σ = 1 + 1) ∧
      (∑ σ, star (singlet σ) * χ σ) = 0 ∧
      lsmHeisenbergRingEnergy 1 χ - lsmHeisenbergRingEnergy 1 singlet ≤
        1 * (2 * Real.pi ^ 2 / ((1 + 1 : ℕ) : ℝ)) :=
  lsm_heisenberg_ring_trial (n := 1) (by norm_num) 1 (by norm_num) singlet
    singlet_norm singlet_prob singlet_half

/-- Known answer: the down-up bond sets and bond exchanges on the two-site ring. -/
example : lsmBondDownUp (n := 1) 0 = {![true, false]} ∧
    lsmBondDownUp (n := 1) 1 = {![false, true]} ∧
    lsmBondSwap (n := 1) 0 ![true, false] = ![false, true] ∧
    lsmBondSwap (n := 1) 1 ![false, true] = ![true, false] := by
  decide

/-- Known answer: the singlet on the two-site ring (two bonds between the same pair
of sites) has energy `2 · (-3/4) = -3/2` for `J = 1`. -/
example : lsmHeisenbergRingEnergy 1 singlet = -3 / 2 := by
  have hDU0 : lsmBondDownUp (n := 1) 0 = {![true, false]} := by decide
  have hDU1 : lsmBondDownUp (n := 1) 1 = {![false, true]} := by decide
  have hSw0 : lsmBondSwap (n := 1) 0 ![true, false] = ![false, true] := by decide
  have hSw1 : lsmBondSwap (n := 1) 1 ![false, true] = ![true, false] := by decide
  have hN0 : lsmSiteNext (0 : Fin 2) = 1 := by decide
  have hN1 : lsmSiteNext (1 : Fin 2) = 0 := by decide
  simp only [lsmHeisenbergRingEnergy, lsmOrientedHopping, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.succ_zero_eq_one, hDU0, hDU1, Finset.sum_singleton, hSw0, hSw1, hN0, hN1]
  rw [sum_two_sites]
  simp [singlet, inv_pow, Real.sq_sqrt]
  have hSq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith [hSq]

end Coelestis.CondensedMatter.LSMHeisenbergTrialTest
