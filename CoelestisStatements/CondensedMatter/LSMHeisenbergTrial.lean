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
  have h : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  simp [lsmHeisenbergTrial, lsmTwistPhase, norm_mul, norm_pow, h]

private theorem lsm_trial_overlap {n : ℕ} (t : ℝ) (ψ : LSMSiteConfig n → ℂ)
    (hprob : ∀ σ, ‖ψ (lsmShift σ)‖ = ‖ψ σ‖)
    (hperiodic : (Complex.exp ((t : ℂ) * Complex.I)) ^ (n + 1) = 1)
    (hsign : ∀ σ, ψ σ ≠ 0 →
      (Complex.exp ((t : ℂ) * Complex.I)) ^ lsmOccupation σ = -1) :
    (∑ σ, star (ψ σ) * lsmHeisenbergTrial t ψ σ) = 0 := by
  have he := lsmTwist_weighted_overlap_zero (Complex.exp ((t : ℂ) * Complex.I))
    (fun σ => ((‖ψ σ‖ ^ 2 : ℝ) : ℂ)) hperiodic
    (fun σ => by rw [hprob]) (fun σ h => hsign σ (by
      intro hz
      simp [hz] at h))
  convert he using 1
  apply Finset.sum_congr rfl
  intro σ _
  have hs : star (ψ σ) * ψ σ = ((‖ψ σ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    rfl
  rw [lsmHeisenbergTrial, mul_left_comm, hs, mul_comm]

private theorem lsm_trial_hopping {n : ℕ} (hn : 0 < n)
    (t : ℝ) (ψ : LSMSiteConfig n → ℂ)
    (hperiodic : (Complex.exp ((t : ℂ) * Complex.I)) ^ (n + 1) = 1)
    (i : Fin (n + 1)) :
    lsmOrientedHopping (lsmHeisenbergTrial t ψ) (lsmBondSwap i) (lsmBondDownUp i) =
      Complex.exp ((t : ℂ) * Complex.I) * lsmOrientedHopping ψ (lsmBondSwap i) (lsmBondDownUp i) := by
  let j := lsmSiteNext i
  let z := Complex.exp ((t : ℂ) * Complex.I)
  have hnext : j.val = i.val + 1 ∨ (i.val = n ∧ j.val = 0) := by
    unfold j lsmSiteNext
    split_ifs with h
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, rfl⟩
  have hne : i ≠ j := by
    intro he
    have hh := congrArg Fin.val he
    rcases hnext with h | ⟨hi, hj⟩ <;> omega
  unfold lsmOrientedHopping
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  have hm := (Finset.mem_filter.mp hσ).2
  change σ i = true ∧ σ j = false at hm
  let τ := lsmBondSwap i σ
  have hτ (k : Fin (n + 1)) : τ k = σ (Equiv.swap i j k) := rfl
  have hphase := lsm_exchange_phase_forward z hperiodic i j hne hnext σ τ hm.1 hm.2
    (by rw [hτ, Equiv.swap_apply_left]; exact hm.2)
    (by rw [hτ, Equiv.swap_apply_right]; exact hm.1)
    (fun k hi hj => by rw [hτ, Equiv.swap_apply_of_ne_of_ne hi hj])
  have hnphase : ‖lsmTwistPhase z σ‖ = 1 := by
    have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp, Complex.mul_re]
    simp [lsmTwistPhase, norm_pow, hz]
  have hu : star (lsmTwistPhase z σ) * lsmTwistPhase z σ = 1 := by
    have h := Complex.normSq_eq_conj_mul_self (z := lsmTwistPhase z σ)
    rw [← Complex.sq_norm, hnphase, one_pow, Complex.ofReal_one] at h
    exact h.symm
  change star (lsmTwistPhase z σ * ψ σ) * (lsmTwistPhase z τ * ψ τ) =
    z * (star (ψ σ) * ψ τ)
  rw [star_mul, hphase]
  calc
    _ = (star (lsmTwistPhase z σ) * lsmTwistPhase z σ) *
        (z * (star (ψ σ) * ψ τ)) := by ring
    _ = _ := by rw [hu, one_mul]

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
  let N := n + 1
  let t : ℝ := 2 * Real.pi / N
  let z (a : ℝ) := Complex.exp ((a : ℂ) * Complex.I)
  let E (a : ℝ) := ∑ i : Fin N, (z a * lsmOrientedHopping ψ
    (lsmBondSwap i) (lsmBondDownUp i)).re
  have hroot (k : ℕ) : z t ^ k = Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    dsimp [z]
    rw [← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  have hN : (N : ℝ) ≠ 0 := by
    dsimp [N]
    exact_mod_cast Nat.succ_ne_zero n
  have hfull : (N : ℝ) * t = 2 * Real.pi := by dsimp [t]; field_simp [hN] <;> ring
  have hper : z t ^ N = 1 := by
    rw [hroot, hfull]
    push_cast
    exact Complex.exp_two_pi_mul_I
  have hsign (σ : LSMSiteConfig n) (hs : ψ σ ≠ 0) : z t ^ lsmOccupation σ = -1 := by
    have he : (2 : ℝ) * (lsmOccupation σ : ℝ) = N := by exact_mod_cast hHalf σ hs
    have hm : (lsmOccupation σ : ℝ) * t = Real.pi := by
      have h := congrArg (fun x : ℝ => x * t) he
      rw [hfull] at h
      linarith
    rw [hroot, hm, Complex.exp_pi_mul_I]
  have hinv (k : ℕ) : z (-t) ^ k = (z t ^ k)⁻¹ := by
    simp [z, Complex.ofReal_neg, neg_mul, Complex.exp_neg, inv_pow]
  have hcost := lsm_twist_energy_normalized_exchange (show 0 < N by omega) ψ hNorm
    lsmBondSwap lsmBondDownUp
  change min (E t) (E (-t)) - E 0 ≤ 2 * Real.pi ^ 2 / (N : ℝ) at hcost
  obtain ⟨a, ha, hmin⟩ : ∃ a : ℝ, (a = t ∨ a = -t) ∧ E a = min (E t) (E (-t)) := by
    by_cases h : E t ≤ E (-t)
    · exact ⟨t, Or.inl rfl, (min_eq_left h).symm⟩
    · exact ⟨-t, Or.inr rfl, (min_eq_right (le_of_not_ge h)).symm⟩
  have hpa : z a ^ N = 1 := by
    rcases ha with rfl | rfl
    · exact hper
    · rw [hinv, hper, inv_one]
  have hsa (σ : LSMSiteConfig n) (hs : ψ σ ≠ 0) : z a ^ lsmOccupation σ = -1 := by
    rcases ha with rfl | rfl
    · exact hsign σ hs
    · rw [hinv, hsign σ hs, inv_neg, inv_one]
  refine ⟨lsmHeisenbergTrial a ψ, by simp only [lsm_trial_norm_apply, hNorm], ?_,
    lsm_trial_overlap a ψ hprob hpa hsa, ?_⟩
  · intro σ hs
    exact hHalf σ (by intro he; simp [lsmHeisenbergTrial, he] at hs)
  · have h0 : E 0 = ∑ i : Fin N,
        (lsmOrientedHopping ψ (lsmBondSwap i) (lsmBondDownUp i)).re := by simp [E, z]
    have he : lsmHeisenbergRingEnergy J (lsmHeisenbergTrial a ψ) - lsmHeisenbergRingEnergy J ψ =
        J * (E a - E 0) := by
      unfold lsmHeisenbergRingEnergy
      simp only [lsm_trial_norm_apply, lsm_trial_hopping hn a ψ hpa]
      rw [h0]
      dsimp [E, z]
      ring
    rw [he, hmin]
    exact mul_le_mul_of_nonneg_left hcost hJ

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
  obtain ⟨χ, hnχ, hfχ, hoχ, hbound⟩ := lsm_heisenberg_ring_trial hn J hJ ψ hNorm hprob hHalf
  let S : Set ℝ := {g | ∃ χ : LSMSiteConfig n → ℂ, (∑ σ, ‖χ σ‖ ^ 2) = 1 ∧
    (∀ σ, χ σ ≠ 0 → 2 * lsmOccupation σ = n + 1) ∧
    (∑ σ, star (ψ σ) * χ σ) = 0 ∧
    g = lsmHeisenbergRingEnergy J χ - lsmHeisenbergRingEnergy J ψ}
  have hm : lsmHeisenbergRingEnergy J χ - lsmHeisenbergRingEnergy J ψ ∈ S :=
    ⟨χ, hnχ, hfχ, hoχ, rfl⟩
  have hl (a : ℝ) (ha : a ∈ S) : 0 ≤ a := by
    obtain ⟨v, hnv, hfv, _, hv⟩ := ha
    rw [hv]
    exact sub_nonneg.mpr (hGround v hnv hfv)
  change 0 ≤ sInf S ∧ sInf S ≤ _
  exact ⟨le_csInf ⟨_, hm⟩ hl, (csInf_le ⟨0, hl⟩ hm).trans hbound⟩

end Coelestis.CondensedMatter
