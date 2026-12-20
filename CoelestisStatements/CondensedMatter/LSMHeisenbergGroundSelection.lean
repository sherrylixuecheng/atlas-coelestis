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
  have h : (∑ i, if σ i then 1 else 0) ≤ ∑ _ : Fin (n + 1), (1 : ℕ) :=
    Finset.sum_le_sum (fun i _ => by split_ifs <;> decide)
  simpa [lsmOccupation] using h

private theorem lsm_occ_select {n : ℕ} (σ : LSMSiteConfig n) (a : ℝ) :
    (∑ k : Fin (n + 2), if lsmOccupation σ = k.val then a else 0) = a := by
  let k₀ : Fin (n + 2) := ⟨lsmOccupation σ, Nat.lt_succ_of_le (lsm_occ_bound σ)⟩
  rw [Finset.sum_eq_single k₀]
  · simp [k₀]
  · intro k _ hk
    have he : lsmOccupation σ ≠ k.val := fun h => hk (Fin.ext h.symm)
    simp [he]
  · simp

private theorem lsm_projection_norm {n : ℕ} (k : Fin (n + 2))
    (ψ : LSMSiteConfig n → ℂ) (σ : LSMSiteConfig n) :
    ‖lsmOccupationProjection k ψ σ‖ ^ 2 =
      if lsmOccupation σ = k.val then ‖ψ σ‖ ^ 2 else 0 := by
  by_cases h : lsmOccupation σ = k.val <;> simp [lsmOccupationProjection, h]

theorem lsm_heisenberg_sector_decomposition {n : ℕ} (J : ℝ) (ψ : LSMSiteConfig n → ℂ) :
    (∑ k : Fin (n + 2), ∑ σ, ‖lsmOccupationProjection k ψ σ‖ ^ 2) =
      (∑ σ, ‖ψ σ‖ ^ 2) ∧
    (∑ k : Fin (n + 2), lsmHeisenbergRingEnergy J (lsmOccupationProjection k ψ)) =
      lsmHeisenbergRingEnergy J ψ := by
  constructor
  · rw [Finset.sum_comm]
    simp only [lsm_projection_norm, lsm_occ_select]
  · unfold lsmHeisenbergRingEnergy
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      rw [← Finset.sum_mul]
      simp only [lsm_projection_norm, lsm_occ_select]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [lsm_hopping_as_indicator]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      by_cases ho : σ i = true ∧ σ (lsmSiteNext i) = false
      · simp only [ho, true_and, if_true]
        have hp (k : Fin (n + 2)) :
            (star (lsmOccupationProjection k ψ σ) *
              lsmOccupationProjection k ψ (lsmBondSwap i σ)).re =
              if lsmOccupation σ = k.val then (star (ψ σ) * ψ (lsmBondSwap i σ)).re else 0 := by
          unfold lsmOccupationProjection
          rw [lsm_bondSwap_occupation]
          split_ifs <;> simp
        simp only [hp, lsm_occ_select]
      · simp [ho]

theorem lsm_heisenberg_simple_ground_sector {n : ℕ} (J : ℝ)
    (ψ : LSMSiteConfig n → ℂ) (hNorm : ∑ σ, ‖ψ σ‖ ^ 2 = 1)
    (hGround : ∀ χ : LSMSiteConfig n → ℂ,
      lsmHeisenbergRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤ lsmHeisenbergRingEnergy J χ)
    (hSimple : ∀ χ : LSMSiteConfig n → ℂ,
      lsmHeisenbergRingEnergy J χ = lsmHeisenbergRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) →
        ∃ a : ℂ, χ = a • ψ) :
    (∀ σ, ψ σ ≠ 0 → 2 * lsmOccupation σ = n + 1) ∧
    (∀ σ, ‖ψ (lsmShift σ)‖ = ‖ψ σ‖) := by
  let E := lsmHeisenbergRingEnergy J ψ
  let p (k : Fin (n + 2)) := lsmOccupationProjection k ψ
  let v (k : Fin (n + 2)) := lsmHeisenbergRingEnergy J (p k) - E * ∑ σ, ‖p k σ‖ ^ 2
  have hv₀ (k : Fin (n + 2)) : 0 ≤ v k := sub_nonneg.mpr (hGround (p k))
  have hdec := lsm_heisenberg_sector_decomposition J ψ
  have hv : ∑ k, v k = 0 := by
    simp only [v, p, Finset.sum_sub_distrib, ← Finset.mul_sum, hdec.1, hdec.2, hNorm, mul_one, E, sub_self]
  have hproj (k : Fin (n + 2)) : ∃ a : ℂ, p k = a • ψ := by
    apply hSimple
    have hk := Finset.single_le_sum (fun j _ => hv₀ j) (Finset.mem_univ k)
    rw [hv] at hk
    exact sub_eq_zero.mp (le_antisymm hk (hv₀ k))
  obtain ⟨o, ho⟩ : ∃ σ, ψ σ ≠ 0 := by
    by_contra! h
    simp [h] at hNorm
  let k : Fin (n + 2) := ⟨lsmOccupation o, Nat.lt_succ_of_le (lsm_occ_bound o)⟩
  obtain ⟨a, ha⟩ := hproj k
  have ha₀ : a ≠ 0 := by
    intro h
    have h' := congrFun ha o
    simp [h, p, k, lsmOccupationProjection] at h'
    exact ho h'
  have hsupp (σ : LSMSiteConfig n) (hσ : ψ σ ≠ 0) : lsmOccupation σ = k.val := by
    by_contra hk
    have h' : p k σ = a * ψ σ := congrFun ha σ
    simp only [p, lsmOccupationProjection, hk, if_false] at h'
    exact (mul_ne_zero ha₀ hσ) h'.symm
  let F : LSMSiteConfig n ≃ LSMSiteConfig n := lsmSpinFlip
  let T : LSMSiteConfig n ≃ LSMSiteConfig n := Equiv.ofBijective lsmShift (lsmShift_bijective n)
  have hray (U : LSMSiteConfig n ≃ LSMSiteConfig n)
      (hE : lsmHeisenbergRingEnergy J (fun σ => ψ (U σ)) = E) :
      ∃ c : ℂ, ‖c‖ = 1 ∧ (fun σ => ψ (U σ)) = c • ψ := by
    have hn : (∑ σ, ‖ψ (U σ)‖ ^ 2) = 1 :=
      (U.sum_comp (fun σ => ‖ψ σ‖ ^ 2)).trans hNorm
    obtain ⟨c, hc⟩ := hSimple (fun σ => ψ (U σ)) (by simpa only [hn, mul_one] using hE)
    have hp (σ : LSMSiteConfig n) : ψ (U σ) = c * ψ σ := congrFun hc σ
    have hcn : (∑ σ, ‖c * ψ σ‖ ^ 2) = 1 := by simpa only [hp] using hn
    simp only [norm_mul, mul_pow, ← Finset.mul_sum, hNorm, mul_one] at hcn
    exact ⟨c, by nlinarith [norm_nonneg c], hc⟩
  obtain ⟨aF, hnF, hF⟩ := hray F (lsm_heisenberg_spinFlip_energy J ψ)
  obtain ⟨aT, hnT, hT⟩ := hray T (lsm_heisenberg_shift_energy J ψ)
  have hFn : ψ (F o) ≠ 0 := by
    have hp : ψ (F o) = aF * ψ o := congrFun hF o
    rw [hp]
    exact mul_ne_zero (by intro h; simp [h] at hnF) ho
  have hfill : 2 * k.val = n + 1 := by
    have hf := lsm_spinFlip_occupation o
    change lsmOccupation (F o) + lsmOccupation o = n + 1 at hf
    rw [hsupp (F o) hFn, hsupp o ho] at hf
    omega
  refine ⟨fun σ hσ => by rw [hsupp σ hσ, hfill], fun σ => ?_⟩
  have hp : ψ (lsmShift σ) = aT * ψ σ := congrFun hT σ
  rw [hp, norm_mul, hnT, one_mul]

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
  have h := lsm_heisenberg_simple_ground_sector J ψ hNorm hGround hSimple
  obtain ⟨χ, hnχ, _, hoχ, hbχ⟩ := lsm_heisenberg_ring_trial hn J hJ ψ hNorm h.2 h.1
  exact ⟨χ, hnχ, hoχ, hbχ⟩

end Coelestis.CondensedMatter
