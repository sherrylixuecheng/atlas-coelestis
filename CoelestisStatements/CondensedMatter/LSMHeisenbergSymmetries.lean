import CoelestisStatements.CondensedMatter.LSMHeisenbergTrial

/-!
# CD-09 · Translation and global spin-flip symmetry of the ring form

Cyclic translation reindexes sites and configurations. Global spin
flip reverses the orientation used to count a hopping pair, leaving
the real hopping contribution unchanged. Both symmetries preserve
the energy form, and spin flip replaces the down-spin number q by
N−q. These facts apply to the same ring form as the trial theorem.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

def lsmSpinFlip {n : ℕ} : LSMSiteConfig n ≃ LSMSiteConfig n :=
  Equiv.piCongrRight fun _ => Equiv.boolNot

theorem lsm_siteNext_eq_rotate {n : ℕ} (i : Fin (n + 1)) :
    lsmSiteNext i = finRotate (n + 1) i := by
  obtain ⟨i, hi⟩ := i
  by_cases h : i < n
  · simpa only [lsmSiteNext, dif_pos h] using (finRotate_of_lt h).symm
  · have hval : i = n := by omega
    subst i
    have hiLast : (⟨n, hi⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
    rw [lsmSiteNext, dif_neg (Nat.lt_irrefl n), hiLast, finRotate_last]

theorem lsm_shift_apply {n : ℕ} (σ : LSMSiteConfig n) (i : Fin (n + 1)) :
    lsmShift σ i = σ (finRotate (n + 1) i) := by
  have he : Fin.cons (σ 0) (fun j : Fin n => σ j.succ) = σ := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k <;> simp
  rw [lsmShift, Fin.snoc_eq_cons_rotate, he]

theorem lsm_spinFlip_occupation {n : ℕ} (σ : LSMSiteConfig n) :
    lsmOccupation (lsmSpinFlip σ) + lsmOccupation σ = n + 1 := by
  rw [lsmOccupation, lsmOccupation, ← Finset.sum_add_distrib]
  have h (i : Fin (n + 1)) :
      (if lsmSpinFlip σ i then 1 else 0) + (if σ i then 1 else 0) = (1 : ℕ) := by
    change (if !(σ i) then 1 else 0) + (if σ i then 1 else 0) = 1
    cases σ i <;> decide
  simp [h]

theorem lsm_bondSwap_occupation {n : ℕ} (i : Fin (n + 1)) (σ : LSMSiteConfig n) :
    lsmOccupation (lsmBondSwap i σ) = lsmOccupation σ := by
  unfold lsmOccupation
  change (∑ k, if σ (Equiv.swap i (lsmSiteNext i) k) then 1 else 0) =
    ∑ k, if σ k then 1 else 0
  exact Equiv.sum_comp (Equiv.swap i (lsmSiteNext i)) (fun k => if σ k then 1 else 0)

theorem lsm_hopping_as_indicator {n : ℕ} (ψ : LSMSiteConfig n → ℂ) (i : Fin (n + 1)) :
    (lsmOrientedHopping ψ (lsmBondSwap i) (lsmBondDownUp i)).re =
      ∑ σ : LSMSiteConfig n, if σ i = true ∧ σ (lsmSiteNext i) = false
      then (star (ψ σ) * ψ (lsmBondSwap i σ)).re else 0 := by
  simp only [lsmOrientedHopping, lsmBondDownUp, Complex.re_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp

theorem lsm_heisenberg_spinFlip_energy {n : ℕ} (J : ℝ) (ψ : LSMSiteConfig n → ℂ) :
    lsmHeisenbergRingEnergy J (fun σ => ψ (lsmSpinFlip σ)) = lsmHeisenbergRingEnergy J ψ := by
  let F : LSMSiteConfig n ≃ LSMSiteConfig n := lsmSpinFlip
  let c (σ : LSMSiteConfig n) :=
    ∑ i : Fin (n + 1), (if σ i = σ (lsmSiteNext i) then (1 : ℝ) else -1) / 4
  have hc (σ : LSMSiteConfig n) : c (F σ) = c σ := by
    apply Finset.sum_congr rfl
    intro i _
    change (if (!(σ i)) = (!(σ (lsmSiteNext i))) then (1 : ℝ) else -1) / 4 =
      (if σ i = σ (lsmSiteNext i) then (1 : ℝ) else -1) / 4
    simp only [Bool.not_injective.eq_iff]
  have hdiag : (∑ σ, ‖ψ (F σ)‖ ^ 2 * c σ) = ∑ σ, ‖ψ σ‖ ^ 2 * c σ := by
    exact (Finset.sum_congr rfl (fun σ _ => by rw [hc])).trans
      (F.sum_comp (fun σ => ‖ψ σ‖ ^ 2 * c σ))
  have hhop (i : Fin (n + 1)) :
      (lsmOrientedHopping (fun σ => ψ (F σ)) (lsmBondSwap i) (lsmBondDownUp i)).re =
        (lsmOrientedHopping ψ (lsmBondSwap i) (lsmBondDownUp i)).re := by
    rw [lsm_hopping_as_indicator, lsm_hopping_as_indicator]
    let j := lsmSiteNext i
    let S := lsmBondSwap i
    let U := S.trans F
    let A (σ : LSMSiteConfig n) : ℝ :=
      if σ i = true ∧ σ j = false then (star (ψ σ) * ψ (S σ)).re else 0
    have hU (σ : LSMSiteConfig n) (k : Fin (n + 1)) : U σ k = !(σ (Equiv.swap i j k)) := rfl
    have hSU (σ : LSMSiteConfig n) : S (U σ) = F σ := by
      funext k
      change (!(σ (Equiv.swap i j (Equiv.swap i j k)))) = (!(σ k))
      rw [Equiv.swap_apply_self]
    have hterm (σ : LSMSiteConfig n) :
        (if σ i = true ∧ σ j = false then (star (ψ (F σ)) * ψ (F (S σ))).re else 0) =
          A (U σ) := by
      have hu₁ : U σ i = !(σ j) := by rw [hU, Equiv.swap_apply_left]
      have hu₂ : U σ j = !(σ i) := by rw [hU, Equiv.swap_apply_right]
      have he : (U σ i = true ∧ U σ j = false) ↔ (σ i = true ∧ σ j = false) := by
        rw [hu₁, hu₂]
        cases σ i <;> cases σ j <;> decide
      unfold A
      simp only [he, hSU]
      split_ifs
      · change (star (ψ (F σ)) * ψ (U σ)).re = (star (ψ (U σ)) * ψ (F σ)).re
        simp [Complex.star_def, Complex.mul_re] <;> ring
      · rfl
    exact (Finset.sum_congr rfl (fun σ _ => hterm σ)).trans (U.sum_comp A)
  unfold lsmHeisenbergRingEnergy
  change J * ((∑ σ, ‖ψ (F σ)‖ ^ 2 * c σ) + _) = J * ((∑ σ, ‖ψ σ‖ ^ 2 * c σ) + _)
  rw [hdiag]
  exact congrArg (fun hop => J * ((∑ σ, ‖ψ σ‖ ^ 2 * c σ) + hop))
    (Finset.sum_congr rfl fun i _ => hhop i)

theorem lsm_heisenberg_shift_energy {n : ℕ} (J : ℝ) (ψ : LSMSiteConfig n → ℂ) :
    lsmHeisenbergRingEnergy J (fun σ => ψ (lsmShift σ)) = lsmHeisenbergRingEnergy J ψ := by
  let R := finRotate (n + 1)
  let T : LSMSiteConfig n ≃ LSMSiteConfig n := Equiv.ofBijective lsmShift (lsmShift_bijective n)
  have hnext (i : Fin (n + 1)) : lsmSiteNext i = R i := lsm_siteNext_eq_rotate i
  have hT (σ : LSMSiteConfig n) (i : Fin (n + 1)) : T σ i = σ (R i) := lsm_shift_apply σ i
  let c (σ : LSMSiteConfig n) :=
    ∑ i : Fin (n + 1), (if σ i = σ (lsmSiteNext i) then (1 : ℝ) else -1) / 4
  have hc (σ : LSMSiteConfig n) : c (T σ) = c σ := by
    unfold c
    simp only [hT, hnext]
    exact Equiv.sum_comp R (fun i => (if σ i = σ (R i) then (1 : ℝ) else -1) / 4)
  have hdiag : (∑ σ, ‖ψ (T σ)‖ ^ 2 * c σ) = ∑ σ, ‖ψ σ‖ ^ 2 * c σ :=
    (Finset.sum_congr rfl (fun σ _ => by rw [hc])).trans
      (T.sum_comp (fun σ => ‖ψ σ‖ ^ 2 * c σ))
  have hswap (i : Fin (n + 1)) (σ : LSMSiteConfig n) :
      T (lsmBondSwap (R i) σ) = lsmBondSwap i (T σ) := by
    funext k
    rw [hT]
    change σ (Equiv.swap (R i) (lsmSiteNext (R i)) (R k)) =
      T σ (Equiv.swap i (lsmSiteNext i) k)
    rw [hT, hnext, hnext]
    have h := congrArg (fun e : Equiv.Perm (Fin (n + 1)) => e (R k))
      (Equiv.symm_trans_swap_trans i (R i) R)
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using congrArg σ h.symm
  have hhop (i : Fin (n + 1)) :
      (lsmOrientedHopping (fun σ => ψ (T σ)) (lsmBondSwap (R i)) (lsmBondDownUp (R i))).re =
        (lsmOrientedHopping ψ (lsmBondSwap i) (lsmBondDownUp i)).re := by
    rw [lsm_hopping_as_indicator, lsm_hopping_as_indicator]
    simp only [hswap]
    have he (σ : LSMSiteConfig n) :
        (σ (R i) = true ∧ σ (lsmSiteNext (R i)) = false) ↔
          (T σ i = true ∧ T σ (lsmSiteNext i) = false) := by simp [hT, hnext]
    simp only [he]
    exact T.sum_comp (fun σ => if σ i = true ∧ σ (lsmSiteNext i) = false
      then (star (ψ σ) * ψ (lsmBondSwap i σ)).re else 0)
  unfold lsmHeisenbergRingEnergy
  change J * ((∑ σ, ‖ψ (T σ)‖ ^ 2 * c σ) + _) = J * ((∑ σ, ‖ψ σ‖ ^ 2 * c σ) + _)
  rw [hdiag]
  congr 2
  calc
    _ = ∑ i : Fin (n + 1), (lsmOrientedHopping (fun σ => ψ (T σ))
        (lsmBondSwap (R i)) (lsmBondDownUp (R i))).re := (Equiv.sum_comp R _).symm
    _ = _ := Finset.sum_congr rfl fun i _ => hhop i

end Coelestis.CondensedMatter
