import Coelestis.CondensedMatter.LSMHigherSpinGroundSector
import Coelestis.CondensedMatter.LSMHigherSpinTrial

/-!
# Half filling and a twist trial for a simple higher-spin ring ground ray (CD-104)

The occupation-basis Heisenberg ring energy is invariant under reversal of
all on-site occupations and under cyclic translation. A simple ground ray
is supported in a single occupation sector by the existing sector theorem.
The spin reversal preserves the ray and maps its sector to the complementary
one, forcing zero total magnetization. Translation likewise preserves the
ray and hence its probability weights. For odd twice-spin these are the inputs
to the orthogonal low-energy trial theorem.

This is a finite-ring result for the displayed occupation-basis energy. The
simple ground ray is assumed, and no thermodynamic spectral limit is asserted.
-/

set_option autoImplicit false
open scoped BigOperators ComplexConjugate

namespace Coelestis.CondensedMatter

/-- Spin reversal sends each local occupation `m` to `q - m`. -/
def lsmHigherSpinReverse {n q : ℕ} : LSMHigherSpinConfig n q ≃ LSMHigherSpinConfig n q :=
  Equiv.piCongrRight fun _ => Fin.revPerm

private theorem higher_spin_reverse_val {n q : ℕ}
    (σ : LSMHigherSpinConfig n q) (i : Fin (n + 1)) :
    (lsmHigherSpinReverse σ i).val + (σ i).val = q :=
  Fin.rev_add_cast (σ i)

private theorem higher_spin_next_rotate {n : ℕ} (i : Fin (n + 1)) :
    lsmLadderNext i = finRotate (n + 1) i := by
  obtain ⟨i, hi⟩ := i
  by_cases h : i < n
  · simpa only [lsmLadderNext, dite_eq_left h] using (finRotate_of_lt h).symm
  · have hval : i = n := by omega
    subst i
    have hLast : (⟨n, hi⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
    rw [lsmLadderNext, dite_eq_right (Nat.lt_irrefl n), hLast, finRotate_last]

private theorem higher_spin_shift_apply {n q : ℕ} (σ : LSMHigherSpinConfig n q)
    (i : Fin (n + 1)) : lsmSpinShift σ i = σ (finRotate (n + 1) i) := by
  have he : Fin.cons (σ 0) (fun j : Fin n => σ j.succ) = σ := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k <;> simp
  rw [lsmSpinShift, Fin.snoc_eq_cons_rotate, he]

private def higherSpinBondSources {n q : ℕ} (i : Fin (n + 1)) :
    Finset (LSMHigherSpinConfig n q) :=
  Finset.univ.filter (fun σ => 0 < (σ i).val ∧ (σ (lsmLadderNext i)).val < q)

private theorem higher_spin_transfer_values {n q : ℕ} (hn : 0 < n) (i : Fin (n + 1))
    (σ : LSMHigherSpinConfig n q) (hσ : σ ∈ higherSpinBondSources i) :
    ((lsmLadderTransfer i σ) i).val + 1 = (σ i).val ∧
    ((lsmLadderTransfer i σ) (lsmLadderNext i)).val = (σ (lsmLadderNext i)).val + 1 := by
  have hDistinct : lsmLadderNext i ≠ i := by
    intro h
    have hVal := congrArg Fin.val h
    unfold lsmLadderNext at hVal
    split at hVal <;> simp only [Fin.val_zero] at hVal <;> omega
  obtain ⟨hFrom, hTo⟩ := (Finset.mem_filter.mp hσ).2
  constructor
  · simp [lsmLadderTransfer, Nat.sub_add_cancel hFrom]
  · simp [lsmLadderTransfer, hDistinct, Nat.min_eq_left (Nat.succ_le_of_lt hTo)]

/-- The finite higher-spin Heisenberg ring energy is invariant under spin reversal. -/
theorem lsm_higher_spin_reversal_energy {n q : ℕ} (hn : 0 < n) (J : ℝ)
    (ψ : LSMHigherSpinConfig n q → ℂ) :
    lsmHigherSpinRingEnergy J (fun σ => ψ (lsmHigherSpinReverse σ)) =
      lsmHigherSpinRingEnergy J ψ := by
  classical
  let F : LSMHigherSpinConfig n q ≃ LSMHigherSpinConfig n q := lsmHigherSpinReverse
  have hFF (σ : LSMHigherSpinConfig n q) : F (F σ) = σ := by
    funext i
    exact Fin.rev_rev (σ i)
  have hLocal (σ : LSMHigherSpinConfig n q) (i : Fin (n + 1)) :
      ((F σ i).val : ℝ) + (σ i).val = q := by
    exact_mod_cast higher_spin_reverse_val σ i
  let D (σ : LSMHigherSpinConfig n q) :=
    J * ∑ i, ((q : ℝ) / 2 - (σ i).val) * ((q : ℝ) / 2 - (σ (lsmLadderNext i)).val)
  have hD (σ : LSMHigherSpinConfig n q) : D (F σ) = D σ := by
    unfold D
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show ((F σ i).val : ℝ) = q - (σ i).val by linarith [hLocal σ i],
      show ((F σ (lsmLadderNext i)).val : ℝ) = q - (σ (lsmLadderNext i)).val by
        linarith [hLocal σ (lsmLadderNext i)]]
    ring
  have hDiag : (∑ σ, D σ * ‖ψ (F σ)‖ ^ 2) = ∑ σ, D σ * ‖ψ σ‖ ^ 2 :=
    (Finset.sum_congr rfl (fun σ _ => by rw [hD])).trans (F.sum_comp _)
  let H (f : LSMHigherSpinConfig n q → ℂ) (i : Fin (n + 1)) :=
    lsmWeightedLadderHop (higherSpinBondSources i) (lsmLadderTransfer i)
      (fun σ => lsmHeisenbergLadderWeight J (σ i) (σ (lsmLadderNext i))) f
  have hHop (i : Fin (n + 1)) : (H (fun σ => ψ (F σ)) i).re = (H ψ i).re := by
    let j := lsmLadderNext i
    let E := lsmLadderTransfer (q := q) i
    let G := fun σ => F (E σ)
    have hValues (σ : LSMHigherSpinConfig n q) (hσ : σ ∈ higherSpinBondSources i) :
        (G σ i).val + (σ i).val = q + 1 ∧
        (G σ j).val + (σ j).val + 1 = q := by
      obtain ⟨hi, hj⟩ := higher_spin_transfer_values hn i σ hσ
      have hI := higher_spin_reverse_val (E σ) i
      have hJ := higher_spin_reverse_val (E σ) j
      change (G σ i).val + (E σ i).val = q at hI
      change (G σ j).val + (E σ j).val = q at hJ
      change (E σ i).val + 1 = (σ i).val at hi
      change (E σ j).val = (σ j).val + 1 at hj
      omega
    have hPerm (σ : LSMHigherSpinConfig n q) (hσ : σ ∈ higherSpinBondSources i) :
        G σ ∈ higherSpinBondSources i := by
      obtain ⟨hi, hj⟩ := hValues σ hσ
      have hBound := (σ i).isLt
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by change 0 < (G σ i).val ∧ (G σ j).val < q; omega⟩
    have hBack (σ : LSMHigherSpinConfig n q) (hσ : σ ∈ higherSpinBondSources i) :
        E (G σ) = F σ := by
      obtain ⟨hi, hj⟩ := hValues σ hσ
      obtain ⟨hi', hj'⟩ := higher_spin_transfer_values hn i (G σ) (hPerm σ hσ)
      funext l
      apply Fin.ext
      by_cases hli : l = i
      · subst l
        have hr := higher_spin_reverse_val σ i
        change (F σ i).val + (σ i).val = q at hr
        change (E (G σ) i).val + 1 = (G σ i).val at hi'
        omega
      · by_cases hlj : l = j
        · subst l
          have hr := higher_spin_reverse_val σ j
          change (F σ j).val + (σ j).val = q at hr
          change (E (G σ) j).val = (G σ j).val + 1 at hj'
          omega
        · have hOff (u : LSMHigherSpinConfig n q) : E u l = u l := by
            simp [E, lsmLadderTransfer, hli, show l ≠ lsmLadderNext i from hlj]
          change (E (G σ) l).val = (F σ l).val
          rw [hOff]
          change ((E σ l).rev).val = ((σ l).rev).val
          rw [hOff]
    have hInv (σ : LSMHigherSpinConfig n q) (hσ : σ ∈ higherSpinBondSources i) :
        G (G σ) = σ := by
      change F (E (G σ)) = σ
      rw [hBack σ hσ, hFF]
    have hWeight (σ : LSMHigherSpinConfig n q) (hσ : σ ∈ higherSpinBondSources i) :
        lsmHeisenbergLadderWeight J (G σ i) (G σ j) =
          lsmHeisenbergLadderWeight J (σ i) (σ j) := by
      obtain ⟨hi, hj⟩ := hValues σ hσ
      have hiR : ((G σ i).val : ℝ) + (σ i).val = (q : ℝ) + 1 := by exact_mod_cast hi
      have hjR : ((G σ j).val : ℝ) + (σ j).val + 1 = q := by exact_mod_cast hj
      unfold lsmHeisenbergLadderWeight
      rw [show ((G σ i).val : ℝ) = q - (σ i).val + 1 by linarith,
        show ((G σ j).val : ℝ) = q - (σ j).val - 1 by linarith]
      congr 1
      congr 1 <;> ring_nf
    unfold H lsmWeightedLadderHop
    rw [← Complex.conj_re (∑ σ ∈ higherSpinBondSources i,
      (lsmHeisenbergLadderWeight J (σ i) (σ j) : ℂ) * (star (ψ σ) * ψ (E σ)))]
    congr 1
    simp only [map_sum, map_mul, starRingEnd_apply, star_star]
    refine Finset.sum_nbij' G G hPerm hPerm hInv hInv ?_
    intro σ hσ
    change (lsmHeisenbergLadderWeight J (σ i) (σ j) : ℂ) * (star (ψ (F σ)) * ψ (F (E σ))) =
      (lsmHeisenbergLadderWeight J (G σ i) (G σ j) : ℂ) *
        (ψ (G σ) * star (ψ (E (G σ))))
    rw [hWeight σ hσ, hBack σ hσ]
    ring
  change (∑ σ, D σ * ‖ψ (F σ)‖ ^ 2) + (∑ i, (H (fun σ => ψ (F σ)) i).re) =
    (∑ σ, D σ * ‖ψ σ‖ ^ 2) + (∑ i, (H ψ i).re)
  rw [hDiag]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => hHop i)

/-- The finite higher-spin Heisenberg ring energy is invariant under cyclic translation. -/
theorem lsm_higher_spin_translation_energy {n q : ℕ} (J : ℝ)
    (ψ : LSMHigherSpinConfig n q → ℂ) :
    lsmHigherSpinRingEnergy J (fun σ => ψ (lsmSpinShift σ)) =
      lsmHigherSpinRingEnergy J ψ := by
  classical
  let R := finRotate (n + 1)
  let T : LSMHigherSpinConfig n q ≃ LSMHigherSpinConfig n q :=
    Equiv.piCongrLeft' (fun _ => Fin (q + 1)) R.symm
  have hT (σ : LSMHigherSpinConfig n q) (i : Fin (n + 1)) : T σ i = σ (R i) := rfl
  have hShift (σ : LSMHigherSpinConfig n q) : T σ = lsmSpinShift σ := by
    funext i
    exact (higher_spin_shift_apply σ i).symm
  have hNext (i : Fin (n + 1)) : lsmLadderNext i = R i := higher_spin_next_rotate i
  let D (σ : LSMHigherSpinConfig n q) :=
    J * ∑ i, ((q : ℝ) / 2 - (σ i).val) * ((q : ℝ) / 2 - (σ (lsmLadderNext i)).val)
  have hD (σ : LSMHigherSpinConfig n q) : D (T σ) = D σ := by
    unfold D
    simp only [hT, hNext]
    exact congrArg (J * ·) (Equiv.sum_comp R (fun x =>
      ((q : ℝ) / 2 - (σ x).val) * ((q : ℝ) / 2 - (σ (R x)).val)))
  have hDiag : (∑ σ, D σ * ‖ψ (T σ)‖ ^ 2) = ∑ σ, D σ * ‖ψ σ‖ ^ 2 :=
    (Finset.sum_congr rfl (fun σ _ => by rw [hD])).trans (T.sum_comp _)
  have hTransfer (i : Fin (n + 1)) (σ : LSMHigherSpinConfig n q) :
      T (lsmLadderTransfer (R i) σ) = lsmLadderTransfer i (T σ) := by
    funext k
    apply Fin.ext
    simp only [hT, lsmLadderTransfer, hNext, Equiv.apply_eq_iff_eq]
  let H (f : LSMHigherSpinConfig n q → ℂ) (i : Fin (n + 1)) :=
    lsmWeightedLadderHop (higherSpinBondSources i) (lsmLadderTransfer i)
      (fun σ => lsmHeisenbergLadderWeight J (σ i) (σ (lsmLadderNext i))) f
  have hHop (i : Fin (n + 1)) : H (fun σ => ψ (T σ)) (R i) = H ψ i := by
    unfold H lsmWeightedLadderHop
    apply Finset.sum_equiv T
    · intro σ
      simp [higherSpinBondSources, hT, hNext]
    · intro σ _
      simp only [hTransfer, hT, hNext]
  rw [← show (fun σ => ψ (T σ)) = (fun σ => ψ (lsmSpinShift σ)) by simp only [hShift]]
  change (∑ σ, D σ * ‖ψ (T σ)‖ ^ 2) + (∑ i, (H (fun σ => ψ (T σ)) i).re) =
    (∑ σ, D σ * ‖ψ σ‖ ^ 2) + (∑ i, (H ψ i).re)
  rw [hDiag]
  apply congrArg (_ + ·)
  calc
    _ = ∑ i, (H (fun σ => ψ (T σ)) (R i)).re := (Equiv.sum_comp R _).symm
    _ = _ := Finset.sum_congr rfl (fun i _ => by rw [hHop])

/-- A normalized simple ground ray is at zero magnetization and has
translation-invariant probabilities. -/
theorem lsm_higher_spin_simple_ground_half_filling {n q : ℕ} (hn : 0 < n) (J : ℝ)
    (ψ : LSMHigherSpinConfig n q → ℂ) (hNorm : (∑ σ, ‖ψ σ‖ ^ 2) = 1)
    (hGround : ∀ χ : LSMHigherSpinConfig n q → ℂ,
      lsmHigherSpinRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤ lsmHigherSpinRingEnergy J χ)
    (hSimple : ∀ χ : LSMHigherSpinConfig n q → ℂ,
      lsmHigherSpinRingEnergy J χ = lsmHigherSpinRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) →
        ∃ a : ℂ, χ = a • ψ) :
    (∀ σ, ψ σ ≠ 0 → 2 * lsmSpinOccupation σ = q * (n + 1)) ∧
      (∀ σ, ‖ψ (lsmSpinShift σ)‖ = ‖ψ σ‖) := by
  obtain ⟨k, hSector⟩ := lsm_higher_spin_simple_ground_sector hn J ψ hNorm hGround hSimple
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ, ψ σ ≠ 0 := by
    by_contra! hZero
    simp [hZero] at hNorm
  have hRay (U : LSMHigherSpinConfig n q ≃ LSMHigherSpinConfig n q)
      (hEnergy : lsmHigherSpinRingEnergy J (fun σ => ψ (U σ)) = lsmHigherSpinRingEnergy J ψ) :
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ σ, ψ (U σ) = c * ψ σ := by
    have hnU : (∑ σ, ‖ψ (U σ)‖ ^ 2) = 1 :=
      (U.sum_comp (fun σ => ‖ψ σ‖ ^ 2)).trans hNorm
    obtain ⟨c, hc⟩ := hSimple (fun σ => ψ (U σ)) (by simpa only [hnU, mul_one] using hEnergy)
    have hPoint (σ : LSMHigherSpinConfig n q) : ψ (U σ) = c * ψ σ := congrFun hc σ
    simp only [hPoint, norm_mul, mul_pow, ← Finset.mul_sum, hNorm, mul_one] at hnU
    exact ⟨c, by nlinarith [norm_nonneg c], hPoint⟩
  let T : LSMHigherSpinConfig n q ≃ LSMHigherSpinConfig n q :=
    Equiv.piCongrLeft' (fun _ => Fin (q + 1)) (finRotate (n + 1)).symm
  have hShift (σ : LSMHigherSpinConfig n q) : T σ = lsmSpinShift σ := by
    funext i
    exact (higher_spin_shift_apply σ i).symm
  obtain ⟨a, ha, hRev⟩ := hRay lsmHigherSpinReverse (lsm_higher_spin_reversal_energy hn J ψ)
  obtain ⟨b, hb, hTr⟩ := hRay T (by simpa only [hShift] using lsm_higher_spin_translation_energy J ψ)
  have hRevNZ : ψ (lsmHigherSpinReverse σ₀) ≠ 0 := by
    rw [hRev]
    exact mul_ne_zero (fun h => by simp [h] at ha) hσ₀
  have hOcc : lsmSpinOccupation (lsmHigherSpinReverse σ₀) + lsmSpinOccupation σ₀ = q * (n + 1) := by
    simp only [lsmSpinOccupation, ← Finset.sum_add_distrib, higher_spin_reverse_val,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    rfl
  rw [hSector _ hRevNZ, hSector _ hσ₀] at hOcc
  refine ⟨fun σ hσ => by rw [hSector σ hσ]; omega, fun σ => ?_⟩
  rw [← hShift σ, hTr, norm_mul, hb, one_mul]

/-- A simple half-odd-integer ground ray has a normalized orthogonal twist
trial with nonnegative energy excess bounded by the inverse ring length. -/
theorem lsm_higher_spin_simple_ground_trial {n q : ℕ} (hn : 0 < n) (hq : Odd q) (J : ℝ)
    (ψ : LSMHigherSpinConfig n q → ℂ) (hNorm : (∑ σ, ‖ψ σ‖ ^ 2) = 1)
    (hGround : ∀ χ : LSMHigherSpinConfig n q → ℂ,
      lsmHigherSpinRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤ lsmHigherSpinRingEnergy J χ)
    (hSimple : ∀ χ : LSMHigherSpinConfig n q → ℂ,
      lsmHigherSpinRingEnergy J χ = lsmHigherSpinRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) →
        ∃ a : ℂ, χ = a • ψ) :
    ∃ φ : LSMHigherSpinConfig n q → ℂ,
      (∑ σ, ‖φ σ‖ ^ 2) = 1 ∧
      (∀ σ, φ σ ≠ 0 → 2 * lsmSpinOccupation σ = q * (n + 1)) ∧
      (∑ σ, star (ψ σ) * φ σ) = 0 ∧
      0 ≤ lsmHigherSpinRingEnergy J φ - lsmHigherSpinRingEnergy J ψ ∧
      lsmHigherSpinRingEnergy J φ - lsmHigherSpinRingEnergy J ψ ≤
        2 * Real.pi ^ 2 * (|J| * ((q : ℝ) + 1) ^ 2) / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨hFilling, hProb⟩ := lsm_higher_spin_simple_ground_half_filling hn J ψ hNorm hGround hSimple
  obtain ⟨φ, hφ, hSector, hOrth, hCost⟩ :=
    lsm_higher_spin_heisenberg_ring_trial hn hq J ψ hNorm hProb hFilling
  have hMin := hGround φ
  rw [hφ, mul_one] at hMin
  exact ⟨φ, hφ, hSector, hOrth, sub_nonneg.mpr hMin, hCost⟩

end Coelestis.CondensedMatter
