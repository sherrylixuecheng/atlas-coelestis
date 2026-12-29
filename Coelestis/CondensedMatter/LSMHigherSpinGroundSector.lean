import Coelestis.CondensedMatter.LSMHigherSpinLadder

/-!
# CD-09 · Occupation sectors of the higher-spin ring energy

The finite periodic higher-spin Rayleigh form couples configurations by
one-site ladder transfers. Every admissible transfer preserves total
occupation. Projection onto a fixed total occupation therefore splits
both the squared norm and the energy. If a normalized global minimum
has a simple ground ray, a nonzero sector projection lies on that ray
and hence the ground vector is supported in a single sector.

The minimum and simplicity hypotheses in the final theorem are explicit.
Selection of half filling by spin flip, translation symmetry, and the
thermodynamic limit are separate steps.
Catalogue id: CD-09. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- Project a finite higher-spin state onto one total occupation. -/
noncomputable def lsmHigherSpinSectorProjection {n q : ℕ} (k : Fin (q * (n + 1) + 1))
    (ψ : LSMHigherSpinConfig n q → ℂ) (σ : LSMHigherSpinConfig n q) : ℂ :=
  if lsmSpinOccupation σ = k.val then ψ σ else 0

/-- An admissible periodic ladder transfer preserves total occupation. -/
theorem lsm_higher_spin_transfer_occupation {n q : ℕ} (hn : 0 < n)
    (i : Fin (n + 1)) (σ : LSMHigherSpinConfig n q)
    (hFrom : 0 < (σ i).val) (hTo : (σ (lsmLadderNext i)).val < q) :
    lsmSpinOccupation (lsmLadderTransfer i σ) = lsmSpinOccupation σ := by
  let j := lsmLadderNext i
  let τ := lsmLadderTransfer i σ
  have hDistinct : i ≠ j := by
    intro h
    have hVal := congrArg Fin.val h
    dsimp only [j, lsmLadderNext] at hVal
    split at hVal
    · change i.val = i.val + 1 at hVal
      omega
    · have hZero : i.val = 0 := hVal
      omega
  have hOut : (τ i).val + 1 = (σ i).val := by
    simp [τ, lsmLadderTransfer, Nat.sub_add_cancel hFrom]
  have hIn : (τ j).val = (σ j).val + 1 := by
    change (lsmLadderTransfer i σ (lsmLadderNext i)).val = (σ (lsmLadderNext i)).val + 1
    simp only [lsmLadderTransfer, if_neg (show lsmLadderNext i ≠ i from hDistinct.symm), if_pos rfl]
    exact min_eq_left (by omega)
  let R : Finset (Fin (n + 1)) := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hDistinct.symm, Finset.mem_univ _⟩
  have hSplit (u : LSMHigherSpinConfig n q) :
      lsmSpinOccupation u = (∑ k ∈ R, (u k).val) + (u j).val + (u i).val := by
    change (∑ k, (u k).val) = _
    rw [Finset.sum_erase_add _ _ hj, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hRest : (∑ k ∈ R, (τ k).val) = ∑ k ∈ R, (σ k).val := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj := (Finset.mem_erase.mp hk).1
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [τ, lsmLadderTransfer, hki, show k ≠ lsmLadderNext i from hkj]
  change lsmSpinOccupation τ = lsmSpinOccupation σ
  rw [hSplit τ, hSplit σ, hRest]
  omega

private theorem higher_spin_occupation_bound {n q : ℕ} (σ : LSMHigherSpinConfig n q) :
    lsmSpinOccupation σ ≤ q * (n + 1) := by
  have h : (∑ i, (σ i).val) ≤ ∑ _ : Fin (n + 1), q :=
    Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (σ i).isLt
  simpa [lsmSpinOccupation, Nat.mul_comm] using h

private theorem higher_spin_sector_select {n q : ℕ} {R : Type*} [AddCommMonoid R]
    (σ : LSMHigherSpinConfig n q) (v : R) :
    (∑ k : Fin (q * (n + 1) + 1), if lsmSpinOccupation σ = k.val then v else 0) = v := by
  let k₀ : Fin (q * (n + 1) + 1) :=
    ⟨lsmSpinOccupation σ, Nat.lt_succ_of_le (higher_spin_occupation_bound σ)⟩
  rw [Finset.sum_eq_single k₀]
  · simp [k₀]
  · intro k _ hk
    have hne : lsmSpinOccupation σ ≠ k.val := fun he => hk (Fin.ext he.symm)
    simp [hne]
  · simp

/-- The total occupation projections split the norm and Rayleigh energy. -/
theorem lsm_higher_spin_sector_decomposition {n q : ℕ} (hn : 0 < n) (J : ℝ)
    (ψ : LSMHigherSpinConfig n q → ℂ) :
    (∑ k : Fin (q * (n + 1) + 1), ∑ σ, ‖lsmHigherSpinSectorProjection k ψ σ‖ ^ 2) =
      (∑ σ, ‖ψ σ‖ ^ 2) ∧
    (∑ k : Fin (q * (n + 1) + 1), lsmHigherSpinRingEnergy J (lsmHigherSpinSectorProjection k ψ)) =
      lsmHigherSpinRingEnergy J ψ := by
  classical
  let P (k : Fin (q * (n + 1) + 1)) := lsmHigherSpinSectorProjection k ψ
  let D (σ : LSMHigherSpinConfig n q) : ℝ :=
    J * ∑ i, ((q : ℝ) / 2 - (σ i).val) * ((q : ℝ) / 2 - (σ (lsmLadderNext i)).val)
  let S (i : Fin (n + 1)) : Finset (LSMHigherSpinConfig n q) := Finset.univ.filter
    (fun σ => 0 < (σ i).val ∧ (σ (lsmLadderNext i)).val < q)
  let W (i : Fin (n + 1)) (σ : LSMHigherSpinConfig n q) :=
    lsmHeisenbergLadderWeight J (σ i) (σ (lsmLadderNext i))
  let hop (i : Fin (n + 1)) (χ : LSMHigherSpinConfig n q → ℂ) :=
    lsmWeightedLadderHop (S i) (lsmLadderTransfer i) (W i) χ
  have hEnergy (χ : LSMHigherSpinConfig n q → ℂ) : lsmHigherSpinRingEnergy J χ =
      (∑ σ, D σ * ‖χ σ‖ ^ 2) + ∑ i, (hop i χ).re := rfl
  have hNormPoint (k : Fin (q * (n + 1) + 1)) (σ : LSMHigherSpinConfig n q) :
      ‖P k σ‖ ^ 2 = if lsmSpinOccupation σ = k.val then ‖ψ σ‖ ^ 2 else 0 := by
    by_cases h : lsmSpinOccupation σ = k.val <;> simp [P, lsmHigherSpinSectorProjection, h]
  constructor
  · change (∑ k, ∑ σ, ‖P k σ‖ ^ 2) = _
    rw [Finset.sum_comm]
    simp_rw [hNormPoint, higher_spin_sector_select]
  · change (∑ k, lsmHigherSpinRingEnergy J (P k)) = _
    simp_rw [hEnergy, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      simp_rw [hNormPoint, mul_ite, mul_zero, higher_spin_sector_select]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.re_sum]
      congr 1
      unfold hop lsmWeightedLadderHop
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      obtain ⟨hFrom, hTo⟩ := (Finset.mem_filter.mp hσ).2
      have hOcc := lsm_higher_spin_transfer_occupation hn i σ hFrom hTo
      have hHopPoint (k : Fin (q * (n + 1) + 1)) :
          (W i σ : ℂ) * (star (P k σ) * P k (lsmLadderTransfer i σ)) =
            if lsmSpinOccupation σ = k.val then
              (W i σ : ℂ) * (star (ψ σ) * ψ (lsmLadderTransfer i σ)) else 0 := by
        dsimp only [P, lsmHigherSpinSectorProjection]
        rw [hOcc]
        by_cases h : lsmSpinOccupation σ = k.val <;> simp [h]
      simp_rw [hHopPoint, higher_spin_sector_select]

/-- Simplicity forces a normalized global minimizer to occupy one sector. -/
theorem lsm_higher_spin_simple_ground_sector {n q : ℕ} (hn : 0 < n) (J : ℝ)
    (ψ : LSMHigherSpinConfig n q → ℂ) (hNorm : (∑ σ, ‖ψ σ‖ ^ 2) = 1)
    (hGround : ∀ χ : LSMHigherSpinConfig n q → ℂ,
      lsmHigherSpinRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤ lsmHigherSpinRingEnergy J χ)
    (hSimple : ∀ χ : LSMHigherSpinConfig n q → ℂ,
      lsmHigherSpinRingEnergy J χ = lsmHigherSpinRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) →
        ∃ a : ℂ, χ = a • ψ) :
    ∃ k : Fin (q * (n + 1) + 1), ∀ σ, ψ σ ≠ 0 → lsmSpinOccupation σ = k.val := by
  let E := lsmHigherSpinRingEnergy J ψ
  let P (k : Fin (q * (n + 1) + 1)) := lsmHigherSpinSectorProjection k ψ
  let gap (k : Fin (q * (n + 1) + 1)) := lsmHigherSpinRingEnergy J (P k) -
    E * (∑ σ, ‖P k σ‖ ^ 2)
  have hNonneg (k : Fin (q * (n + 1) + 1)) : 0 ≤ gap k := sub_nonneg.mpr (hGround (P k))
  obtain ⟨hDecompNorm, hDecompEnergy⟩ := lsm_higher_spin_sector_decomposition hn J ψ
  have hSum : (∑ k, gap k) = 0 := by
    simp only [gap, P, Finset.sum_sub_distrib, ← Finset.mul_sum, hDecompEnergy, hDecompNorm,
      hNorm, mul_one, E, sub_self]
  obtain ⟨σ₀, hSupport⟩ : ∃ σ : LSMHigherSpinConfig n q, ψ σ ≠ 0 := by
    by_contra! hZero
    simp [hZero] at hNorm
  let k : Fin (q * (n + 1) + 1) :=
    ⟨lsmSpinOccupation σ₀, Nat.lt_succ_of_le (higher_spin_occupation_bound σ₀)⟩
  have hAtMost : gap k ≤ 0 := by
    have h := Finset.single_le_sum (fun j _ => hNonneg j) (Finset.mem_univ k)
    simpa only [hSum] using h
  obtain ⟨a, hRay⟩ := hSimple (P k) (sub_eq_zero.mp (le_antisymm hAtMost (hNonneg k)))
  have ha : a ≠ 0 := by
    intro hZero
    have h := congrFun hRay σ₀
    change P k σ₀ = a * ψ σ₀ at h
    exact hSupport (by simpa [P, lsmHigherSpinSectorProjection, k, hZero] using h)
  refine ⟨k, fun σ hσ => ?_⟩
  by_contra hOutside
  have h := congrFun hRay σ
  change P k σ = a * ψ σ at h
  rw [show P k σ = 0 by simp [P, lsmHigherSpinSectorProjection, hOutside]] at h
  exact (mul_ne_zero ha hσ) h.symm

end Coelestis.CondensedMatter
