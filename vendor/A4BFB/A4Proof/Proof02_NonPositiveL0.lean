import A4Proof.Core
import A4Proof.Proof01_Foundation

/-!
# Nonpositive Λ₀

The coupling conditions force nonnegative quadratic blocks for Λ₀ ≤ 0. The zero-offset branch is sufficient, and negative offsets reduce to the positive-definite sector.
-/

namespace A4Proof

/-- Quantitative forced-positivity lemma for `Λ₀ ≤ 0` under the full criterion `C`. -/
theorem forced_blocks_sharp (l : Couplings) (h : C l) (h0 : l.l0 ≤ 0) :
    -4 * l.l0 ≤ l.l3 ∧ -3 * l.l0 ≤ low l := by
  have hD := h.h43d
  have hE := h.h43e
  have h47 := h.h47
  unfold cond43d at hD
  unfold cond43e at hE
  unfold cond47 at h47
  have h3_sharp : -4 * l.l0 ≤ l.l3 := by linarith
  have h3 : 0 ≤ l.l3 := by linarith
  have hr : 0 ≤ radius l := radius_nonneg l
  unfold low
  by_cases hz : l.l3 = 0
  · have hl0 : l.l0 = 0 := by linarith
    refine ⟨h3_sharp, ?_⟩
    linarith
  · have hp : 0 < l.l3 := lt_of_le_of_ne h3 (Ne.symm hz)
    have hden : 0 < l.l0 + l.l3 := by linarith
    have hact : max 0 (2 * l.l0) < l.l3 := max_lt hp (by linarith)
    have hor := le_max_iff.mp (h47 hact)
    rcases hor with hbad | hgood
    · exfalso
      linarith
    · -- Show `-6 * l.l0 ≤ -6 * l.l0 * l.l3 / (l.l0 + l.l3) ≤ l.l1 + l.l2 - radius l`
      have hmul : -6 * l.l0 * (l.l0 + l.l3) ≤ -6 * l.l0 * l.l3 := by
        nlinarith [sq_nonneg l.l0]
      have hdiv : -6 * l.l0 ≤ -6 * l.l0 * l.l3 / (l.l0 + l.l3) := by
        rw [le_div_iff₀ hden]
        exact hmul
      have hquot : 6 * l.l0 * l.l3 / (l.l0 + l.l3) ≤ 6 * l.l0 := by
        have hneg : -(6 * l.l0 * l.l3 / (l.l0 + l.l3)) = -6 * l.l0 * l.l3 / (l.l0 + l.l3) := by
          ring
        linarith
      exact ⟨h3_sharp, by linarith⟩

/-- Forced positivity of the diagonal and off-diagonal blocks for `Λ₀ ≤ 0` under full `C`.
When `Λ₀ < 0`, both `Λ₃ > 0` and `s = low l > 0` are forced strictly positive (Sector S2 → S1). -/
theorem forced_blocks_of_C (l : Couplings) (h : C l) (h0 : l.l0 ≤ 0) :
    0 ≤ l.l3 ∧ 0 ≤ low l ∧ (l.l0 < 0 → 0 < l.l3 ∧ 0 < low l) := by
  obtain ⟨h3s, hls⟩ := forced_blocks_sharp l h h0
  refine ⟨by linarith, by linarith, ?_⟩
  intro hneg
  exact ⟨by linarith, by linarith⟩

/-- Corollary for Sector S2 (`Λ₀ < 0`): the off-diagonal block `M` is strictly positive definite
(`low l > 0`, `high l > 0`, `discriminant l > 0`) and `l.l3 > 0`. -/
theorem sector_S2_positive_definite (l : Couplings) (h : C l) (h0 : l.l0 < 0) :
    0 < l.l3 ∧ 0 < low l ∧ 0 < high l ∧ 0 < discriminant l := by
  obtain ⟨_, _, hstrict⟩ := forced_blocks_of_C l h (le_of_lt h0)
  obtain ⟨h3, hlow⟩ := hstrict h0
  have hhigh : 0 < high l := lt_of_lt_of_le hlow (low_le_high l)
  have hdisc : 0 < discriminant l := by
    rw [← low_mul_high l]
    positivity
  exact ⟨h3, hlow, hhigh, hdisc⟩

/-- Sector S0 (`Λ₀ = 0`): full sufficiency of `C l` on all of `(ℂ²)³`. -/
theorem zero_offset_sufficient (l : Couplings) (h : C l) (hz : l.l0 = 0)
    (u v w : Doublet) : 0 ≤ potential l u v w := by
  obtain ⟨h3, hs, _⟩ := forced_blocks_of_C l h (le_of_eq hz)
  have ep (r i : ℝ) : 0 ≤ edge l r i :=
    le_trans (mul_nonneg hs (by positivity)) (edge_lower l r i)
  have diag : 0 ≤ l.l3 * ((re u u - re v v) ^ 2 + (re v v - re w w) ^ 2
      + (re w w - re u u) ^ 2) :=
    mul_nonneg h3 (by positivity)
  unfold potential
  dsimp only
  rw [hz]
  linarith only [diag, ep (re u v) (im u v), ep (re v w) (im v w), ep (re w u) (im w u)]

/-- Non-emptiness witness for Sector S0 (`C l ∧ l.l0 = 0`). -/
theorem sector_S0_nonempty : ∃ l : Couplings, C l ∧ l.l0 = 0 :=
  ⟨witnessAllActive, C_witnessAllActive.1, rfl⟩

/-- Concrete Sector S2 (`l.l0 < 0`) witness:
`(Λ₀, Λ₁, Λ₂, Λ₃, Λ₄) = (-1/4, 2, 2, 2, 1/4)`. -/
noncomputable def witnessNegL0 : Couplings := ⟨-1/4, 2, 2, 2, 1/4⟩

theorem C_witnessNegL0 : C witnessNegL0 ∧ witnessNegL0.l0 < 0 := by
  have hrad : radius witnessNegL0 = 1 / 4 := by
    unfold radius witnessNegL0
    have hsq : ((2 : ℝ) - 2) ^ 2 + (1 / 4 : ℝ) ^ 2 = (1 / 4 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hdisc : discriminant witnessNegL0 = 255 / 16 := by
    unfold discriminant witnessNegL0
    norm_num
  have hsqrt3_lt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hTp_pos : 0 < Tplus witnessNegL0 := by
    unfold Tplus witnessNegL0
    nlinarith
  have hTm_pos : 0 < Tminus witnessNegL0 := by
    unfold Tminus witnessNegL0
    nlinarith
  have hC : C witnessNegL0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold cond43a witnessNegL0; norm_num
    · unfold cond43b witnessNegL0; norm_num
    · unfold cond43c witnessNegL0
      have habs : |(1 / 4 : ℝ)| = 1 / 4 := by norm_num
      rw [habs]
      nlinarith
    · unfold cond43d; rw [hrad]; unfold witnessNegL0; norm_num
    · unfold cond43e witnessNegL0; norm_num
    · intro _
      rw [hdisc]; unfold witnessNegL0; norm_num
    · intro _
      rw [hdisc]
      have hTm_le : Tminus witnessNegL0 ≤ 8 := by
        unfold Tminus witnessNegL0; nlinarith
      have hden_pos : 0 < 4 * Tminus witnessNegL0 := by linarith
      rw [show witnessNegL0.l0 = -1 / 4 from rfl]
      have h1 : (1 / 4 : ℝ) * (4 * Tminus witnessNegL0) ≤ 255 / 16 := by linarith
      have h2 : (1 / 4 : ℝ) ≤ (255 / 16 : ℝ) / (4 * Tminus witnessNegL0) :=
        (le_div_iff₀ hden_pos).mpr h1
      linarith
    · intro _
      rw [hdisc]
      have hTp_le : Tplus witnessNegL0 ≤ 9 := by
        unfold Tplus witnessNegL0; nlinarith
      have hden_pos : 0 < 4 * Tplus witnessNegL0 := by linarith
      rw [show witnessNegL0.l0 = -1 / 4 from rfl]
      have h1 : (1 / 4 : ℝ) * (4 * Tplus witnessNegL0) ≤ 255 / 16 := by linarith
      have h2 : (1 / 4 : ℝ) ≤ (255 / 16 : ℝ) / (4 * Tplus witnessNegL0) :=
        (le_div_iff₀ hden_pos).mpr h1
      linarith
    · intro _
      rw [hrad]
      unfold witnessNegL0
      norm_num
  exact ⟨hC, by unfold witnessNegL0; norm_num⟩

theorem sector_S2_nonempty : ∃ l : Couplings, C l ∧ l.l0 < 0 :=
  ⟨witnessNegL0, C_witnessNegL0⟩

#print axioms A4Proof.forced_blocks_sharp
#print axioms A4Proof.forced_blocks_of_C
#print axioms A4Proof.sector_S2_positive_definite
#print axioms A4Proof.zero_offset_sufficient
#print axioms A4Proof.sector_S0_nonempty
#print axioms A4Proof.sector_S2_nonempty

end A4Proof
