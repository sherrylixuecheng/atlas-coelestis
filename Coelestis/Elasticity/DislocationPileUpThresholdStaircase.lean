import Coelestis.Elasticity.DislocationPileUpHallPetchLimit

/-!
# EA-13 · Width selection by the finite threshold pile-up staircase

At positive interaction A and prescribed positive leading stress τ★,
each positive mobile count has a unique ordered single-slip threshold
equilibrium at its specified applied drive. Given an imposed width L,
the fitting rule selects the greatest index whose actual threshold
extent fits. This finite-width interpretation requires at least one
fitting configuration. Extent divergence ensures that the selected
index is finite and that its successor fails to fit.

The selected index tends to infinity with width. The Hall–Petch
coefficient of the resulting staircase equals √(2Aτ★) by comparing
the selected threshold extent and its successor. The fitting rule is
a model selection assumption. Nucleation and transmission mechanisms
remain separate.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Elasticity

/-- The greatest index whose extent fits the available width, on the
domain with at least one fit and a bounded admissible set. -/
noncomputable def pileUpStaircaseIndex (d : ℕ → ℝ) (L : ℝ) : ℕ :=
  sSup {n | d n ≤ L}

/-- Whenever an extent fits, the maximal admissible index fits, its successor
exceeds the width, and every admissible index is at most the selected one. -/
theorem pileUp_staircase_index_fits (d : ℕ → ℝ) (hd : Tendsto d atTop atTop)
    (L : ℝ) (hfit : ∃ n, d n ≤ L) :
    d (pileUpStaircaseIndex d L) ≤ L ∧ L < d (pileUpStaircaseIndex d L + 1) ∧
      ∀ n, d n ≤ L → n ≤ pileUpStaircaseIndex d L := by
  let S : Set ℕ := {n | d n ≤ L}
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hd.eventually_gt_atTop L)
  have hS : BddAbove S := by
    refine ⟨m, fun n hn => ?_⟩
    by_contra! h
    exact (not_lt_of_ge (show d n ≤ L from hn)) (hm n h.le)
  have hnonempty : S.Nonempty := hfit
  have hmem : sSup S ∈ S := Nat.sSup_mem hnonempty hS
  have hgreatest (n : ℕ) (hn : d n ≤ L) : n ≤ pileUpStaircaseIndex d L :=
    le_csSup hS (show n ∈ S from hn)
  refine ⟨hmem, ?_, hgreatest⟩
  by_contra! hsucc
  exact Nat.not_succ_le_self _ (hgreatest _ hsucc)

private lemma staircase_index_tendsto (d : ℕ → ℝ) (hd : Tendsto d atTop atTop) :
    Tendsto (pileUpStaircaseIndex d) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (d k)] with L hL
  exact (pileUp_staircase_index_fits d hd L ⟨k, hL⟩).2.2 k hL

private lemma staircase_drive_ratio_limit (τstar : ℝ) (hτstar : 0 < τstar) :
    Tendsto (fun n : ℕ => discretePileUpThresholdDrive τstar n /
      discretePileUpThresholdDrive τstar (n + 1)) atTop (𝓝 1) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1 + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h := (tendsto_inv_atTop_zero.comp hN).const_add 1
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change 1 + ((n : ℝ) + 1 + 1)⁻¹ =
    discretePileUpThresholdDrive τstar n / discretePileUpThresholdDrive τstar (n + 1)
  unfold discretePileUpThresholdDrive
  push_cast
  have h₁ : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
  have h₂ : ((n : ℝ) + 1 + 1 + 1) ≠ 0 := by positivity
  field_simp [hτstar.ne', h₁, h₂]

private lemma staircase_threshold_test (x : (n : ℕ) → Fin (n + 2) → ℝ)
    (A τstar : ℝ) (hA : 0 < A) (hτstar : 0 < τstar)
    (hx : ∀ n, StrictMono (x n))
    (hbal : ∀ n (i : Fin (n + 2)), i ≠ 0 →
      discretePileUpDrive (x n) A (discretePileUpThresholdDrive τstar n) i = 0) :
    Tendsto (pileUpStaircaseIndex (fun n => discretePileUpExtent (x n))) atTop atTop ∧
      Tendsto (fun L => discretePileUpThresholdDrive τstar
          (pileUpStaircaseIndex (fun n => discretePileUpExtent (x n)) L) * √L)
        atTop (𝓝 (√(2 * A * τstar))) := by
  let d (n : ℕ) := discretePileUpExtent (x n)
  let J := pileUpStaircaseIndex d
  let τ := discretePileUpThresholdDrive τstar
  let q (n : ℕ) := τ n * √(d n)
  let K := √(2 * A * τstar)
  obtain ⟨_, hd, hq⟩ := discretePileUp_hallPetch_threshold_limit x A τstar hA hτstar hx hbal
  change Tendsto d atTop atTop at hd
  change Tendsto q atTop (𝓝 K) at hq
  have hJ := staircase_index_tendsto d hd
  refine ⟨hJ, ?_⟩
  change Tendsto (fun L => τ (J L) * √L) atTop (𝓝 K)
  have hlower := hq.comp hJ
  have hsuc : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hratio : Tendsto (fun n => τ n / τ (n + 1)) atTop (𝓝 1) :=
    staircase_drive_ratio_limit τstar hτstar
  have hupper := (hratio.mul (hq.comp hsuc)).comp hJ
  rw [one_mul] at hupper
  have hτ (n : ℕ) : 0 < τ n := by unfold τ discretePileUpThresholdDrive; positivity
  have hfit : ∀ᶠ L in atTop, ∃ n, d n ≤ L :=
    (eventually_ge_atTop (d 0)).mono fun _ hL => ⟨0, hL⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [hfit] with L hL
    have h := (pileUp_staircase_index_fits d hd L hL).1
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (hτ (J L)).le
  · filter_upwards [hfit] with L hL
    have h := (pileUp_staircase_index_fits d hd L hL).2.1
    calc
      τ (J L) * √L ≤ τ (J L) * √(d (J L + 1)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h.le) (hτ (J L)).le
      _ = (τ (J L) / τ (J L + 1)) * q (J L + 1) := by
        unfold q
        field_simp [(hτ (J L + 1)).ne']

/-- The uniquely determined actual threshold family gives a fitting staircase
with the resolved-shear Hall–Petch coefficient for large imposed widths. -/
theorem discretePileUp_threshold_staircase_limit (p A τstar : ℝ) (hA : 0 < A) (hτstar : 0 < τstar) :
    ∃! x : (n : ℕ) → Fin (n + 2) → ℝ,
      (∀ n, (x n) 0 = p ∧ StrictMono (x n) ∧
        ∀ i : Fin (n + 2), i ≠ 0 →
          discretePileUpDrive (x n) A (discretePileUpThresholdDrive τstar n) i = 0) ∧
      Tendsto (pileUpStaircaseIndex (fun n => discretePileUpExtent (x n))) atTop atTop ∧
      Tendsto (fun L => discretePileUpThresholdDrive τstar
          (pileUpStaircaseIndex (fun n => discretePileUpExtent (x n)) L) * √L)
        atTop (𝓝 (√(2 * A * τstar))) := by
  let τ := discretePileUpThresholdDrive τstar
  have hτ (n : ℕ) : 0 < τ n := by unfold τ discretePileUpThresholdDrive; positivity
  have hex (n : ℕ) := discretePileUp_equilibrium_existsUnique (n + 1) p A (τ n) hA (hτ n)
  choose x hx using fun n => (hex n).exists
  refine ⟨x, ⟨hx, staircase_threshold_test x A τstar hA hτstar
    (fun n => (hx n).2.1) (fun n => (hx n).2.2)⟩, ?_⟩
  intro y hy
  funext n
  exact (hex n).unique (hy.1 n) (hx n)

end Coelestis.Elasticity
