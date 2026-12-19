import Mathlib.Analysis.Complex.Basic

/-!
# CP-08 · Lee–Yang zeros of a finite open Ising chain

The list contains one edge weight per bond of a nonempty open chain. Aligned
spins have normalized bond weight 1, and opposed spins have bond weight
`a = exp(-2 β J)`. Thus `0 < a ≤ 1` is the finite ferromagnetic range, and
the theorem also permits its endpoint `a = 0`. One spin orientation carries
the common complex fugacity `z` per site and the other has weight 1.
The two partial sums condition on the endpoint spin and can be computed by
prepending one site at a time. The two endpoint sums have strictly unequal moduli off the unit circle,
by induction on the chain using the bond weights. General finite graphs
and infinite-volume limits are outside this theorem.
-/

namespace Coelestis.CriticalPhenomena

/-- Normalized configuration sums for the two endpoint spin orientations. -/
noncomputable def leeYangChainEnds (z : ℂ) : List ℝ → ℂ × ℂ
  | [] => (1, z)
  | a :: tail =>
    let (p, q) := leeYangChainEnds z tail
    (p + (a : ℂ) * q, z * (q + (a : ℂ) * p))

/-- Reduced partition function of the open chain in a common fugacity. -/
noncomputable def leeYangChainPartition (weights : List ℝ) (z : ℂ) : ℂ :=
  (leeYangChainEnds z weights).1 + (leeYangChainEnds z weights).2

private lemma leeYang_mix_norm_sq (a : ℝ) (p q : ℂ) :
    ‖p + (a : ℂ) * q‖ ^ 2 - ‖q + (a : ℂ) * p‖ ^ 2 =
      (1 - a ^ 2) * (‖p‖ ^ 2 - ‖q‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma leeYang_mix_dominance {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {p q : ℂ} (h : ‖q‖ < ‖p‖) :
    ‖q + (a : ℂ) * p‖ ≤ ‖p + (a : ℂ) * q‖ ∧ 0 < ‖p + (a : ℂ) * q‖ := by
  have hpq := (sq_le_sq₀ (norm_nonneg q) (norm_nonneg p)).mpr h.le
  have haSq : a ^ 2 ≤ 1 := pow_le_one₀ ha.1 ha.2
  have hDiff := mul_nonneg (sub_nonneg.mpr haSq) (sub_nonneg.mpr hpq)
  rw [← leeYang_mix_norm_sq] at hDiff
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp hDiff), ?_⟩
  apply norm_pos_iff.mpr
  intro hZero
  have hNorm := congrArg norm (eq_neg_of_add_eq_zero_left hZero)
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1] at hNorm
  exact h.not_ge (hNorm.trans_le (mul_le_of_le_one_left (norm_nonneg q) ha.2))

private lemma leeYang_chain_inside {z : ℂ} (hz : ‖z‖ < 1) (weights : List ℝ)
    (hWeights : ∀ a ∈ weights, a ∈ Set.Icc (0 : ℝ) 1) :
    ‖(leeYangChainEnds z weights).2‖ < ‖(leeYangChainEnds z weights).1‖ := by
  induction weights with
  | nil => simpa [leeYangChainEnds] using hz
  | cons a tail ih =>
    obtain ⟨hMix, hPos⟩ := leeYang_mix_dominance
      (hWeights a List.mem_cons_self)
      (ih fun b hb => hWeights b (List.mem_cons_of_mem _ hb))
    change ‖z * ((leeYangChainEnds z tail).2 + (a : ℂ) * (leeYangChainEnds z tail).1)‖ <
      ‖(leeYangChainEnds z tail).1 + (a : ℂ) * (leeYangChainEnds z tail).2‖
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hMix (norm_nonneg z)).trans_lt
      (mul_lt_of_lt_one_left hPos hz)

private lemma leeYang_chain_outside {z : ℂ} (hz : 1 < ‖z‖) (weights : List ℝ)
    (hWeights : ∀ a ∈ weights, a ∈ Set.Icc (0 : ℝ) 1) :
    ‖(leeYangChainEnds z weights).1‖ < ‖(leeYangChainEnds z weights).2‖ := by
  induction weights with
  | nil => simpa [leeYangChainEnds] using hz
  | cons a tail ih =>
    obtain ⟨hMix, hPos⟩ := leeYang_mix_dominance
      (hWeights a List.mem_cons_self)
      (ih fun b hb => hWeights b (List.mem_cons_of_mem _ hb))
    change ‖(leeYangChainEnds z tail).1 + (a : ℂ) * (leeYangChainEnds z tail).2‖ <
      ‖z * ((leeYangChainEnds z tail).2 + (a : ℂ) * (leeYangChainEnds z tail).1)‖
    rw [norm_mul]
    exact hMix.trans_lt (lt_mul_of_one_lt_left hPos hz)

/-- Every zero of the reduced partition function of a ferromagnetic open chain
lies on the unit circle. The edge weights may vary along the chain. -/
theorem leeYangChain_norm_eq_one_of_zero (weights : List ℝ)
    (hWeights : ∀ a ∈ weights, a ∈ Set.Icc (0 : ℝ) 1)
    {z : ℂ} (hZero : leeYangChainPartition weights z = 0) : ‖z‖ = 1 := by
  have hEq := congrArg norm (eq_neg_of_add_eq_zero_left hZero)
  rw [norm_neg] at hEq
  apply le_antisymm
  · exact le_of_not_gt fun hz => (leeYang_chain_outside hz weights hWeights).ne hEq
  · exact le_of_not_gt fun hz => (leeYang_chain_inside hz weights hWeights).ne hEq.symm

end Coelestis.CriticalPhenomena
