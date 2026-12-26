import Mathlib
import Coelestis.Embedding.DMFTSecondOrderLocality

/-!
# EM-11 · Shell count on the hypercubic lattice

EM-11.1 and EM-11.2 (`Embedding.DMFTSecondOrderLocality`) assume that the shell of sites at
distance `r` from a fixed site in dimension `D` has at most `K D^r` sites (`hCount`). This
module derives that bound for the hypercubic lattice `ℤ^D` with the lattice (ℓ¹, hopping)
distance, with `K = 2^r`, and restates the two second-order results with only the propagator
bound `hLines` as hypothesis.

Setting. The shell around the origin is `{x ∈ ℤ^D : Σᵢ |xᵢ| = r}` (`hypercubicShell D r`);
by translation invariance of the lattice this is the shell around any site. A site at distance
`r` is the endpoint of a walk of `r` nearest-neighbour steps, each step a choice of a direction
`i ∈ Fin D` and a sign. The walk map is onto the shell, so the shell has at most `(2D)^r`
sites (`hypercubicShell_card_le`). With `D = d + 1` this is `hCount` with `K = 2^r`.

Proof sketch. Induction on `r`: a nonzero site has a nonzero coordinate; one step towards the
origin along it lowers the ℓ¹ norm by one.

Not covered: the propagator bound `|G_{0x}| ≤ C D^{-r/2}` for the scaled hopping
`t*/√(2D)` (the remaining hypothesis `hLines`), the sum over all shells and higher skeleton
orders.

Catalogue: EM-11 (discharges `hCount` of EM-11.1/EM-11.2). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Embedding

open Filter
open scoped Topology

/-- The ℓ¹ shell of radius `r` around the origin of the hypercubic lattice `ℤ^D`: the sites
at lattice (nearest-neighbour hopping) distance exactly `r`. -/
def hypercubicShell (D r : ℕ) : Finset (Fin D → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) r).filter fun x => ∑ i, |x i| = (r : ℤ)

/-- A nearest-neighbour step as a function of the direction in `Fin D`. -/
private def hypercubicStep {D : ℕ} (s : Fin D × Bool) : Fin D → ℤ :=
  Pi.single s.1 (if s.2 then 1 else -1)

/-- Endpoint of a walk of `r` nearest-neighbour steps from the origin. -/
private def hypercubicWalkEnd {D r : ℕ} (w : Fin r → Fin D × Bool) : Fin D → ℤ :=
  ∑ k, hypercubicStep (w k)

/-- Every site at ℓ¹ distance `r` from the origin is the endpoint of a walk of `r` steps. -/
private theorem exists_hypercubicWalk {D : ℕ} :
    ∀ (r : ℕ) (x : Fin D → ℤ), ∑ i, |x i| = (r : ℤ) →
      ∃ w : Fin r → Fin D × Bool, hypercubicWalkEnd w = x := by
  intro r
  induction r with
  | zero =>
    intro x hx
    refine ⟨Fin.elim0, ?_⟩
    have hx0 : x = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (x j))).1
        (by simpa using hx) i (Finset.mem_univ i)
      simpa using h
    simp [hypercubicWalkEnd, hx0]
  | succ r ih =>
    intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have : ∑ i, |x i| = 0 := by simp [hcon]
      rw [this] at hx
      omega
    set s : ℤ := if 0 < x i then 1 else -1 with hs
    set y : Fin D → ℤ := x - Pi.single i s with hy
    have hyi : |y i| = |x i| - 1 := by
      simp only [hy, Pi.sub_apply, Pi.single_eq_same, hs]
      rcases lt_or_gt_of_ne hi with hneg | hpos
      · rw [if_neg (not_lt.2 hneg.le), abs_of_neg hneg, abs_of_nonpos (by omega)]
        ring
      · rw [if_pos hpos, abs_of_pos hpos, abs_of_nonneg (by omega)]
    have hyj : ∀ j ∈ Finset.univ.erase i, |y j| = |x j| := by
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hy, Pi.single_eq_of_ne hji]
    have hysum : ∑ j, |y j| = (r : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hx ⊢
      rw [hyi, Finset.sum_congr rfl hyj]
      push_cast at hx
      linarith
    obtain ⟨w, hw⟩ := ih y hysum
    refine ⟨Fin.cons (i, decide (0 < x i)) w, ?_⟩
    rw [hypercubicWalkEnd, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change hypercubicStep (i, decide (0 < x i)) + hypercubicWalkEnd w = x
    rw [hw, hy, hypercubicStep]
    have hstep : (if decide (0 < x i) = true then (1 : ℤ) else -1) = s := by
      simp [hs]
    simp only [hstep]
    abel

/-- **Shell count.** The ℓ¹ shell of radius `r` in `ℤ^D` has at most `(2D)^r` sites. -/
theorem hypercubicShell_card_le (D r : ℕ) : (hypercubicShell D r).card ≤ (2 * D) ^ r := by
  have hsub : hypercubicShell D r ⊆
      (Finset.univ : Finset (Fin r → Fin D × Bool)).image hypercubicWalkEnd := by
    intro x hx
    have hx' : ∑ i, |x i| = (r : ℤ) := (Finset.mem_filter.1 hx).2
    obtain ⟨w, hw⟩ := exists_hypercubicWalk r x hx'
    exact Finset.mem_image.2 ⟨w, Finset.mem_univ _, hw⟩
  calc (hypercubicShell D r).card
      ≤ ((Finset.univ : Finset (Fin r → Fin D × Bool)).image hypercubicWalkEnd).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin r → Fin D × Bool)).card := Finset.card_image_le
    _ = (2 * D) ^ r := by
        simp [Finset.card_univ, Fintype.card_prod, mul_comm]

/-- **EM-11 shell hypothesis, derived.** For `D = d + 1` the hypercubic shell satisfies the
bound `hCount` of EM-11.1 with `K = 2^r`. -/
theorem hypercubicShell_card_le_real (d r : ℕ) :
    ((hypercubicShell (d + 1) r).card : ℝ) ≤ 2 ^ r * ((d : ℝ) + 1) ^ r := by
  have h := hypercubicShell_card_le (d + 1) r
  have h' : ((hypercubicShell (d + 1) r).card : ℝ) ≤ (((2 * (d + 1)) ^ r : ℕ) : ℝ) := by
    exact_mod_cast h
  calc _ ≤ (((2 * (d + 1)) ^ r : ℕ) : ℝ) := h'
    _ = 2 ^ r * ((d : ℝ) + 1) ^ r := by push_cast; rw [mul_pow]

/-- **EM-11.1 on the hypercubic lattice.** On the ℓ¹ shell of radius `r` in `ℤ^(d+1)`, under
the propagator bound alone, the summed absolute second-order term is at most
`‖U‖² 2^r C³ / (√(d+1))^r`. -/
theorem hubbardSecondOrder_hypercubic_shell_bound (d r : ℕ) (U C : ℝ)
    (forwardSame forwardOpp reverseOpp : (Fin (d + 1) → ℤ) → ℂ)
    (hLineConst : 0 ≤ C)
    (hLines : ∀ j ∈ hypercubicShell (d + 1) r,
      ‖forwardSame j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r ∧
      ‖forwardOpp j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r ∧
      ‖reverseOpp j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r) :
    ∑ j ∈ hypercubicShell (d + 1) r,
        ‖hubbardSecondOrderTerm U (forwardSame j) (forwardOpp j) (reverseOpp j)‖
      ≤ ‖U‖ ^ 2 * 2 ^ r * C ^ 3 / (Real.sqrt ((d : ℝ) + 1)) ^ r :=
  hubbardSecondOrder_shell_bound (hypercubicShell (d + 1) r) d r U C (2 ^ r)
    forwardSame forwardOpp reverseOpp hLineConst (hypercubicShell_card_le_real d r) hLines

/-- **EM-11.2 on the hypercubic lattice.** At fixed positive distance `r`, the summed absolute
second-order term on the ℓ¹ shell of `ℤ^(d+1)` tends to zero as `d → ∞`, under the uniform
propagator bound alone. -/
theorem hubbardSecondOrder_hypercubic_shell_tendsto_zero (r : ℕ) (hr : 0 < r) (U C : ℝ)
    (forwardSame forwardOpp reverseOpp : (d : ℕ) → (Fin (d + 1) → ℤ) → ℂ)
    (hLineConst : 0 ≤ C)
    (hLines : ∀ d j, j ∈ hypercubicShell (d + 1) r →
      ‖forwardSame d j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r ∧
      ‖forwardOpp d j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r ∧
      ‖reverseOpp d j‖ ≤ C / (Real.sqrt ((d : ℝ) + 1)) ^ r) :
    Tendsto (fun d : ℕ =>
      ∑ j ∈ hypercubicShell (d + 1) r,
        ‖hubbardSecondOrderTerm U (forwardSame d j) (forwardOpp d j) (reverseOpp d j)‖)
      atTop (𝓝 0) :=
  hubbardSecondOrder_shell_tendsto_zero (Site := fun d => Fin (d + 1) → ℤ)
    (fun d => hypercubicShell (d + 1) r) r hr U C (2 ^ r) forwardSame forwardOpp reverseOpp
    hLineConst (fun d => hypercubicShell_card_le_real d r) hLines

end Coelestis.Embedding
