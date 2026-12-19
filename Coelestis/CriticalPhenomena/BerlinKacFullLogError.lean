import Coelestis.CriticalPhenomena.BerlinKacZeroMode

/-!
# CP-19 · Finite-volume suppression of the spherical model's zero-mode logarithm

The condensed saddle provides an upper bound on its mass, while positivity
of the excited resolvent gives a lower bound. Thus the zero-mode logarithm
and the change in the excited log determinant together have a controlled
normalized error. Convergence of the excited-mode logarithmic Riemann
sum and identification with the partition free energy remain separate.

## CP-19 · Excited-mode logarithmic free-energy error

The excited-mode log-determinant changes by at most the mass times
the zero-mass excited resolvent. In the finite condensed regime
the normalized perturbation is at most (β−δ)/(Vδ), where V is the
number of modes. This treats the positive modes only. Their lattice
Riemann sum, the zero-mode logarithm and the identification of the
saddle action with the spherical free energy need further analysis.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

theorem berlinKac_excited_log_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (gap : ι → ℝ) (z : ι) (β m δ : ℝ)
    (hm : 0 < m) (hδ : 0 < δ) (hz : gap z = 0) (hg : ∀ i ≠ z, 0 < gap i)
    (hsaddle : berlinKacResolvent gap m = (Fintype.card ι : ℝ) * β)
    (hdeficit : (∑ i ∈ Finset.univ.erase z, (gap i)⁻¹) ≤
      (Fintype.card ι : ℝ) * (β - δ)) :
    let error := ∑ i ∈ Finset.univ.erase z, (Real.log (m + gap i) - Real.log (gap i))
    0 ≤ error ∧ error ≤ (β - δ) / δ := by
  intro error
  have hV : 0 < (Fintype.card ι : ℝ) := by
    haveI : Nonempty ι := ⟨z⟩
    exact_mod_cast Fintype.card_pos (α := ι)
  have hb : 0 ≤ β - δ :=
    nonneg_of_mul_nonneg_right
      ((Finset.sum_nonneg fun i hi => (inv_pos.mpr (hg i (Finset.mem_erase.mp hi).1)).le)
        |>.trans hdeficit) hV
  have hmUpper := (berlinKac_zero_mode_condenses gap z β m δ hm hδ hz hg hsaddle hdeficit).2.1
  have hterm (i : ι) (hi : i ∈ Finset.univ.erase z) :
      0 ≤ Real.log (m + gap i) - Real.log (gap i) ∧
      Real.log (m + gap i) - Real.log (gap i) ≤ m * (gap i)⁻¹ := by
    have hp := hg i (Finset.mem_erase.mp hi).1
    have hp' : 0 < m + gap i := add_pos hm hp
    refine ⟨sub_nonneg.mpr (Real.log_le_log hp (by linarith)), ?_⟩
    rw [← Real.log_div hp'.ne' hp.ne']
    calc
      _ ≤ (m + gap i) / gap i - 1 := Real.log_le_sub_one_of_pos (div_pos hp' hp)
      _ = _ := by rw [add_div, div_self hp.ne', add_sub_cancel_right, div_eq_mul_inv]
  constructor
  · exact Finset.sum_nonneg fun i hi => (hterm i hi).1
  · calc
      error ≤ m * ∑ i ∈ Finset.univ.erase z, (gap i)⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi => (hterm i hi).2
      _ ≤ m * ((Fintype.card ι : ℝ) * (β - δ)) :=
        mul_le_mul_of_nonneg_left hdeficit hm.le
      _ ≤ ((Fintype.card ι : ℝ) * δ)⁻¹ * ((Fintype.card ι : ℝ) * (β - δ)) :=
        mul_le_mul_of_nonneg_right hmUpper (mul_nonneg hV.le hb)
      _ = (β - δ) / δ := by field_simp [hV.ne', hδ.ne'] <;> ring

/-- Bound the full log determinant relative to the massless excited modes
at a condensed saddle. The bound is of order logarithmic volume over volume. -/
theorem berlinKac_full_log_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (gap : ι → ℝ) (z : ι) (β m δ : ℝ)
    (hm : 0 < m) (hδ : 0 < δ) (hz : gap z = 0) (hg : ∀ i ≠ z, 0 < gap i)
    (hsaddle : berlinKacResolvent gap m = (Fintype.card ι : ℝ) * β)
    (hdeficit : (∑ i ∈ Finset.univ.erase z, (gap i)⁻¹) ≤
      (Fintype.card ι : ℝ) * (β - δ))
    (hlarge : 1 ≤ (Fintype.card ι : ℝ) * δ) :
    |((∑ i, Real.log (m + gap i)) -
      ∑ i ∈ Finset.univ.erase z, Real.log (gap i)) / (Fintype.card ι : ℝ)| ≤
    (Real.log ((Fintype.card ι : ℝ) * β) + (β - δ) / δ) / (Fintype.card ι : ℝ) := by
  let S := Finset.univ.erase z
  let V := (Fintype.card ι : ℝ)
  have hV : 0 < V := by
    haveI : Nonempty ι := ⟨z⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hupper : m ≤ (V * δ)⁻¹ :=
    (berlinKac_zero_mode_condenses gap z β m δ hm hδ hz hg hsaddle hdeficit).2.1
  have hpos (i : ι) (hi : i ∈ S) : 0 < m + gap i :=
    add_pos hm (hg i (Finset.mem_erase.mp hi).1)
  have hinv : m⁻¹ ≤ V * β := by
    have hsplit := hsaddle
    unfold berlinKacResolvent at hsplit
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z), hz, add_zero] at hsplit
    have hnonneg : 0 ≤ ∑ i ∈ S, (m + gap i)⁻¹ :=
      Finset.sum_nonneg fun i hi => (inv_pos.mpr (hpos i hi)).le
    change (∑ i ∈ S, (m + gap i)⁻¹) + m⁻¹ = V * β at hsplit
    linarith
  have hm1 : m ≤ 1 := hupper.trans (by simpa using inv_anti₀ zero_lt_one hlarge)
  have hlog : |Real.log m| ≤ Real.log (V * β) := by
    have hle : Real.log m ≤ 0 := Real.log_nonpos hm.le hm1
    rw [abs_of_nonpos hle, ← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr hm) hinv
  have hexc := berlinKac_excited_log_error gap z β m δ hm hδ hz hg hsaddle hdeficit
  let e := ∑ i ∈ S, (Real.log (m + gap i) - Real.log (gap i))
  have he : 0 ≤ e ∧ e ≤ (β - δ) / δ := hexc
  have hsplit : (∑ i, Real.log (m + gap i)) -
      (∑ i ∈ S, Real.log (gap i)) = Real.log m + e := by
    dsimp only [e, S]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z), hz, add_zero, Finset.sum_sub_distrib]
    ring
  change |((∑ i, Real.log (m + gap i)) -
      ∑ i ∈ S, Real.log (gap i)) / V| ≤ _
  rw [hsplit, abs_div, abs_of_pos hV]
  exact div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add hlog (by simpa [abs_of_nonneg he.1] using he.2))) hV.le

end Coelestis.CriticalPhenomena
