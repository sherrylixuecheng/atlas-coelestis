import Coelestis.CriticalPhenomena.BerlinKacFiniteSaddle
import Mathlib

/-!
# CP-19 · Condensation of the finite spherical zero mode

Split the finite saddle equation into its unique zero mode and positive
modes. When the zero-mass excited resolvent density is strictly below
the inverse temperature, the zero-mode density is at least the gap
between the two densities and the saddle mass is at most of order
inverse volume. The error from replacing the excited resolvent by its
massless value is controlled by the sum of the squared inverse gaps.
This supplies a finite-size step toward the thermodynamic criterion.
-/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

/-- Low-temperature finite saddle with a single zero mode. -/
theorem berlinKac_zero_mode_condenses {ι : Type*} [Fintype ι] [DecidableEq ι]
    (gap : ι → ℝ) (z : ι) (β m δ : ℝ)
    (hm : 0 < m) (hδ : 0 < δ) (hz : gap z = 0)
    (hgap : ∀ i ≠ z, 0 < gap i)
    (hsaddle : berlinKacResolvent gap m = (Fintype.card ι : ℝ) * β)
    (hdeficit : (∑ i ∈ Finset.univ.erase z, (gap i)⁻¹) ≤ (Fintype.card ι : ℝ) * (β - δ)) :
    (Fintype.card ι : ℝ) * δ ≤ m⁻¹ ∧
      m ≤ ((Fintype.card ι : ℝ) * δ)⁻¹ ∧
      m⁻¹ - ((Fintype.card ι : ℝ) * β - ∑ i ∈ Finset.univ.erase z, (gap i)⁻¹) ≤
        m * ∑ i ∈ Finset.univ.erase z, (gap i)⁻¹ ^ 2 := by
  let s := Finset.univ.erase z
  have hsplit : (∑ i ∈ s, (m + gap i)⁻¹) + m⁻¹ = (Fintype.card ι : ℝ) * β := by
    unfold berlinKacResolvent at hsaddle
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z), hz, add_zero] at hsaddle
    exact hsaddle
  have hmono : (∑ i ∈ s, (m + gap i)⁻¹) ≤ ∑ i ∈ s, (gap i)⁻¹ := by
    apply Finset.sum_le_sum
    intro i hi
    have hp := hgap i (Finset.mem_erase.mp hi).1
    exact inv_anti₀ hp (by linarith)
  have hzero : (Fintype.card ι : ℝ) * δ ≤ m⁻¹ := by
    change (∑ i ∈ s, (gap i)⁻¹) ≤ _ at hdeficit
    linarith
  have hc : 0 < (Fintype.card ι : ℝ) := by
    haveI : Nonempty ι := ⟨z⟩
    exact_mod_cast Fintype.card_pos (α := ι)
  refine ⟨hzero, ?_, ?_⟩
  · simpa using inv_anti₀ (mul_pos hc hδ) hzero
  · change m⁻¹ - ((Fintype.card ι : ℝ) * β - ∑ i ∈ s, (gap i)⁻¹) ≤
      m * ∑ i ∈ s, (gap i)⁻¹ ^ 2
    rw [← hsplit]
    calc
      _ = ∑ i ∈ s, ((gap i)⁻¹ - (m + gap i)⁻¹) := by
        rw [Finset.sum_sub_distrib]
        ring
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        have hp := hgap i (Finset.mem_erase.mp hi).1
        have hden := add_pos hm hp
        have hterm : (gap i)⁻¹ - (m + gap i)⁻¹ =
            m * ((gap i)⁻¹ * (m + gap i)⁻¹) := by
          field_simp [hp.ne', hden.ne']
          <;> ring
        rw [hterm, pow_two]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (inv_anti₀ hp (by linarith)) (inv_nonneg.2 hp.le)) hm.le

end Coelestis.CriticalPhenomena
