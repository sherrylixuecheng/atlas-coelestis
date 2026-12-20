import CoelestisStatements.ParticlePhysics.FroissartEllipticKernel

/-!
# PP-23 · Exponential partial-wave envelope from a positive ellipse sum

A lower bound for the angular kernel implies the exponential coefficient
estimate. The explicit elliptic base dominates exp(α/2) by a factorization.
The argument takes the bounded positive partial-wave expansion on the
ellipse axis as an assumption. Analytic continuation and the sharp
cross-section coefficient require separate arguments.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.ParticlePhysics

theorem froissart_elliptic_base_ge_exp (a : ℝ) :
    Real.exp (a / 2) ≤ Real.cosh a + Real.sinh a / 2 := by
  let t := Real.exp (a / 2)
  have ht : 0 < t := Real.exp_pos _
  have hp : Real.exp a = t ^ 2 := by
    dsimp only [t]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hn : Real.exp (-a) = (t ^ 2)⁻¹ := by rw [Real.exp_neg, hp]
  rw [Real.cosh_eq, Real.sinh_eq, hp, hn]
  change t ≤ (t ^ 2 + (t ^ 2)⁻¹) / 2 + ((t ^ 2 - (t ^ 2)⁻¹) / 2) / 2
  have haux : 0 ≤ (t - 1) ^ 2 * (3 * t ^ 2 + 2 * t + 1) := by positivity
  have he : ((t ^ 2 + (t ^ 2)⁻¹) / 2 + ((t ^ 2 - (t ^ 2)⁻¹) / 2) / 2 - t) *
      (4 * t ^ 2) = (t - 1) ^ 2 * (3 * t ^ 2 + 2 * t + 1) := by
    field_simp [ht.ne'] <;> ring
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right (show 0 < 4 * t ^ 2 by positivity), he]
  exact haux

theorem froissart_ellipse_exponential_envelope (a M : ℝ) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (L : Finset ℕ) (A : ℕ → ℝ) (hA : ∀ l ∈ L, 0 ≤ A l)
    (hcap : (∑ l ∈ L, A l * ellipticLegendreKernel a l) ≤ M)
    (l : ℕ) (hl : l ∈ L) :
    A l ≤ 3 * M * Real.exp (-(a / 2) * l) := by
  have hpos := Real.exp_pos (a / 2)
  have hp : (Real.exp (a / 2)) ^ l ≤ (Real.cosh a + Real.sinh a / 2) ^ l :=
    pow_le_pow_left₀ hpos.le (froissart_elliptic_base_ge_exp a) l
  have hquot := div_le_div_of_nonneg_left (show 0 ≤ 3 * M by positivity) (pow_pos hpos l) hp
  have hexp : (Real.exp (a / 2)) ^ l = Real.exp ((a / 2) * l) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h := (froissart_elliptic_coefficient a M ha L A hA hcap l hl).trans hquot
  calc
    A l ≤ 3 * M / (Real.exp (a / 2)) ^ l := h
    _ = 3 * M * Real.exp (-(a / 2) * l) := by
      rw [hexp, show -(a / 2) * (l : ℝ) = -((a / 2) * l) by ring, Real.exp_neg,
        div_eq_mul_inv]

theorem froissart_ellipse_envelope_at_zero (a M : ℝ) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (L : Finset ℕ) (A : ℕ → ℝ) (hA : ∀ l ∈ L, 0 ≤ A l)
    (hcap : (∑ l ∈ L, A l * ellipticLegendreKernel a l) ≤ M)
    (hl : 0 ∈ L) : A 0 ≤ 3 * M := by
  simpa using froissart_ellipse_exponential_envelope a M ha hM L A hA hcap 0 hl

end Coelestis.ParticlePhysics
