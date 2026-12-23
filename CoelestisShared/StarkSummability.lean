import Mathlib

/-!
# Analytic certificates for the Wannier–Stark ℓ² states

The proof and statement modules use the same square-summability certificate
when constructing the lattice Hilbert-space state (BS-43). At any fixed
complex argument, the factorial bound on the defining Bessel series gives
absolute summability. Reflection handles negative orders, and translation
gives the integer-lattice form. The absolute sum bounds each magnitude.
-/

set_option autoImplicit false
open Complex

namespace CoelestisShared.StarkSummability

/-- Uniform majorant in the nonnegative integer order. -/
theorem besselMajorant (z : ℂ) (n : ℕ) :
    ‖besselJ (n : ℂ) z‖ ≤ (‖z / 2‖ ^ n / (n.factorial : ℝ)) *
      ∑' k : ℕ, ‖-((z / 2) ^ 2)‖ ^ k / (k.factorial : ℝ) := by
  let w := -((z / 2) ^ 2)
  let b : Multiset ℂ := {(n : ℂ) + 1}
  let a : ℂ := (z / 2) ^ n
  let term (k : ℕ) := a * (w ^ k * regularizedHGFunCoeff 0 b k)
  let bound (k : ℕ) := (‖z / 2‖ ^ n / (n.factorial : ℝ)) * (‖w‖ ^ k / (k.factorial : ℝ))
  have hterm : Summable term := (summable_pow_mul_regularizedHGFunCoeff_zero w).mul_left a
  have hsum : besselJ (n : ℂ) z = ∑' k : ℕ, term k := by
    simp only [besselJ_def, Complex.cpow_natCast]
    have hseries : regularizedHGFun 0 b w = ∑' k : ℕ, w ^ k * regularizedHGFunCoeff 0 b k := by
      simp [regularizedHGFun, FormalMultilinearSeries.sum]
    change a * regularizedHGFun 0 b w = _
    rw [hseries]
    exact tsum_mul_left.symm
  have hcoefficient (k : ℕ) :
      regularizedHGFunCoeff 0 b k = 1 / ((k.factorial : ℂ) * ((n + k).factorial : ℂ)) := by
    have hindex : ((n : ℂ) + 1) + k = ((n + k : ℕ) : ℂ) + 1 := by
      push_cast
      ring
    simp only [regularizedHGFunCoeff, b, Multiset.map_zero, Multiset.prod_zero,
      Multiset.map_singleton, Multiset.prod_singleton, hindex, Gamma_nat_eq_factorial]
  have hbound (k : ℕ) : ‖term k‖ ≤ bound k := by
    have hfact : (n.factorial : ℝ) ≤ ((n + k).factorial : ℝ) :=
      by exact_mod_cast Nat.factorial_le (Nat.le_add_right n k)
    have hdenom : (k.factorial : ℝ) * (n.factorial : ℝ) ≤
        (k.factorial : ℝ) * ((n + k).factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hfact (Nat.cast_nonneg _)
    calc
      _ = (‖z / 2‖ ^ n * ‖w‖ ^ k) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ)) := by
        simp only [term, a, hcoefficient, norm_mul, norm_pow, norm_div,
          Complex.norm_natCast, mul_one_div]
        rw [← mul_div_assoc]
      _ ≤ (‖z / 2‖ ^ n * ‖w‖ ^ k) / ((k.factorial : ℝ) * (n.factorial : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom
      _ = bound k := by
        dsimp only [bound]
        rw [div_mul_div_comm, mul_comm (n.factorial : ℝ)]
  calc
    _ = ‖∑' k : ℕ, term k‖ := congrArg norm hsum
    _ ≤ ∑' k : ℕ, ‖term k‖ := norm_tsum_le_tsum_norm hterm.norm
    _ ≤ ∑' k : ℕ, bound k := hterm.norm.tsum_le_tsum hbound
      ((Real.summable_pow_div_factorial ‖w‖).mul_left _)
    _ = _ := by simp only [bound, w, tsum_mul_left]

/-- Both tails of the integer-order Bessel family are absolutely summable. -/
theorem besselSummable (z : ℂ) :
    Summable (fun m : ℤ => ‖besselJ (m : ℂ) z‖) := by
  have hNat : Summable (fun n : ℕ => ‖besselJ (n : ℂ) z‖) := by
    let C := ∑' k : ℕ, ‖-((z / 2) ^ 2)‖ ^ k / (k.factorial : ℝ)
    have hMaj : Summable (fun n : ℕ => ‖z / 2‖ ^ n / (n.factorial : ℝ) * C) :=
      (Real.summable_pow_div_factorial ‖z / 2‖).mul_right C
    exact hMaj.of_nonneg_of_le (fun _ => norm_nonneg _) (besselMajorant z)
  have reflect (m : ℤ) : ‖besselJ (-(m : ℂ)) z‖ = ‖besselJ (m : ℂ) z‖ := by
    rw [besselJ_neg_int, norm_mul, Complex.norm_zpow, norm_neg, norm_one,
      one_zpow, one_mul]
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · simpa only [Int.cast_natCast] using hNat
  · refine hNat.congr (fun n => ?_)
    simpa only [Int.cast_neg, Int.cast_natCast] using (reflect (n : ℤ)).symm

/-- Each integer translate of the Bessel coefficients is square summable. -/
theorem translatedBesselSummableSq (z : ℂ) (n : ℤ) :
    Summable (fun m : ℤ => ‖besselJ ((m - n : ℤ) : ℂ) z‖ ^ 2) := by
  let magnitude (m : ℤ) := ‖besselJ ((m - n : ℤ) : ℂ) z‖
  have hs : Summable magnitude := by
    exact
      (besselSummable z).comp_injective
        (show Function.Injective (fun m : ℤ => m - n) from fun _ _ h => sub_left_inj.mp h)
  let total := ∑' m : ℤ, magnitude m
  have hle (m : ℤ) : magnitude m ≤ total := hs.le_tsum m (fun _ _ => norm_nonneg _)
  refine Summable.of_nonneg_of_le (f := fun m => magnitude m * total)
    (fun _ => sq_nonneg _) ?_ (hs.mul_right total)
  intro m
  rw [show ‖besselJ ((m - n : ℤ) : ℂ) z‖ = magnitude m from rfl, pow_two]
  exact mul_le_mul_of_nonneg_left (hle m) (norm_nonneg _)

end CoelestisShared.StarkSummability
