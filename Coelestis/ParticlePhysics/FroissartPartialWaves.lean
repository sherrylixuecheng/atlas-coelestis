import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Log-squared growth from partial-wave bounds (PP-39, toward PP-23)

The absorptive partial waves have weights `2ℓ+1`, a unit unitarity cap and a geometric tail.
Sum the low waves and the geometric tail separately. At dimensionless squared energy `s`,
assume the decay envelope `s^N exp(-ℓ/√s)` and normalize the weighted sum by `s`.
The cutoff `⌈√s N log s⌉` then yields a log-squared bound. Derivation of the wave envelope
from the scattering amplitude, the optical-theorem normalization, the sharp coefficient,
and the Pomeranchuk theorem are outside this model.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.ParticlePhysics

/-- A unit cap below the cutoff and geometric decay above it bound the weighted sum. -/
theorem partial_wave_cutoff_bound (a : ℕ → ℝ) (L : ℕ) {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hNonneg : ∀ ℓ, 0 ≤ a ℓ)
    (hUnitarity : ∀ ℓ, a ℓ ≤ 1) (hTail : ∀ j, a (j + L) ≤ q ^ j) :
    (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) * a ℓ) ≤ ((L : ℝ) + 2 * (1 - q)⁻¹) ^ 2 := by
  let f (ℓ : ℕ) : ℝ := (2 * (ℓ : ℝ) + 1) * a ℓ
  let B : ℝ := (1 - q)⁻¹
  have hB : 1 ≤ B := by
    dsimp [B]
    rw [← one_div]
    apply (le_div_iff₀ (by linarith : 0 < 1 - q)).2
    linarith
  have hGeo := (hasSum_geometric_of_lt_one hq hq').mul_left (2 * (L : ℝ) + 1)
  have hWeighted := (hasSum_coe_mul_geometric_of_norm_lt_one'
    (show ‖q‖ < 1 by simpa [Real.norm_eq_abs, abs_of_nonneg hq] using hq')).mul_left 2
  have hMajorant : HasSum
      (fun j : ℕ => (2 * ((j : ℝ) + L) + 1) * q ^ j)
      ((2 * (L : ℝ) + 1) * B + 2 * (q * B ^ 2)) := by
    convert hGeo.add hWeighted using 1
    · funext j
      ring
    · simp [B, Ring.inverse_eq_inv]
  have hTailLe (j : ℕ) : f (j + L) ≤ (2 * ((j : ℝ) + L) + 1) * q ^ j := by
    dsimp [f]
    push_cast
    exact mul_le_mul_of_nonneg_left (hTail j) (by positivity)
  have hTailSummable : Summable (fun j => f (j + L)) :=
    hMajorant.summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (hNonneg (j + L))) hTailLe
  have hSummable : Summable f := (summable_nat_add_iff L).mp hTailSummable
  have hTailBound := hTailSummable.tsum_le_tsum hTailLe hMajorant.summable
  rw [hMajorant.tsum_eq] at hTailBound
  have hOddSum (n : ℕ) : (∑ j ∈ Finset.range n, (2 * (j : ℝ) + 1)) = (n : ℝ) ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring
  have hLow : (∑ j ∈ Finset.range L, f j) ≤ (L : ℝ) ^ 2 := by
    rw [← hOddSum L]
    exact Finset.sum_le_sum fun j _ => by
      dsimp [f]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hUnitarity j) (by positivity : 0 ≤ 2 * (j : ℝ) + 1)
  change (∑' ℓ : ℕ, f ℓ) ≤ _
  rw [← hSummable.sum_add_tsum_nat_add L]
  have hQB : q * B ^ 2 ≤ B ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq'.le (sq_nonneg B)
  have hBB : B ≤ B ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ B by linarith) (show 0 ≤ B - 1 by linarith)]
  nlinarith [show 0 ≤ (L : ℝ) * B from mul_nonneg (by positivity) (by linarith)]

/-- A polynomially prefactored exponential envelope gives reduced log-squared growth. -/
theorem partial_wave_log_sq (a : ℕ → ℝ) {s : ℝ} (N : ℕ)
    (hs : Real.exp 1 ≤ s) (hNonneg : ∀ ℓ, 0 ≤ a ℓ) (hUnitarity : ∀ ℓ, a ℓ ≤ 1)
    (hEnvelope : ∀ ℓ : ℕ, a ℓ ≤ s ^ N * Real.exp (-(ℓ : ℝ) / Real.sqrt s)) :
    (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) * a ℓ) / s ≤ ((N : ℝ) + 5) ^ 2 * Real.log s ^ 2 := by
  have hs0 : 0 < s := (Real.exp_pos 1).trans_le hs
  have hs1 : 1 ≤ s := by linarith [Real.add_one_le_exp 1]
  have hLog : 1 ≤ Real.log s := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hs
  let R := Real.sqrt s
  have hR1 : 1 ≤ R := (Real.le_sqrt (by norm_num) hs0.le).2 (by simpa using hs1)
  have hR : 0 < R := by linarith
  let L := ⌈R * (N : ℝ) * Real.log s⌉₊
  let q := Real.exp (-(1 / R))
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hCut : ((N : ℝ) * Real.log s) ≤ (L : ℝ) / R := by
    apply (le_div_iff₀ hR).2
    convert Nat.le_ceil (R * (N : ℝ) * Real.log s) using 1
    ring
  have hTail (j : ℕ) : a (j + L) ≤ q ^ j := by
    refine (hEnvelope (j + L)).trans ?_
    rw [← Real.exp_log hs0, ← Real.exp_natCast_mul, ← Real.exp_add]
    rw [show Real.sqrt (Real.exp (Real.log s)) = R by rw [Real.exp_log hs0]]
    change Real.exp ((N : ℝ) * Real.log s + (-((j + L : ℕ) : ℝ) / R)) ≤ q ^ j
    rw [show q ^ j = Real.exp ((j : ℝ) * -(1 / R)) from (Real.exp_natCast_mul j _).symm]
    apply Real.exp_le_exp.mpr
    push_cast
    rw [neg_div, add_div]
    rw [mul_neg, mul_one_div]
    linarith
  have hQ : (1 + R) * q ≤ R := by
    dsimp [q]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    calc
      1 + R = R * (1 / R + 1) := by field_simp
      _ ≤ R * Real.exp (1 / R) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hR.le
  have hB : (1 - q)⁻¹ ≤ 1 + R := by
    rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - q)).2
    linarith
  have hL : (L : ℝ) ≤ R * (N : ℝ) * Real.log s + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ R * (N : ℝ) * Real.log s)).le
  have hScale : (L : ℝ) + 2 * (1 - q)⁻¹ ≤ R * ((N : ℝ) + 5) * Real.log s := by
    nlinarith [mul_le_mul_of_nonneg_left hLog hR.le]
  have hNorm := partial_wave_cutoff_bound a L hq hq' hNonneg hUnitarity hTail
  apply (div_le_iff₀ hs0).2
  refine hNorm.trans ((pow_le_pow_left₀ (by positivity) hScale 2).trans_eq ?_)
  have hRsq : R ^ 2 = s := Real.sq_sqrt hs0.le
  calc
    (R * ((N : ℝ) + 5) * Real.log s) ^ 2 =
        ((N : ℝ) + 5) ^ 2 * Real.log s ^ 2 * R ^ 2 := by ring
    _ = _ := by rw [hRsq]

end Coelestis.ParticlePhysics
