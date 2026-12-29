import Coelestis.ParticlePhysics.FroissartPartialWaves

/-!
# PP-21 · Leading log-squared coefficient in the exponential-envelope model

At dimensionless squared energy `s ≥ exp 1`, assume nonnegative
partial waves bounded by one and by
`exp(N log s - ℓ/(sqrt s / κ))`, with `N ≥ 0` and `κ > 0`.
A ceiling cutoff gives reduced growth at most
`((N/κ) log s + 3 + 2/κ)^2`. Thus the leading coefficient is at most
`(N/κ)^2`. A unit profile below the floor cutoff satisfies the same
envelope and has the complementary bound with additive error one.
It demonstrates sharpness within the given numerical model. The
analytic origin of the envelope, crossing, and the physical
optical-theorem prefactor are separate.

The physical setting is Froissart, Phys. Rev. 123, 1053 (1961),
DOI 10.1103/PhysRev.123.1053.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.ParticlePhysics

/-- Weighted absorptive wave sum with the dimensionless energy normalization. -/
noncomputable def froissartReducedSum (s : ℝ) (a : ℕ → ℝ) : ℝ :=
  (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) * a ℓ) / s

/-- The finite profile filling every wave below the threshold of the envelope. -/
noncomputable def froissartFilledCutoff (s N κ : ℝ) (ℓ : ℕ) : ℝ :=
  if ℓ < ⌊Real.sqrt s / κ * N * Real.log s⌋₊ then 1 else 0

theorem froissart_reduced_leading_bound (a : ℕ → ℝ) {s N κ : ℝ}
    (hs : Real.exp 1 ≤ s) (hN : 0 ≤ N) (hκ : 0 < κ)
    (hNonneg : ∀ ℓ, 0 ≤ a ℓ) (hUnit : ∀ ℓ, a ℓ ≤ 1)
    (hEnvelope : ∀ ℓ : ℕ, a ℓ ≤ Real.exp (N * Real.log s - (ℓ : ℝ) / (Real.sqrt s / κ))) :
    froissartReducedSum s a ≤ (N / κ * Real.log s + 3 + 2 / κ) ^ 2 := by
  have hs0 : 0 < s := (Real.exp_pos 1).trans_le hs
  have hs1 : 1 ≤ s := by linarith [Real.add_one_le_exp 1]
  have hLog : 1 ≤ Real.log s := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hs
  let r := Real.sqrt s
  have hr1 : 1 ≤ r := (Real.le_sqrt (by norm_num) hs0.le).2 (by simpa using hs1)
  have hr : 0 < r := by linarith
  have hrs : r ^ 2 = s := Real.sq_sqrt hs0.le
  let d := r / κ
  have hd : 0 < d := div_pos hr hκ
  let X := d * N * Real.log s
  have hX : 0 ≤ X := mul_nonneg (mul_nonneg hd.le hN) (by linarith)
  let L := ⌈X⌉₊
  let q := Real.exp (-(1 / d))
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hcut : N * Real.log s ≤ (L : ℝ) / d := by
    apply (le_div_iff₀ hd).mpr
    calc
      _ = X := by dsimp [X]; ring
      _ ≤ _ := Nat.le_ceil X
  have hTail (j : ℕ) : a (j + L) ≤ q ^ j := by
    refine (hEnvelope (j + L)).trans ?_
    rw [show q ^ j = Real.exp ((j : ℝ) * -(1 / d)) from (Real.exp_natCast_mul j _).symm]
    apply Real.exp_le_exp.mpr
    change N * Real.log s - (↑(j + L) : ℝ) / d ≤ _
    push_cast
    rw [add_div, mul_neg, mul_one_div]
    linarith
  have hQ : (1 + d) * q ≤ d := by
    dsimp [q]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    calc
      1 + d = d * (1 / d + 1) := by field_simp
      _ ≤ d * Real.exp (1 / d) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hd.le
  have hB : (1 - q)⁻¹ ≤ 1 + d := by
    rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - q)).2
    linarith
  have hL : (L : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hX).le
  have hScale : (L : ℝ) + 2 * (1 - q)⁻¹ ≤ r * (N / κ * Real.log s + 3 + 2 / κ) := by
    calc
      _ ≤ X + 1 + 2 * (1 + d) := by linarith
      _ ≤ X + 3 * r + 2 * d := by linarith
      _ = _ := by dsimp [X, d]; ring
  unfold froissartReducedSum
  apply (div_le_iff₀ hs0).mpr
  refine (partial_wave_cutoff_bound a L hq hq' hNonneg hUnit hTail).trans ?_
  calc
    _ ≤ (r * (N / κ * Real.log s + 3 + 2 / κ)) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (by positivity)
        (mul_nonneg (by norm_num) (inv_nonneg.mpr (sub_nonneg.mpr hq'.le)))) hScale 2
    _ = _ := by rw [mul_pow, hrs, mul_comm]

theorem froissart_filled_cutoff_bound {s N κ : ℝ}
    (hs : Real.exp 1 ≤ s) (hN : 0 ≤ N) (hκ : 0 < κ) :
    (∀ ℓ, 0 ≤ froissartFilledCutoff s N κ ℓ ∧ froissartFilledCutoff s N κ ℓ ≤ 1 ∧
      froissartFilledCutoff s N κ ℓ ≤ Real.exp (N * Real.log s - (ℓ : ℝ) / (Real.sqrt s / κ))) ∧
    (max 0 (N / κ * Real.log s - 1)) ^ 2 ≤ froissartReducedSum s (froissartFilledCutoff s N κ) := by
  have hs0 : 0 < s := (Real.exp_pos 1).trans_le hs
  have hs1 : 1 ≤ s := by linarith [Real.add_one_le_exp 1]
  have hLog : 1 ≤ Real.log s := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hs
  let r := Real.sqrt s
  have hr1 : 1 ≤ r := (Real.le_sqrt (by norm_num) hs0.le).2 (by simpa using hs1)
  have hr : 0 < r := by linarith
  have hrs : r ^ 2 = s := Real.sq_sqrt hs0.le
  let d := r / κ
  have hd : 0 < d := div_pos hr hκ
  let X := d * N * Real.log s
  let L := ⌊X⌋₊
  have hFloor : (L : ℝ) ≤ X := Nat.floor_le (mul_nonneg (mul_nonneg hd.le hN) (by linarith))
  have hProfile (ℓ : ℕ) : froissartFilledCutoff s N κ ℓ = (if ℓ < L then 1 else 0) := rfl
  constructor
  · intro ℓ
    rw [hProfile]
    by_cases hℓ : ℓ < L
    · simp only [if_pos hℓ, zero_le_one, le_refl, true_and]
      apply Real.one_le_exp_iff.mpr
      have hℓreal : (ℓ : ℝ) ≤ L := by exact_mod_cast hℓ.le
      have hdv : (ℓ : ℝ) / d ≤ N * Real.log s := by
        apply (div_le_iff₀ hd).mpr
        have h := hℓreal.trans hFloor
        dsimp [X] at h
        linarith [show d * N * Real.log s = N * Real.log s * d by ring]
      exact sub_nonneg.mpr hdv
    · simp [hℓ, Real.exp_nonneg]
  · have hSum : (∑' j : ℕ, (2 * (j : ℝ) + 1) * froissartFilledCutoff s N κ j) = (L : ℝ) ^ 2 := by
      rw [tsum_eq_sum (s := Finset.range L)]
      · have hAt (j : ℕ) (hj : j ∈ Finset.range L) : froissartFilledCutoff s N κ j = 1 := by
          rw [hProfile, if_pos (Finset.mem_range.mp hj)]
        have hOdd (n : ℕ) : (∑ j ∈ Finset.range n, (2 * (j : ℝ) + 1)) = (n : ℝ) ^ 2 := by
          induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
        calc
          _ = ∑ j ∈ Finset.range L, (2 * (j : ℝ) + 1) :=
            Finset.sum_congr rfl (fun j hj => by rw [hAt j hj, mul_one])
          _ = _ := hOdd L
      · intro j hj
        rw [hProfile, if_neg (fun h => hj (Finset.mem_range.mpr h)), mul_zero]
    have hLower : r * max 0 (N / κ * Real.log s - 1) ≤ (L : ℝ) := by
      rw [mul_max_of_nonneg _ _ hr.le, mul_zero]
      apply max_le (by positivity)
      have h := Nat.lt_floor_add_one X
      change X < (L : ℝ) + 1 at h
      calc
        _ = X - r := by dsimp [X, d]; ring
        _ ≤ _ := by linarith
    unfold froissartReducedSum
    rw [hSum]
    apply (le_div_iff₀ hs0).mpr
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ r * max 0 (N / κ * Real.log s - 1)) hLower 2
    simpa only [mul_pow, hrs, mul_comm s] using h

/-- Every constant strictly above the modeled leading coefficient bounds
the logarithmically normalized wave sum at sufficiently high energy. -/
theorem froissart_eventual_log_normalized_upper (a : ℝ → ℕ → ℝ) {N κ ε : ℝ}
    (hN : 0 ≤ N) (hκ : 0 < κ) (hε : 0 < ε)
    (hWaves : ∀ s, Real.exp 1 ≤ s → ∀ ℓ,
      0 ≤ a s ℓ ∧ a s ℓ ≤ 1 ∧
        a s ℓ ≤ Real.exp (N * Real.log s - (ℓ : ℝ) / (Real.sqrt s / κ))) :
    ∀ᶠ s in atTop, froissartReducedSum s (a s) / Real.log s ^ 2 ≤ (N / κ + ε) ^ 2 := by
  let C := 3 + 2 / κ
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (Real.exp (C / ε))]
    with s hs hsLarge
  have hLog : 1 ≤ Real.log s := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hs
  have hlogLarge : C / ε ≤ Real.log s := by
    rw [← Real.log_exp (C / ε)]
    exact Real.log_le_log (Real.exp_pos _) hsLarge
  have hC : C ≤ ε * Real.log s := by
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hlogLarge
  have hUpper := froissart_reduced_leading_bound (a s) hs hN hκ
    (fun j => (hWaves s hs j).1) (fun j => (hWaves s hs j).2.1) (fun j => (hWaves s hs j).2.2)
  have hLogPos : 0 < Real.log s := by linarith
  have hNonneg : 0 ≤ N / κ * Real.log s + C := by
    dsimp [C]
    positivity
  have hCmp : N / κ * Real.log s + C ≤ (N / κ + ε) * Real.log s := by
    rw [add_mul]
    linarith
  apply (div_le_iff₀ (by positivity : 0 < Real.log s ^ 2)).mpr
  change froissartReducedSum s (a s) ≤ _
  calc
    _ ≤ (N / κ * Real.log s + C) ^ 2 := by
      simpa only [C, ← add_assoc] using hUpper
    _ ≤ ((N / κ + ε) * Real.log s) ^ 2 := pow_le_pow_left₀ hNonneg hCmp 2
    _ = _ := by rw [mul_pow]

end Coelestis.ParticlePhysics
