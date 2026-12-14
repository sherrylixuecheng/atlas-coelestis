import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.PSeries

/-!
# SS-07 · Madelung constant of the one-dimensional ionic chain (proof)

Proofs of the statements in `CoelestisStatements/SolidState/MadelungChain.lean`, under the same
names: for the infinite chain of alternating charges `±q` at spacing `a`, summed over symmetric
shells `0 < |j| ≤ N`, the Madelung constant is `2 log 2`, the reference-ion energy tends to
`-2 log 2 · k q² / a`, and the lattice sum over `ℤ \ {0}` is not unconditionally summable.

Proof sketch:
1. Alternating harmonic series. By induction, the first `2n` terms sum to `H_{2n} - H_n`
   (`H` the harmonic numbers). Writing this as `(H_{2n} - log 2n) - (H_n - log n) + log 2` and
   using Mathlib's `H_n - log n → γ` (Euler–Mascheroni) gives `log 2` along even `N`; an odd
   partial sum differs from the even one before it by `1/N → 0`.
2. Shells. The two ions at `j = ±n` contribute equally, so by induction on `N` the symmetric sum
   over `0 < |j| ≤ N` is twice the one-sided sum over `n = 1, …, N`; with step 1 this is `2 log 2`.
3. Energy. Each energy term is `-(k q² / a)` times the matching Madelung term.
4. Non-summability. Restricting to `j = 1, 2, …` and taking absolute values would make the
   harmonic series summable, which Mathlib refutes.

Reuses Mathlib's `harmonic`, `Real.tendsto_harmonic_sub_log` and
`Real.not_summable_one_div_natCast`. Catalogue id SS-07 (propositions SS-07.1–SS-07.4).
-/

namespace Coelestis.SolidState

open Filter Topology Finset

/-- Contribution `(-1)^(|j|+1) / |j|` of the ion at site `j ≠ 0` of the alternating chain to the
Madelung constant of the reference ion at site `0` (distances in units of the spacing `a`). -/
noncomputable def chainMadelungTerm (j : ℤ) : ℝ :=
  (-1 : ℝ) ^ (j.natAbs + 1) / (j.natAbs : ℝ)

/-- Madelung partial sum over the symmetric shells `0 < |j| ≤ N` around the reference ion. -/
noncomputable def chainMadelungPartialSum (N : ℕ) : ℝ :=
  ∑ j ∈ (Icc (-(N : ℤ)) N).erase 0, chainMadelungTerm j

/-- Coulomb energy `Σ k q_0 q_j / r_j` of the reference ion (charge `q`) with the ions
`0 < |j| ≤ N` of the alternating chain (charges `(-1)^|j| q`, distances `|j| a`); `k` is the
Coulomb constant. -/
noncomputable def chainReferenceEnergy (k q a : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ (Icc (-(N : ℤ)) N).erase 0, k * q * ((-1 : ℝ) ^ j.natAbs * q) / (j.natAbs * a)

/-- The first `2n` terms of the alternating harmonic series sum to `H_{2n} - H_n`. -/
lemma altSum_even (n : ℕ) :
    ∑ i ∈ range (2 * n), (-1 : ℝ) ^ i / (i + 1) = (harmonic (2 * n) : ℝ) - harmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      harmonic_succ, harmonic_succ, harmonic_succ]
    push_cast
    rw [pow_succ, pow_mul]
    norm_num
    field_simp
    ring

/-- The even partial sums of the alternating harmonic series tend to `log 2`. -/
lemma altSum_even_tendsto :
    Tendsto (fun n : ℕ => ∑ i ∈ range (2 * n), (-1 : ℝ) ^ i / (i + 1)) atTop (𝓝 (Real.log 2)) := by
  have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have hA := (Real.tendsto_harmonic_sub_log.comp h2).sub Real.tendsto_harmonic_sub_log
  have hB := hA.add_const (Real.log 2)
  rw [sub_self, zero_add] at hB
  apply hB.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [altSum_even]
  simp only [Function.comp, Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.log_mul (by norm_num) (by exact_mod_cast hn)]
  ring

theorem alternating_harmonic_tendsto_log_two :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, (-1 : ℝ) ^ n / (n + 1)) atTop (𝓝 (Real.log 2)) := by
  have hdiv : Tendsto (fun N : ℕ => N / 2) atTop atTop := Nat.tendsto_div_const_atTop (by norm_num)
  have hg := altSum_even_tendsto.comp hdiv
  have hr : Tendsto (fun N : ℕ => ((N % 2 : ℕ) : ℝ) / N) atTop (𝓝 0) := by
    apply squeeze_zero (fun N => by positivity) (fun N => ?_) tendsto_one_div_atTop_nhds_zero_nat
    gcongr
    exact_mod_cast (Nat.lt_succ_iff.mp (Nat.mod_lt N (by norm_num : 2 > 0)))
  have := hg.add hr
  rw [add_zero] at this
  apply this.congr
  intro N
  simp only [Function.comp]
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · simp [Nat.mul_mod_right]
  · rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1) % 2 = 1 by omega, sum_range_succ,
      pow_mul]
    push_cast
    norm_num

/-- A symmetric shell sum of a function of `|j|` is twice the one-sided sum. -/
lemma shell_sum (f : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ (Icc (-(N : ℤ)) N).erase 0, f j.natAbs = 2 * ∑ n ∈ range N, f (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hset : (Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ)).erase 0 =
        insert ((N : ℤ) + 1) (insert (-((N : ℤ) + 1)) ((Icc (-(N : ℤ)) N).erase 0)) := by
      ext j; simp only [mem_erase, mem_Icc, mem_insert]; push_cast; omega
    rw [hset, sum_insert (by simp only [mem_insert, mem_erase, mem_Icc]; omega),
      sum_insert (by simp only [mem_erase, mem_Icc]; omega), ih, sum_range_succ]
    have h1 : ((N : ℤ) + 1).natAbs = N + 1 := by omega
    have h2 : (-((N : ℤ) + 1)).natAbs = N + 1 := by omega
    rw [h1, h2]; ring

theorem chain_madelung_tendsto :
    Tendsto chainMadelungPartialSum atTop (𝓝 (2 * Real.log 2)) := by
  apply (alternating_harmonic_tendsto_log_two.const_mul 2).congr
  intro N
  rw [chainMadelungPartialSum]
  unfold chainMadelungTerm
  rw [shell_sum (fun n => (-1 : ℝ) ^ (n + 1) / (n : ℝ)) N]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  push_cast
  rw [pow_succ, pow_succ]; ring

theorem chain_reference_energy_tendsto (k q a : ℝ) (ha : 0 < a) :
    Tendsto (chainReferenceEnergy k q a) atTop
      (𝓝 (-(2 * Real.log 2) * k * q ^ 2 / a)) := by
  have h := chain_madelung_tendsto.const_mul (-(k * q ^ 2 / a))
  convert h using 1
  · funext N
    rw [chainReferenceEnergy, chainMadelungPartialSum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    unfold chainMadelungTerm
    have hj0 : (j.natAbs : ℝ) ≠ 0 := by
      have : j ≠ 0 := (mem_erase.mp hj).1
      exact_mod_cast Int.natAbs_ne_zero.mpr this
    field_simp
    rw [pow_succ]
    ring
  · congr 1; ring

theorem chain_madelung_not_summable :
    ¬ Summable (fun j : {j : ℤ // j ≠ 0} => chainMadelungTerm j) := by
  intro hs
  let e : ℕ → {j : ℤ // j ≠ 0} := fun n => ⟨(n : ℤ) + 1, by omega⟩
  have he : Function.Injective e := by
    intro m n hmn
    simp only [e, Subtype.mk.injEq] at hmn
    omega
  have h1 := (hs.comp_injective he).abs
  have h2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) := by
    refine h1.congr fun n => ?_
    simp only [Function.comp, e, chainMadelungTerm]
    rw [show ((n : ℤ) + 1).natAbs = n + 1 by omega, abs_div, abs_pow, abs_neg, abs_one, one_pow]
    rw [abs_of_pos (by positivity)]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h2)

end Coelestis.SolidState
