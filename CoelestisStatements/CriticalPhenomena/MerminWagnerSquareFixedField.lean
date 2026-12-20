import CoelestisStatements.CriticalPhenomena.MerminWagnerSquareInfrared

/-!
# CP-11 · Two-dimensional infrared divergence with volume taken first

At fixed positive field b, compare each triangular shell with an increment
of log(b + 2(qn)²). This works for arbitrarily fine meshes, including q² ≪ b.
With a fixed ultraviolet cutoff and a volume-uniform infrared budget the
thermodynamic magnetization must vanish as the field goes to zero.
-/

set_option autoImplicit false
open Filter Topology
namespace Coelestis.CriticalPhenomena

theorem mw_square_shell (n : ℕ) (hn : 1 ≤ n) (q b : ℝ) (hq : 0 < q) (hb : 0 < b) :
    Real.log (b + 2 * (q * (n + 1 : ℕ))^2) - Real.log (b + 2 * (q * n)^2) ≤
      6 * q^2 * ∑ j ∈ Finset.range n,
        (b + 2 * (1 - Real.cos (q * n)) + 2 * (1 - Real.cos (q * j)))⁻¹ := by
  let upper := b + 2 * (q * (n + 1 : ℕ))^2
  let lower := b + 2 * (q * n)^2
  have hl : 0 < lower := by dsimp [lower]; positivity
  have hu : 0 < upper := by dsimp [upper]; positivity
  have n_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ratio : upper / lower - 1 ≤ (6 * q ^ 2) * ((n : ℝ) * lower⁻¹) := by
    calc
      upper / lower - 1 = (upper - lower) * lower⁻¹ := by
        rw [← div_eq_mul_inv, sub_div, div_self hl.ne']
      _ ≤ (6 * q ^ 2 * n) * lower⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hl.le)
        dsimp [upper, lower]
        push_cast
        nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr n_real)]
      _ = _ := by ring
  have reciprocal (j : ℕ) (hj : j ∈ Finset.range n) :
      lower⁻¹ ≤ (b + 2 * (1 - Real.cos (q * n)) + 2 * (1 - Real.cos (q * j)))⁻¹ := by
    have j_real : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
    have scaled : q * j ≤ q * n := mul_le_mul_of_nonneg_left j_real hq.le
    have squares : (q * j)^2 ≤ (q * n)^2 := pow_le_pow_left₀ (by positivity) scaled 2
    apply inv_anti₀
    · have h1 := Real.cos_le_one (q * n)
      have h2 := Real.cos_le_one (q * j)
      linarith
    · dsimp [lower]
      linarith [Real.one_sub_sq_div_two_le_cos (x := q * n),
        Real.one_sub_sq_div_two_le_cos (x := q * j)]
  calc
    Real.log upper - Real.log lower = Real.log (upper / lower) :=
      (Real.log_div hu.ne' hl.ne').symm
    _ ≤ upper / lower - 1 := Real.log_le_sub_one_of_pos (div_pos hu hl)
    _ ≤ (6 * q ^ 2) * ((n : ℝ) * lower⁻¹) := ratio
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [nsmul_eq_mul] using Finset.sum_le_sum reciprocal

theorem mw_square_telescoping (N : ℕ) (q b : ℝ) (hq : 0 < q) (hb : 0 < b) :
    Real.log (b + 2 * (q * (N + 1 : ℕ))^2) - Real.log (b + 2 * q^2) ≤
      6 * q^2 * merminWagnerSquareModes N q b := by
  let logRadius (k : ℕ) := Real.log (b + 2 * (q * k)^2)
  have telescopes (n : ℕ) :
      (∑ k ∈ Finset.Icc 1 n, (logRadius (k + 1) - logRadius k)) =
        logRadius (n + 1) - logRadius 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
      ring
  have one : logRadius 1 = Real.log (b + 2 * q ^ 2) := by simp [logRadius]
  rw [← one, ← telescopes N]
  unfold merminWagnerSquareModes
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun n hn => mw_square_shell n (Finset.mem_Icc.mp hn).1 q b hq hb

theorem mw_square_fixed_field (N : ℕ) (q b : ℝ) (hq : 0 < q) (hb : 0 < b)
    (hfine : q^2 ≤ b) (hcut : 1 ≤ q * N) :
    -Real.log (3*b) ≤ 6 * q^2 * merminWagnerSquareModes N q b := by
  have hscale : (1 : ℝ) ≤ q * (N + 1 : ℕ) := by
    push_cast
    linarith
  have hradius : 0 ≤ Real.log (b + 2 * (q * (N + 1 : ℕ)) ^ 2) :=
    Real.log_nonneg (by nlinarith [pow_le_pow_left₀ zero_le_one hscale 2])
  have hfield : Real.log (b + 2 * q ^ 2) ≤ Real.log (3 * b) :=
    Real.log_le_log (by positivity) (by linarith)
  calc
    -Real.log (3 * b) ≤
        Real.log (b + 2 * (q * (N + 1 : ℕ)) ^ 2) - Real.log (b + 2 * q ^ 2) := by
      simpa only [zero_sub] using sub_le_sub hradius hfield
    _ ≤ _ := mw_square_telescoping N q b hq hb

/-- Pass to a fixed-field thermodynamic limit without tying field to mesh. -/
theorem mw_square_volume_limit (q m : ℕ → ℝ) (b K M : ℝ) (hb : 0 < b)
    (hm : Tendsto m atTop (𝓝 M))
    (h : ∀ᶠ N in atTop, 0 < q N ∧ (q N)^2 ≤ b ∧ 1 ≤ q N * N ∧
      (m N)^2 * ((q N)^2 * merminWagnerSquareModes N (q N) b) ≤ K) :
    M^2 * (-Real.log (3*b)) ≤ 6*K := by
  have eventually_bound : ∀ᶠ N in atTop, (m N) ^ 2 * (-Real.log (3 * b)) ≤ 6 * K :=
    h.mono fun N ⟨hq, hf, hc, hk⟩ => calc
      _ ≤ (m N) ^ 2 * (6 * (q N) ^ 2 * merminWagnerSquareModes N (q N) b) :=
        mul_le_mul_of_nonneg_left (mw_square_fixed_field N (q N) b hq hb hf hc) (sq_nonneg _)
      _ = 6 * ((m N) ^ 2 * ((q N) ^ 2 * merminWagnerSquareModes N (q N) b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (by norm_num)
  exact le_of_tendsto ((hm.pow 2).mul_const _) eventually_bound

theorem mw_square_zero_field (M : ℝ → ℝ) (K : ℝ)
    (h : ∀ᶠ b in 𝓝[>] (0:ℝ), M b ^ 2 * (-Real.log (3*b)) ≤ 6*K) :
    Tendsto M (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let L : ℝ := max 0 (6 * K / ε ^ 2)
  have hlog := Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot (-L - Real.log 3))
  filter_upwards [hlog, self_mem_nhdsWithin, h] with b hsmall hb hbound
  have hp : 0 < b := hb
  have greater : L < -Real.log (3 * b) := by
    change Real.log b < -L - Real.log 3 at hsmall
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hp.ne']
    linarith
  have hpos : 0 < -Real.log (3 * b) := (le_max_left _ _).trans_lt greater
  have hlarge : 6 * K < ε ^ 2 * (-Real.log (3 * b)) := by
    exact (div_lt_iff₀ (sq_pos_of_pos hε)).mp ((le_max_right _ _).trans_lt greater) |> fun h => by simpa only [mul_comm (-Real.log (3 * b))] using h
  have hsq : M b ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_right (hbound.trans_lt hlarge) hpos.le
  rw [Real.dist_eq, sub_zero]
  by_contra! habs
  exact (not_le_of_gt hsq) (by simpa only [sq_abs] using pow_le_pow_left₀ hε.le habs 2)

end Coelestis.CriticalPhenomena
