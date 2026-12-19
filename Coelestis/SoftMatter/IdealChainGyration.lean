import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

/-!
# PS-107 · Radius of gyration of the ideal (freely jointed) chain (proof)

Proofs of the statements in `CoelestisStatements/SoftMatter/IdealChainGyration.lean`, under the
same names; see that file for the theory, the setting and what is not covered.

Proof sketch:
1. Lagrange's identity. With `S = ∑ x_k` and `Q = ∑ ‖x_k‖²`, expanding the squares gives
   `∑_k ‖x_k − S/n‖² = Q − ‖S‖²/n` and `∑_{k,l} ‖x_k − x_l‖² = 2 n Q − 2 ‖S‖²`; the full double sum
   is twice the sum over `k < l` (symmetric summand, zero diagonal; induction on `n`).
2. Internal distances. `R_l − R_k = ∑_{k ≤ i < l} r_i` (`Finset.sum_Ico_eq_sub`); for any set `s`
   of bonds `‖∑_{i∈s} r_i‖² = ∑_{i,j∈s} ⟪r_i, r_j⟫`, and integrating with `⟨⟪r_i, r_j⟫⟩ = b² δ_ij`
   leaves `|s| b²`; here `|Ico k l| = l − k`.
3. Exact average. `⟨R_g²⟩ = (N+1)⁻² ∑_{l ≤ N} ∑_{k < l} (l − k) b²`, with
   `∑_{k<l} (l − k) = l (l + 1)/2` and `∑_{l ≤ N} l (l + 1)/2 = N (N + 1)(N + 2)/6` (inductions).
4. Limits. For `N ≥ 1`, `⟨R_g²⟩/(N b²) = (1 + 1/(N+1))/6` and
   `⟨R²⟩/⟨R_g²⟩ = 6 − 6/(N + 2)`, using `⟨R²⟩ = N b²` from step 2 and `1/(N+1) → 0`.

Catalogue id PS-107 (propositions PS-107.1–PS-107.5); extends PS-07.
-/

namespace Coelestis.SoftMatter

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Position of bead `k` of a chain with bond vectors `x 0, x 1, …`:
`R_k = x 0 + ⋯ + x (k-1)`, with bead `0` at the origin. -/
noncomputable def chainBeadPosition (x : ℕ → E) (k : ℕ) : E := ∑ i ∈ Finset.range k, x i

/-- Centre of mass `(1/n) ∑_{k<n} x k` of the `n` equal-mass points `x 0, …, x (n-1)`. -/
noncomputable def beadCentreOfMass (n : ℕ) (x : ℕ → E) : E :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, x k

/-- Squared radius of gyration `R_g² = (1/n) ∑_{k<n} ‖x k − R_cm‖²` of `n` equal-mass points. -/
noncomputable def gyrationRadiusSq (n : ℕ) (x : ℕ → E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖x k - beadCentreOfMass n x‖ ^ 2

/- Auxiliary: `∑_{k,l∈s} ⟪x k, x l⟫ = ‖∑_{k∈s} x k‖²`. -/
private lemma gyr_sum_sum_inner (s : Finset ℕ) (x : ℕ → E) :
    ∑ k ∈ s, ∑ l ∈ s, ⟪x k, x l⟫ = ‖∑ k ∈ s, x k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]

/- Auxiliary: `∑_{k,l∈s} ‖x k − x l‖² = 2 |s| ∑ ‖x k‖² − 2 ‖∑ x k‖²`. -/
private lemma gyr_sum_sum_norm_sub_sq (s : Finset ℕ) (x : ℕ → E) :
    ∑ k ∈ s, ∑ l ∈ s, ‖x k - x l‖ ^ 2 =
      2 * (s.card : ℝ) * ∑ k ∈ s, ‖x k‖ ^ 2 - 2 * ‖∑ k ∈ s, x k‖ ^ 2 := by
  have h : ∀ k l, ‖x k - x l‖ ^ 2 = ‖x k‖ ^ 2 + ‖x l‖ ^ 2 - 2 * ⟪x k, x l⟫ := by
    intro k l
    rw [norm_sub_sq_real]
    ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    gyr_sum_sum_inner]
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/- Auxiliary: `∑_{k∈s} ‖x k − S/|s|‖² = ∑ ‖x k‖² − ‖S‖²/|s|`, `S = ∑_{k∈s} x k`. -/
private lemma gyr_sum_norm_sub_mean_sq (s : Finset ℕ) (x : ℕ → E) :
    ∑ k ∈ s, ‖x k - (s.card : ℝ)⁻¹ • ∑ j ∈ s, x j‖ ^ 2 =
      ∑ k ∈ s, ‖x k‖ ^ 2 - (s.card : ℝ)⁻¹ * ‖∑ k ∈ s, x k‖ ^ 2 := by
  have hexp : ∀ k, ‖x k - (s.card : ℝ)⁻¹ • ∑ j ∈ s, x j‖ ^ 2 =
      ‖x k‖ ^ 2 - 2 * ((s.card : ℝ)⁻¹ * ⟪x k, ∑ j ∈ s, x j⟫) +
        ((s.card : ℝ)⁻¹) ^ 2 * ‖∑ j ∈ s, x j‖ ^ 2 := by
    intro k
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl (fun k _ => hexp k)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
    real_inner_self_eq_norm_sq, Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · simp [h0]
  · have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hm : (s.card : ℝ) * (s.card : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hc
    linear_combination (s.card : ℝ)⁻¹ * ‖∑ k ∈ s, x k‖ ^ 2 * hm

/- Auxiliary: a symmetric double sum with zero diagonal is twice its strict lower triangle. -/
private lemma gyr_sum_sum_eq_two_mul_triangle (f : ℕ → ℕ → ℝ) (hsymm : ∀ k l, f k l = f l k)
    (hdiag : ∀ k, f k k = 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, f k l =
      2 * ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range l, f k l := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrow : ∑ l ∈ Finset.range n, f n l = ∑ k ∈ Finset.range n, f k n :=
      Finset.sum_congr rfl (fun l _ => hsymm n l)
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    linear_combination ih + hrow + hdiag n

/-- **Radius of gyration as a pair sum (Lagrange's identity).** For `n ≥ 1` points,
`R_g² = (1/n²) ∑_{k<l<n} ‖x k − x l‖²`. -/
theorem gyrationRadiusSq_eq_pairSum {n : ℕ} (hn : 0 < n) (x : ℕ → E) :
    gyrationRadiusSq n x =
      ((n : ℝ) ^ 2)⁻¹ * ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range l, ‖x k - x l‖ ^ 2 := by
  have hc : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hc
  have htri : ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, ‖x k - x l‖ ^ 2 =
      2 * ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range l, ‖x k - x l‖ ^ 2 :=
    gyr_sum_sum_eq_two_mul_triangle (fun k l => ‖x k - x l‖ ^ 2)
      (fun k l => congrArg (· ^ 2) (norm_sub_rev (x k) (x l))) (fun k => by simp) n
  have hdbl := gyr_sum_sum_norm_sub_sq (Finset.range n) x
  have hctr := gyr_sum_norm_sub_mean_sq (Finset.range n) x
  rw [Finset.card_range] at hdbl hctr
  unfold gyrationRadiusSq beadCentreOfMass
  rw [hctr]
  linear_combination ((n : ℝ) ^ 2)⁻¹ / 2 * htri - ((n : ℝ) ^ 2)⁻¹ / 2 * hdbl -
    (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, ‖x k‖ ^ 2) * hm

/- Auxiliary: for a set `s` of the first `N` bonds, `⟨‖∑_{i∈s} r_i‖²⟩ = |s| b²`, with
integrability. -/
private lemma gyr_meanSq_bondSum {μ : Measure Ω} {N : ℕ} (r : ℕ → Ω → E) (b : ℝ)
    (hint : ∀ i < N, ∀ j < N, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i < N, ∀ j < N, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = if i = j then b ^ 2 else 0)
    (s : Finset ℕ) (hs : s ⊆ Finset.range N) :
    Integrable (fun ω => ‖∑ i ∈ s, r i ω‖ ^ 2) μ ∧
      ∫ ω, ‖∑ i ∈ s, r i ω‖ ^ 2 ∂μ = s.card * b ^ 2 := by
  have hlt : ∀ i ∈ s, i < N := fun i hi => Finset.mem_range.mp (hs hi)
  have hfun : (fun ω => ‖∑ i ∈ s, r i ω‖ ^ 2) =
      fun ω => ∑ i ∈ s, ∑ j ∈ s, ⟪r i ω, r j ω⟫ :=
    funext fun ω => (gyr_sum_sum_inner s (fun i => r i ω)).symm
  have hint' : ∀ i ∈ s, Integrable (fun ω => ∑ j ∈ s, ⟪r i ω, r j ω⟫) μ := fun i hi =>
    integrable_finsetSum s (fun j hj => hint i (hlt i hi) j (hlt j hj))
  rw [hfun]
  refine ⟨integrable_finsetSum s hint', ?_⟩
  rw [integral_finsetSum s hint']
  calc ∑ i ∈ s, ∫ ω, ∑ j ∈ s, ⟪r i ω, r j ω⟫ ∂μ = ∑ i ∈ s, b ^ 2 := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [integral_finsetSum s (fun j hj => hint i (hlt i hi) j (hlt j hj)),
          Finset.sum_eq_single i]
        · rw [hcorr i (hlt i hi) i (hlt i hi), if_pos rfl]
        · intro j hj hji
          rw [hcorr i (hlt i hi) j (hlt j hj), if_neg (Ne.symm hji)]
        · intro hni
          exact absurd hi hni
    _ = s.card * b ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Mean-square internal distance of the ideal chain.** If the first `N` bonds have
correlations `⟨⟪r i, r j⟫⟩ = b² δ_ij`, then for beads `k ≤ l ≤ N`,
`⟨‖R_l − R_k‖²⟩ = (l − k) b²`. -/
theorem idealChain_meanSq_internal {μ : Measure Ω} {N k l : ℕ} (r : ℕ → Ω → E) (b : ℝ)
    (hint : ∀ i < N, ∀ j < N, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i < N, ∀ j < N, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = if i = j then b ^ 2 else 0)
    (hkl : k ≤ l) (hlN : l ≤ N) :
    ∫ ω, ‖chainBeadPosition (fun i => r i ω) l - chainBeadPosition (fun i => r i ω) k‖ ^ 2 ∂μ =
      ((l : ℝ) - k) * b ^ 2 := by
  have hsub : Finset.Ico k l ⊆ Finset.range N := by
    intro i hi
    have := Finset.mem_Ico.mp hi
    exact Finset.mem_range.mpr (by omega)
  have hfun : (fun ω => ‖chainBeadPosition (fun i => r i ω) l -
      chainBeadPosition (fun i => r i ω) k‖ ^ 2) =
      fun ω => ‖∑ i ∈ Finset.Ico k l, r i ω‖ ^ 2 := by
    funext ω
    simp only [chainBeadPosition]
    rw [← Finset.sum_Ico_eq_sub _ hkl]
  rw [hfun, (gyr_meanSq_bondSum r b hint hcorr _ hsub).2, Nat.card_Ico, Nat.cast_sub hkl]

/- Auxiliary: `∑_{k<l} (l − k) = l (l + 1)/2`. -/
private lemma gyr_sum_dist_range (l : ℕ) :
    ∑ k ∈ Finset.range l, ((l : ℝ) - k) = l * (l + 1) / 2 := by
  induction l with
  | zero => simp
  | succ m ih =>
    have h : ∑ k ∈ Finset.range m, (((m + 1 : ℕ) : ℝ) - k) =
        ∑ k ∈ Finset.range m, ((m : ℝ) - k) + m := by
      calc
        _ = ∑ k ∈ Finset.range m, (((m : ℝ) - (k : ℝ)) + 1) := by
          exact Finset.sum_congr rfl fun k _ => by push_cast; ring
        _ = _ := by simp [Finset.sum_add_distrib]
    rw [Finset.sum_range_succ, h, ih]
    push_cast
    ring

/- Auxiliary: `∑_{l ≤ N} l (l + 1)/2 = N (N + 1)(N + 2)/6`. -/
private lemma gyr_sum_triangle_range (N : ℕ) :
    ∑ l ∈ Finset.range (N + 1), (l : ℝ) * (l + 1) / 2 = N * (N + 1) * (N + 2) / 6 := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Mean-square radius of gyration of the ideal chain.** For a chain of `N` bonds with
correlations `⟨⟪r i, r j⟫⟩ = b² δ_ij` (`N + 1` beads),
`⟨R_g²⟩ = b² N (N + 2) / (6 (N + 1))`. -/
theorem idealChain_meanGyrationSq {μ : Measure Ω} {N : ℕ} (r : ℕ → Ω → E) (b : ℝ)
    (hint : ∀ i < N, ∀ j < N, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i < N, ∀ j < N, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = if i = j then b ^ 2 else 0) :
    ∫ ω, gyrationRadiusSq (N + 1) (chainBeadPosition (fun i => r i ω)) ∂μ =
      b ^ 2 * N * (N + 2) / (6 * (N + 1)) := by
  have hsub : ∀ l ∈ Finset.range (N + 1), ∀ k ∈ Finset.range l,
      Finset.Ico k l ⊆ Finset.range N := by
    intro l hl k _ i hi
    have h1 := Finset.mem_range.mp hl
    have h2 := Finset.mem_Ico.mp hi
    exact Finset.mem_range.mpr (by omega)
  have hpt : (fun ω => gyrationRadiusSq (N + 1) (chainBeadPosition (fun i => r i ω))) =
      fun ω => (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ l ∈ Finset.range (N + 1),
        ∑ k ∈ Finset.range l, ‖∑ i ∈ Finset.Ico k l, r i ω‖ ^ 2 := by
    funext ω
    rw [gyrationRadiusSq_eq_pairSum (n := N + 1) (by omega)]
    congr 1
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k hk => ?_))
    have hkl : k ≤ l := (Finset.mem_range.mp hk).le
    simp only [chainBeadPosition]
    rw [norm_sub_rev, ← Finset.sum_Ico_eq_sub _ hkl]
  have hint1 : ∀ l ∈ Finset.range (N + 1), ∀ k ∈ Finset.range l,
      Integrable (fun ω => ‖∑ i ∈ Finset.Ico k l, r i ω‖ ^ 2) μ := fun l hl k hk =>
    (gyr_meanSq_bondSum r b hint hcorr _ (hsub l hl k hk)).1
  have hval : ∀ l ∈ Finset.range (N + 1),
      ∫ ω, ∑ k ∈ Finset.range l, ‖∑ i ∈ Finset.Ico k l, r i ω‖ ^ 2 ∂μ =
        (∑ k ∈ Finset.range l, ((l : ℝ) - k)) * b ^ 2 := by
    intro l hl
    rw [integral_finsetSum (Finset.range l) (hint1 l hl), Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [(gyr_meanSq_bondSum r b hint hcorr _ (hsub l hl k hk)).2, Nat.card_Ico,
      Nat.cast_sub (Finset.mem_range.mp hk).le]
  rw [hpt, integral_const_mul,
    integral_finsetSum (Finset.range (N + 1))
      (fun l hl => integrable_finsetSum (Finset.range l) (hint1 l hl)),
    Finset.sum_congr rfl hval]
  simp_rw [gyr_sum_dist_range]
  rw [← Finset.sum_mul, gyr_sum_triangle_range]
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp <;> ring

/- Auxiliary: `1/(N+1) → 0` and `1/(N+2) → 0`. -/
private lemma gyr_tendsto_inv_add_one :
    Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma gyr_tendsto_inv_add_two :
    Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 2)) atTop (𝓝 0) := by
  refine (gyr_tendsto_inv_add_one.comp (tendsto_add_atTop_nat 1)).congr (fun N => ?_)
  show 1 / (((N + 1 : ℕ) : ℝ) + 1) = 1 / ((N : ℝ) + 2)
  push_cast
  ring

/-- **Long-chain limit `⟨R_g²⟩ ≈ N b²/6`.** For an infinite sequence of bonds with
`⟨⟪r i, r j⟫⟩ = b² δ_ij` and `b ≠ 0`, `⟨R_g²⟩/(N b²) → 1/6` as the number `N` of bonds grows. -/
theorem idealChain_gyration_limit {μ : Measure Ω} (r : ℕ → Ω → E) (b : ℝ) (hb : b ≠ 0)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = if i = j then b ^ 2 else 0) :
    Tendsto (fun N : ℕ =>
        (∫ ω, gyrationRadiusSq (N + 1) (chainBeadPosition (fun i => r i ω)) ∂μ) / (N * b ^ 2))
      atTop (𝓝 (1 / 6)) := by
  have hlim : Tendsto (fun N : ℕ => (1 + 1 / ((N : ℝ) + 1)) / 6) atTop (𝓝 ((1 + 0) / 6)) :=
    (tendsto_const_nhds.add gyr_tendsto_inv_add_one).div_const 6
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [idealChain_meanGyrationSq r b (fun i _ j _ => hint i j) (fun i _ j _ => hcorr i j)]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  field_simp <;> ring

/-- **`⟨R²⟩ = 6 ⟨R_g²⟩` for long ideal chains.** Under the same hypotheses, the ratio of the
mean-square end-to-end distance `⟨‖R_N‖²⟩` to the mean-square radius of gyration tends to `6`. -/
theorem idealChain_endToEnd_div_gyration {μ : Measure Ω} (r : ℕ → Ω → E) (b : ℝ) (hb : b ≠ 0)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = if i = j then b ^ 2 else 0) :
    Tendsto (fun N : ℕ =>
        (∫ ω, ‖chainBeadPosition (fun i => r i ω) N‖ ^ 2 ∂μ) /
          ∫ ω, gyrationRadiusSq (N + 1) (chainBeadPosition (fun i => r i ω)) ∂μ)
      atTop (𝓝 6) := by
  have hlim : Tendsto (fun N : ℕ => (6 : ℝ) - 6 * (1 / ((N : ℝ) + 2))) atTop
      (𝓝 (6 - 6 * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul gyr_tendsto_inv_add_two)
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hR : ∫ ω, ‖chainBeadPosition (fun i => r i ω) N‖ ^ 2 ∂μ = N * b ^ 2 := by
    have h := (gyr_meanSq_bondSum (N := N) r b (fun i _ j _ => hint i j)
      (fun i _ j _ => hcorr i j) (Finset.range N) (Finset.Subset.refl _)).2
    rw [Finset.card_range] at h
    exact h
  rw [hR, idealChain_meanGyrationSq r b (fun i _ j _ => hint i j) (fun i _ j _ => hcorr i j)]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  field_simp <;> ring

end Coelestis.SoftMatter
