import Coelestis.Nonequilibrium.MarkovJumpUniformization

/-!
# NE-16 · Long-time thermodynamic uncertainty relation: variance rate of a jump current

Theory. Gingrich, Horowitz, Perunov and England (2016) state the thermodynamic uncertainty
relation for the long-time statistics of a steady-state current of a finite Markov jump
process: with the mean current rate `j = lim ⟨J_T⟩ / T` and the variance rate
`v = lim Var(J_T) / T`, `v / j² ≥ 2 / σ`, where `σ` is the steady-state entropy production rate
(their Eq. 8, relative-uncertainty form; Barato–Seifert 2015 write `v = 2D`). This file proves
that both limits exist for the uniformized stationary current of `MarkovJumpCurrentUncertainty`
and that they satisfy the bound, in the cross-multiplied form `2 j² ≤ v σ`.

Results.
* `jump_current_variance_rate` (variance rate, Green–Kubo form). For an irreducible generator,
  a normalized stationary `π` and an antisymmetric increment `d`, let `g` be the `π`-centered
  solution of the Poisson equation `Q g = B 1 − j` (`(B 1) x = Σ_y Q x y d x y`,
  `j = Σ π_x Q_xy d_xy`; it exists by NE-38 `markov_poisson_centered_existsUnique`). Then
  `Var(J_T) / T → Σ π_x Q_xy d_xy² − 2 Σ π_x Q_xy d_xy g_y`.
* `markov_jump_long_time_tur`. Under the hypotheses of the irreducible finite-time relation
  (reciprocal rates added), the mean rate `j` and variance rate `v` exist and `2 j² ≤ v σ`;
  when `j ≠ 0` and `σ > 0`, `v / j² ≥ 2 / σ`.

Setting and assumptions. Finite state space; generator with nonnegative off-diagonal rates and
zero row sums; irreducible; reciprocal rates `Q x y > 0 → Q y x > 0` (needed for the bound only);
normalized stationary `π`; antisymmetric `d`; any uniformization rate `Λ > 0`.

Proof sketch. The second moment is `T Σ π Q d² + 2 Σ_k T^{k+2}/(k+2)! (πB) Q^k (B1)`
(`jump_current_second_moment_hasSum`). Write `B1 = j 1 + Q² g₂` with `Q g₂ = g`, `π g₂ = 0`
(Fredholm alternative, NE-38). Then the correlation series is `T² j²/2 + (πB)(P(T) − I − T Q) g₂`
with `P(T) = exp(T Q)` (exponential series), so
`Var(J_T) = T (Σ π Q d² − 2 (πB) g) + 2 (πB)(P(T) − I) g₂`. The last term is bounded because
`P(T)` is stochastic (NE-38), so `Var(J_T)/T` converges; no spectral gap is used. Dividing the
finite-time bound `2 ⟨J_T⟩² ≤ Var(J_T) T σ` by `T²` and letting `T → ∞` gives the long-time bound.

Not covered. The large-deviation rate-function bound `I(j) ≤ σ (j − ⟨j⟩)² / (4 ⟨j⟩²)` of
Gingrich et al. 2016 (their Eq. 4); a path-space measure; non-stationary initial laws.

Catalogue id: NE-16. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open Finset Filter Topology

namespace Coelestis.Nonequilibrium

section Proofs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exponential series of the semigroup paired with two vectors. -/
private theorem semigroup_pairing_hasSum (Q : Matrix V V ℝ) (T : ℝ) (u v : V → ℝ) :
    HasSum (fun n : ℕ => T ^ n / n.factorial * (u ⬝ᵥ ((Q ^ n) *ᵥ v)))
      (u ⬝ᵥ (markovSemigroup Q T *ᵥ v)) := by
  let _ : NormedRing (Matrix V V ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix V V ℝ) := Matrix.linftyOpNormedAlgebra
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) (T • Q)
  have hij : ∀ i j, HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • (T • Q) ^ n) i j)
      (markovSemigroup Q T i j) := by
    intro i j
    rw [markovSemigroup, congrFun (NormedSpace.exp_eq_tsum ℝ) (T • Q), Matrix.tsum_apply hs]
    exact ((Pi.summable.mp (Pi.summable.mp hs i)) j).hasSum
  have hsum := hasSum_sum fun i (_ : i ∈ Finset.univ) =>
    hasSum_sum fun j (_ : j ∈ Finset.univ) => (hij i j).mul_left (u i * v j)
  convert hsum using 1
  · funext n
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, smul_pow, Matrix.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [div_eq_mul_inv]
    ring
  · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

omit [DecidableEq V] in
/-- Total of the row vector `π B` is the mean current rate. -/
private theorem flux_row_total (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) :
    ∑ y, Matrix.vecMul π (currentFlux Q d) y = ∑ x, ∑ y, π x * Q x y * d x y := by
  simp only [Matrix.vecMul, dotProduct, currentFlux, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Splitting of the current correlation coefficients through the Poisson correctors. -/
private theorem correlation_split (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ)
    (hRow : ∀ x, ∑ y, Q x y = 0) (J : ℝ) (hJ : J = ∑ x, ∑ y, π x * Q x y * d x y)
    (g g₂ : V → ℝ) (hg : Q *ᵥ g = fun x => (currentFlux Q d *ᵥ fun _ => 1) x - J)
    (hg₂ : Q *ᵥ g₂ = g) (k : ℕ) :
    currentCorrelation Q π d k = (if k = 0 then J ^ 2 else 0) +
      Matrix.vecMul π (currentFlux Q d) ⬝ᵥ ((Q ^ (k + 2)) *ᵥ g₂) := by
  set u := Matrix.vecMul π (currentFlux Q d)
  have hw : (currentFlux Q d *ᵥ fun _ => (1 : ℝ)) = (fun _ => J) + Q *ᵥ (Q *ᵥ g₂) := by
    rw [hg₂, hg]
    funext x
    simp
  have hQc : Q *ᵥ (fun _ => J) = 0 := by
    funext x
    simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hRow x]
  have hpow : (Q ^ k) *ᵥ (Q *ᵥ (Q *ᵥ g₂)) = (Q ^ (k + 2)) *ᵥ g₂ := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, pow_succ, pow_succ, mul_assoc]
  have huc : u ⬝ᵥ (fun _ => J) = J ^ 2 := by
    rw [dotProduct]
    simp only [← Finset.sum_mul]
    rw [flux_row_total, ← hJ]
    ring
  rw [currentCorrelation, hw, Matrix.mulVec_add, dotProduct_add, hpow]
  congr 1
  rcases k with _ | k
  · rw [pow_zero, Matrix.one_mulVec, if_pos rfl]
    exact huc
  · rw [pow_succ, ← Matrix.mulVec_mulVec, hQc, Matrix.mulVec_zero, dotProduct_zero]
    simp

/-- The current correlation series in closed form. -/
private theorem correlation_series_hasSum (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ)
    (hRow : ∀ x, ∑ y, Q x y = 0) (J : ℝ) (hJ : J = ∑ x, ∑ y, π x * Q x y * d x y)
    (g g₂ : V → ℝ) (hg : Q *ᵥ g = fun x => (currentFlux Q d *ᵥ fun _ => 1) x - J)
    (hg₂ : Q *ᵥ g₂ = g) (T : ℝ) :
    HasSum (fun k : ℕ => T ^ (k + 2) / (k + 2).factorial * currentCorrelation Q π d k)
      (T ^ 2 / 2 * J ^ 2 +
        (Matrix.vecMul π (currentFlux Q d) ⬝ᵥ (markovSemigroup Q T *ᵥ g₂) -
          Matrix.vecMul π (currentFlux Q d) ⬝ᵥ g₂ -
          T * (Matrix.vecMul π (currentFlux Q d) ⬝ᵥ g))) := by
  set u := Matrix.vecMul π (currentFlux Q d)
  have hexp := semigroup_pairing_hasSum Q T u g₂
  have hshift := (hasSum_nat_add_iff' 2).mpr hexp
  have hfirst : ∑ i ∈ Finset.range 2, T ^ i / i.factorial * (u ⬝ᵥ ((Q ^ i) *ᵥ g₂)) =
      u ⬝ᵥ g₂ + T * (u ⬝ᵥ g) := by
    simp [Finset.sum_range_succ, hg₂]
  rw [hfirst] at hshift
  have hite := hasSum_ite_eq (0 : ℕ) (T ^ 2 / 2 * J ^ 2)
  convert hite.add hshift using 1
  · funext k
    rw [correlation_split Q π d hRow J hJ g g₂ hg hg₂ k]
    rcases k with _ | k
    · simp
      ring
    · beta_reduce
      rw [if_neg (Nat.succ_ne_zero k), if_neg (Nat.succ_ne_zero k), zero_add, zero_add]
  · ring

/-- Exact finite-time variance: a linear term plus a bounded semigroup remainder. -/
private theorem variance_affine (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ T : ℝ)
    (hRow : ∀ x, ∑ y, Q x y = 0) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) (hT : 0 ≤ T)
    (J : ℝ) (hJ : J = ∑ x, ∑ y, π x * Q x y * d x y)
    (g g₂ : V → ℝ) (hg : Q *ᵥ g = fun x => (currentFlux Q d *ᵥ fun _ => 1) x - J)
    (hg₂ : Q *ᵥ g₂ = g) :
    jumpCurrentVariance Q π d Λ T =
      T * (∑ x, ∑ y, π x * Q x y * d x y ^ 2 -
          2 * (Matrix.vecMul π (currentFlux Q d) ⬝ᵥ g)) +
        2 * (Matrix.vecMul π (currentFlux Q d) ⬝ᵥ (markovSemigroup Q T *ᵥ g₂) -
          Matrix.vecMul π (currentFlux Q d) ⬝ᵥ g₂) := by
  have hMean : jumpCurrentMean Q π d Λ T = T * J := by
    rw [hJ]; exact jump_current_mean_formula Q π d Λ T hRow hStat hAnti hΛ hT
  have hSecond := (jump_current_second_moment_hasSum Q π d Λ T hRow hStat hAnti hΛ hT).tsum_eq
  rw [(correlation_series_hasSum Q π d hRow J hJ g g₂ hg hg₂ T).tsum_eq] at hSecond
  unfold jumpCurrentVariance
  rw [hMean]
  unfold jumpCurrentExpect
  rw [hSecond]
  ring

/-- Variance rate of the stationary jump current (Green–Kubo form): `Var(J_T)/T` converges to
`Σ π_x Q_xy d_xy² − 2 Σ π_x Q_xy d_xy g_y`, with `g` the `π`-centered Poisson corrector of
`B 1 − j`. -/
theorem jump_current_variance_rate (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hIrr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hNorm : ∑ x, π x = 1) (hStat : ∀ y, ∑ x, π x * Q x y = 0)
    (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ)
    (g : V → ℝ) (hgc : ∑ x, π x * g x = 0)
    (hg : ∀ x, ∑ y, Q x y * g y = ∑ y, Q x y * d x y - ∑ a, ∑ b, π a * Q a b * d a b) :
    Tendsto (fun T => jumpCurrentVariance Q π d Λ T / T) atTop
      (𝓝 (∑ x, ∑ y, π x * Q x y * d x y ^ 2 -
        2 * ∑ x, ∑ y, π x * Q x y * d x y * g y)) := by
  have : Nonempty V := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    simp at hNorm
  have hGen : IsMarkovGenerator Q := ⟨hOff, hRow⟩
  have hπQ : π ᵥ* Q = 0 := by
    funext y
    simpa [Matrix.vecMul, dotProduct] using hStat y
  set J := ∑ x, ∑ y, π x * Q x y * d x y with hJ
  have hgv : Q *ᵥ g = fun x => (currentFlux Q d *ᵥ fun _ => 1) x - J := by
    funext x
    simp only [Matrix.mulVec, dotProduct, currentFlux, Matrix.of_apply, mul_one]
    exact hg x
  have hgc' : π ⬝ᵥ g = 0 := by simpa [dotProduct] using hgc
  obtain ⟨g₂, ⟨_, hg₂⟩, _⟩ :=
    markov_poisson_centered_existsUnique Q hGen hIrr π hπQ hNorm g hgc'
  set u := Matrix.vecMul π (currentFlux Q d) with hu
  have hug : u ⬝ᵥ g = ∑ x, ∑ y, π x * Q x y * d x y * g y := by
    simp only [hu, Matrix.vecMul, dotProduct, currentFlux, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  set c := ∑ x, ∑ y, π x * Q x y * d x y ^ 2 - 2 * (u ⬝ᵥ g)
  set R : ℝ → ℝ := fun T => 2 * (u ⬝ᵥ (markovSemigroup Q T *ᵥ g₂) - u ⬝ᵥ g₂)
  set B : ℝ := 2 * (2 * ∑ x, |u x| * ∑ j, |g₂ j|)
  have hR (T : ℝ) (hT : 0 ≤ T) : |R T| ≤ B := by
    have hb (v : V → ℝ) (hv : ∀ x, |v x| ≤ ∑ j, |g₂ j|) :
        |u ⬝ᵥ v| ≤ ∑ x, |u x| * ∑ j, |g₂ j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv x) (abs_nonneg _)
    have h1 := hb _ (markovSemigroup_mulVec_abs_le Q hGen T hT g₂)
    have h2 := hb g₂ (fun x => Finset.single_le_sum (f := fun j => |g₂ j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ x))
    simp only [R, B]
    rw [abs_mul, abs_two]
    have := abs_sub _ _ |>.trans (add_le_add h1 h2)
    linarith
  have hsplit : ∀ᶠ T in atTop, jumpCurrentVariance Q π d Λ T / T = c + R T / T := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [variance_affine Q π d Λ T hRow hStat hAnti hΛ hT.le J hJ g g₂ hgv hg₂, ← hu, add_div,
      mul_div_cancel_left₀ _ hT.ne']
  rw [tendsto_congr' hsplit, ← hug]
  conv => rhs; rw [← add_zero (∑ x, ∑ y, π x * Q x y * d x y ^ 2 - 2 * (u ⬝ᵥ g))]
  refine tendsto_const_nhds.add ?_
  have hBt : Tendsto (fun T : ℝ => B / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hBt
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hT]
  exact div_le_div_of_nonneg_right (hR T hT.le) hT.le

/-- Long-time thermodynamic uncertainty relation (Gingrich et al. 2016, rate form): the mean
current rate `j` and the variance rate `v` of the stationary jump current exist, and
`2 j² ≤ v σ`; equivalently `v / j² ≥ 2 / σ` when `j ≠ 0` and `σ > 0`. -/
theorem markov_jump_long_time_tur (Q : Matrix V V ℝ) (π : V → ℝ) (d : V → V → ℝ) (Λ : ℝ)
    (hOff : ∀ x y, x ≠ y → 0 ≤ Q x y) (hRow : ∀ x, ∑ y, Q x y = 0)
    (hIrr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hRev : ∀ x y, 0 < Q x y → 0 < Q y x) (hNorm : ∑ x, π x = 1)
    (hStat : ∀ y, ∑ x, π x * Q x y = 0) (hAnti : ∀ x y, d y x = -d x y) (hΛ : 0 < Λ) :
    ∃ j v : ℝ,
      Tendsto (fun T => jumpCurrentMean Q π d Λ T / T) atTop (𝓝 j) ∧
      Tendsto (fun T => jumpCurrentVariance Q π d Λ T / T) atTop (𝓝 v) ∧
      2 * j ^ 2 ≤ v * markovEntropyRate Q π ∧
      (j ≠ 0 → 0 < markovEntropyRate Q π → 2 / markovEntropyRate Q π ≤ v / j ^ 2) := by
  have : Nonempty V := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    simp at hNorm
  have hGen : IsMarkovGenerator Q := ⟨hOff, hRow⟩
  have hπQ : π ᵥ* Q = 0 := by
    funext y
    simpa [Matrix.vecMul, dotProduct] using hStat y
  set J := ∑ x, ∑ y, π x * Q x y * d x y with hJ
  set h : V → ℝ := fun x => ∑ y, Q x y * d x y - J
  have hh : π ⬝ᵥ h = 0 := by
    simp only [h, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hNorm,
      one_mul, Finset.mul_sum]
    rw [hJ]
    simp only [mul_assoc, sub_self]
  obtain ⟨g, ⟨hgc, hg⟩, _⟩ :=
    markov_poisson_centered_existsUnique Q hGen hIrr π hπQ hNorm h hh
  have hgc' : ∑ x, π x * g x = 0 := by simpa [dotProduct] using hgc
  have hg' : ∀ x, ∑ y, Q x y * g y = ∑ y, Q x y * d x y - J := by
    intro x
    have := congrFun hg x
    simpa [Matrix.mulVec, dotProduct, h] using this
  set v := ∑ x, ∑ y, π x * Q x y * d x y ^ 2 - 2 * ∑ x, ∑ y, π x * Q x y * d x y * g y
  have hVar : Tendsto (fun T => jumpCurrentVariance Q π d Λ T / T) atTop (𝓝 v) :=
    jump_current_variance_rate Q π d Λ hOff hRow hIrr hNorm hStat hAnti hΛ g hgc' hg'
  have hMeanEq : ∀ᶠ T in atTop, jumpCurrentMean Q π d Λ T / T = J := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [jumpCurrentMean, jump_current_mean_formula Q π d Λ T hRow hStat hAnti hΛ hT.le,
      mul_div_cancel_left₀ _ hT.ne']
  have hMean : Tendsto (fun T => jumpCurrentMean Q π d Λ T / T) atTop (𝓝 J) :=
    (tendsto_congr' hMeanEq).mpr tendsto_const_nhds
  set σ := markovEntropyRate Q π
  have hBound : 2 * J ^ 2 ≤ v * σ := by
    refine ge_of_tendsto (hVar.mul_const σ) ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hFin := markov_jump_current_uncertainty_irreducible Q π d Λ T hOff hRow hIrr hRev hNorm
      hStat hAnti hΛ hT.le
    rw [jumpCurrentMean, jump_current_mean_formula Q π d Λ T hRow hStat hAnti hΛ hT.le] at hFin
    have hEq : jumpCurrentVariance Q π d Λ T / T * σ =
        jumpCurrentVariance Q π d Λ T * (T * σ) / T ^ 2 := by
      field_simp
    rw [hEq, le_div_iff₀ (pow_pos hT 2)]
    nlinarith [hFin]
  refine ⟨J, v, hMean, hVar, hBound, fun hJ0 hσ => ?_⟩
  rw [div_le_div_iff₀ hσ (pow_pos (abs_pos.mpr hJ0) 2 |>.trans_eq (sq_abs _))]
  linarith

end Proofs

end Coelestis.Nonequilibrium
