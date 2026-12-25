import Coelestis.RateTheory.InstantonMonodromyDerivative

/-!
# The bead limit of the primed determinant commutes with `ε → 0` (RT-13)

Theory. The normalised discrete trace `F_k(ε) = (Δ²/m)ⁿ det C_n(W + ε)` (`n = k + 3` beads,
`Δ = L/n`) converges to `tr M_ε(L) − 2` for every `ε` (RT-13.43), and the continuum trace is
differentiable in `ε` (`monodromy_trace_hasDerivAt`). This module proves that the two limits
commute: the discrete derivatives `D_k = ∂_ε F_k(0)` converge to the continuum derivative. When
the discrete operator has an exact zero mode, `D_k = (Δ²/m)ⁿ det′ C_n`, so the normalised discrete
primed determinant converges to the continuum one.

Setting and assumptions: `m > 0`, `L > 0`, `W` continuous; the continuum fundamental solutions for
`W + ε` are given for every `ε` (they exist by `jacobi_solution_exists`); for the corollary, an
exact zero eigenvalue of each discrete matrix.

Proof sketch.
* `D_k` is given explicitly by the discrete variational scheme `stormerSrc` (Störmer recursion
  with source `Δ²/m · Y`).
* `stab_uniform` (from the discrete Gronwall `discrete_stability_pair`) bounds the base solutions,
  the variational solutions and the second-order remainders, uniformly in `k`:
  `|F_k(ε) − F_k(0) − ε D_k| ≤ C ε²` for `|ε| ≤ 1` (`discrete_trace_sq_bound`).
* `tendsto_deriv_of_uniform_sq`: a uniform `O(ε²)` remainder plus pointwise convergence and
  differentiability of the limit give convergence of the derivatives (an ε/3 argument; this is
  the exchange of the limits `k → ∞` and `ε → 0`).
* With an exact zero mode, `F_k(0) = 0`, and RT-13.36 identifies `D_k` with the primed
  determinant.

Not covered: the case without an exact discrete zero mode (the sampled bounce has only a
near-zero mode, RT-13 `sampled_bounce_small_eigenvalue`).

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology Matrix Asymptotics

namespace Coelestis.RateTheory

/-- **Exchange of limits.** A uniform `O(ε²)` remainder, pointwise convergence and a derivative of
the limit give convergence of the derivatives. -/
theorem tendsto_deriv_of_uniform_sq (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ) (D : ℕ → ℝ) (G' C : ℝ)
    (hC : 0 ≤ C) (hUnif : ∀ n ε, |ε| ≤ 1 → |F n ε - F n 0 - ε * D n| ≤ C * ε ^ 2)
    (hLim : ∀ ε, Tendsto (fun n => F n ε) atTop (𝓝 (G ε))) (hG : HasDerivAt G G' 0) :
    Tendsto D atTop (𝓝 G') := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hG
  have hev := hG.def (c := δ / 4) (by positivity)
  obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff.1 hev
  set ε : ℝ := min (η / 2) (min (1 / 2) (δ / (4 * (C + 1)))) with hεdef
  have hε0 : 0 < ε := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hεη : dist ε 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hε1 : |ε| ≤ 1 := by
    rw [abs_of_pos hε0]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
  have hCε : C * ε ≤ δ / 4 := by
    have h1 : ε ≤ δ / (4 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (C + 1) * ε ≤ δ / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
    nlinarith
  have hGb := hηb hεη
  simp only [zero_add, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hε0] at hGb
  have hpos : 0 < δ * ε / 4 := by positivity
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 (hLim ε) _ hpos
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 (hLim 0) _ hpos
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have ha := hUnif n ε hε1
  have hb := hN1 n (le_of_max_le_left hn)
  have hc := hN2 n (le_of_max_le_right hn)
  rw [Real.dist_eq] at hb hc ⊢
  have hCε2 : C * ε ^ 2 ≤ δ / 4 * ε := by nlinarith
  have hkey : ε * |D n - G'| < ε * δ := by
    rw [← abs_of_pos hε0, ← abs_mul, abs_of_pos hε0]
    have e : ε * (D n - G') = -(F n ε - F n 0 - ε * D n) + (F n ε - G ε) - (F n 0 - G 0) +
        (G ε - G 0 - ε * G') := by ring
    rw [e]
    have h1 := abs_le.1 ha
    have h2 := abs_lt.1 hb
    have h3 := abs_lt.1 hc
    have h4 := abs_le.1 hGb
    rw [abs_lt]
    constructor <;> nlinarith
  exact lt_of_mul_lt_mul_left hkey hε0.le

/-- A uniform form of the discrete Gronwall bound. -/
theorem stab_uniform (N : ℕ) (e c τ : ℕ → ℝ) (κ A B E : ℝ) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (he0 : e 0 = 0) (he1 : |e 1| ≤ A)
    (hc : ∀ j, 1 ≤ j → j ≤ N → |c j| ≤ κ) (hτ : ∀ j, 1 ≤ j → j ≤ N → |τ j| ≤ B)
    (hRec : ∀ j, j < N → e (j + 2) = 2 * e (j + 1) - e j + c (j + 1) * e (j + 1) - τ (j + 1))
    (hE : (1 + (N + 1) * κ) ^ N ≤ E) :
    ∀ j, j ≤ N → |e (j + 1) - e j| ≤ (A + N * B) * E ∧
      |e (j + 1)| ≤ (N + 1) * (A + N * B) * E := by
  intro j hj
  obtain ⟨h1, h2⟩ := discrete_stability_pair N e c τ κ A B hκ hA hB he0 he1 hc hτ hRec j hj
  have h1le : (1 : ℝ) ≤ 1 + (N + 1) * κ := le_add_of_nonneg_right (by positivity)
  have hpow : (1 + (N + 1) * κ) ^ j ≤ E := (pow_le_pow_right₀ h1le hj).trans hE
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj
  have hX : A + j * B ≤ A + N * B := by nlinarith
  have hX0 : 0 ≤ A + j * B := by positivity
  have hp0 : 0 ≤ (1 + (N + 1) * κ) ^ j := by positivity
  have hE0 : 0 ≤ E := hp0.trans hpow
  refine ⟨h1.trans (mul_le_mul hX hpow hp0 (by positivity)), h2.trans ?_⟩
  exact mul_le_mul (mul_le_mul (by linarith) hX hX0 (by positivity)) hpow hp0 (by positivity)

/-- The discrete variational scheme: Störmer recursion with source `Δ²/m · Y`, zero data. -/
noncomputable def stormerSrc (Δ m : ℝ) (W : ℝ → ℝ) (Y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | (j + 2) => 2 * stormerSrc Δ m W Y (j + 1) - stormerSrc Δ m W Y j +
      Δ ^ 2 / m * W ((j + 1) * Δ) * stormerSrc Δ m W Y (j + 1) + Δ ^ 2 / m * Y (j + 1)

theorem coeff_bound (Δ m : ℝ) (W : ℝ → ℝ) (N : ℕ) (Cw : ℝ) (hm : 0 < m)
    (hW : ∀ j : ℕ, 1 ≤ j → j ≤ N → |W (j * Δ)| ≤ Cw) (ε : ℝ) (hε : |ε| ≤ 1) :
    ∀ j : ℕ, 1 ≤ j → j ≤ N → |Δ ^ 2 / m * (W (j * Δ) + ε)| ≤ Δ ^ 2 / m * (Cw + 1) := by
  intro j h1 h2
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith [hW j h1 h2]))
    (by positivity)

/-- Bound on the base solution with data `(1, 1)`. -/
theorem stormer_one_one_bound (Δ m : ℝ) (W : ℝ → ℝ) (N : ℕ) (Cw E : ℝ) (hm : 0 < m)
    (hCw : 0 ≤ Cw) (hW : ∀ j : ℕ, 1 ≤ j → j ≤ N → |W (j * Δ)| ≤ Cw)
    (hE : (1 + (N + 1) * (Δ ^ 2 / m * (Cw + 1))) ^ N ≤ E) :
    ∀ j, j ≤ N → |stormer Δ m W 1 1 (j + 1)| ≤ 1 + (N + 1) * (N * (Δ ^ 2 / m * Cw)) * E := by
  have hS := stab_uniform N (fun j => stormer Δ m W 1 1 j - 1)
    (fun j : ℕ => Δ ^ 2 / m * (W (j * Δ) + 0)) (fun j : ℕ => -(Δ ^ 2 / m * W (j * Δ)))
    (Δ ^ 2 / m * (Cw + 1)) 0 (Δ ^ 2 / m * Cw) E (by positivity) le_rfl (by positivity)
    (by simp [stormer]) (by simp [stormer]) (coeff_bound Δ m W N Cw hm hW 0 (by simp))
    (fun j h1 h2 => by
      rw [abs_neg, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hW j h1 h2) (by positivity))
    (fun j _ => by
      simp only [add_zero]
      rw [stormer_succ_succ]
      push_cast
      ring) hE
  intro j hj
  have h := (hS j hj).2
  simp only [zero_add] at h
  calc |stormer Δ m W 1 1 (j + 1)| = |(stormer Δ m W 1 1 (j + 1) - 1) + 1| := by ring_nf
    _ ≤ |stormer Δ m W 1 1 (j + 1) - 1| + |(1 : ℝ)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_one]; linarith

/-- Bound on the base solution with data `(0, 1)`. -/
theorem stormer_zero_one_bound (Δ m : ℝ) (W : ℝ → ℝ) (N : ℕ) (Cw E : ℝ) (hm : 0 < m)
    (hCw : 0 ≤ Cw)
    (hW : ∀ j : ℕ, 1 ≤ j → j ≤ N → |W (j * Δ)| ≤ Cw)
    (hE : (1 + (N + 1) * (Δ ^ 2 / m * (Cw + 1))) ^ N ≤ E) :
    ∀ j, j ≤ N → |stormer Δ m W 0 1 (j + 1)| ≤ (N + 1) * E := by
  have hS := stab_uniform N (fun j => stormer Δ m W 0 1 j)
    (fun j : ℕ => Δ ^ 2 / m * (W (j * Δ) + 0)) (fun _ => 0)
    (Δ ^ 2 / m * (Cw + 1)) 1 0 E (by positivity) zero_le_one le_rfl
    (by simp [stormer]) (by simp [stormer]) (coeff_bound Δ m W N Cw hm hW 0 (by simp))
    (fun j _ _ => by simp)
    (fun j _ => by
      simp only [add_zero, sub_zero]
      rw [stormer_succ_succ]
      push_cast
      ring) hE
  intro j hj
  have h := (hS j hj).2
  simpa using h

/-- Bound on the variational solution. -/
theorem stormerSrc_bound (Δ m : ℝ) (W : ℝ → ℝ) (Y : ℕ → ℝ) (N : ℕ) (Cw Yb E : ℝ) (hm : 0 < m)
    (hCw : 0 ≤ Cw) (hYb : 0 ≤ Yb) (hW : ∀ j : ℕ, 1 ≤ j → j ≤ N → |W (j * Δ)| ≤ Cw)
    (hY : ∀ j : ℕ, 1 ≤ j → j ≤ N → |Y j| ≤ Yb)
    (hE : (1 + (N + 1) * (Δ ^ 2 / m * (Cw + 1))) ^ N ≤ E) :
    ∀ j, j ≤ N → |stormerSrc Δ m W Y (j + 1) - stormerSrc Δ m W Y j| ≤
        N * (Δ ^ 2 / m * Yb) * E ∧
      |stormerSrc Δ m W Y (j + 1)| ≤ (N + 1) * (N * (Δ ^ 2 / m * Yb)) * E := by
  have hS := stab_uniform N (stormerSrc Δ m W Y)
    (fun j : ℕ => Δ ^ 2 / m * (W (j * Δ) + 0)) (fun j : ℕ => -(Δ ^ 2 / m * Y j))
    (Δ ^ 2 / m * (Cw + 1)) 0 (Δ ^ 2 / m * Yb) E (by positivity) le_rfl (by positivity)
    rfl (by simp [stormerSrc]) (coeff_bound Δ m W N Cw hm hW 0 (by simp))
    (fun j h1 h2 => by
      rw [abs_neg, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hY j h1 h2) (by positivity))
    (fun j _ => by
      simp only [add_zero]
      rw [stormerSrc]
      push_cast
      ring) hE
  intro j hj
  have h := hS j hj
  simp only [zero_add] at h
  exact h

/-- The second-order remainder `Y_ε − Y_0 − ε Z`. -/
noncomputable def stormerRem (Δ m : ℝ) (W : ℝ → ℝ) (a b ε : ℝ) (j : ℕ) : ℝ :=
  stormer Δ m (fun t => W t + ε) a b j - stormer Δ m W a b j -
    ε * stormerSrc Δ m W (stormer Δ m W a b) j

/-- **Second-order bound** on the remainder. -/
theorem stormerRem_bound (Δ m : ℝ) (W : ℝ → ℝ) (a b ε : ℝ) (N : ℕ) (Cw Zb E : ℝ) (hm : 0 < m)
    (hCw : 0 ≤ Cw) (hZb : 0 ≤ Zb) (hε : |ε| ≤ 1) (hW : ∀ j : ℕ, 1 ≤ j → j ≤ N → |W (j * Δ)| ≤ Cw)
    (hZ : ∀ j : ℕ, 1 ≤ j → j ≤ N → |stormerSrc Δ m W (stormer Δ m W a b) j| ≤ Zb)
    (hE : (1 + (N + 1) * (Δ ^ 2 / m * (Cw + 1))) ^ N ≤ E) :
    ∀ j, j ≤ N → |stormerRem Δ m W a b ε (j + 1) - stormerRem Δ m W a b ε j| ≤
        N * (Δ ^ 2 / m * (ε ^ 2 * Zb)) * E ∧
      |stormerRem Δ m W a b ε (j + 1)| ≤ (N + 1) * (N * (Δ ^ 2 / m * (ε ^ 2 * Zb))) * E := by
  have hS := stab_uniform N (stormerRem Δ m W a b ε)
    (fun j : ℕ => Δ ^ 2 / m * (W (j * Δ) + ε))
    (fun j : ℕ => -(Δ ^ 2 / m * (ε ^ 2 * stormerSrc Δ m W (stormer Δ m W a b) j)))
    (Δ ^ 2 / m * (Cw + 1)) 0 (Δ ^ 2 / m * (ε ^ 2 * Zb)) E (by positivity) le_rfl
    (by positivity)
    (by simp [stormerRem, stormer, stormerSrc]) (by simp [stormerRem, stormer, stormerSrc])
    (coeff_bound Δ m W N Cw hm hW ε hε)
    (fun j h1 h2 => by
      rw [abs_neg, abs_mul, abs_of_nonneg (by positivity), abs_mul,
        abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hZ j h1 h2) (sq_nonneg ε)) (by positivity))
    (fun j _ => by
      simp only [stormerRem]
      rw [stormer_succ_succ, stormer_succ_succ, stormerSrc]
      push_cast
      ring) hE
  intro j hj
  have h := hS j hj
  simp only [zero_add] at h
  exact h

/-- The normalised discrete trace `(Δ²/m)ⁿ det C_n(W + ε)`, `n = k + 3`, `Δ = L/n`. -/
noncomputable def discreteTrace (m L : ℝ) (W : ℝ → ℝ) (k : ℕ) (ε : ℝ) : ℝ :=
  ((L / (k + 3)) ^ 2 / m) ^ (k + 3) *
    (periodicJacobiMatrix (k + 3) m (L / (k + 3)) (fun t => W t + ε)).det

/-- The discrete derivative, from the variational scheme. -/
noncomputable def discreteTraceDeriv (m L : ℝ) (W : ℝ → ℝ) (k : ℕ) : ℝ :=
  stormerSrc (L / (k + 3)) m W (stormer (L / (k + 3)) m W 1 1) (k + 3) +
    (stormerSrc (L / (k + 3)) m W (stormer (L / (k + 3)) m W 0 1) (k + 4) -
      stormerSrc (L / (k + 3)) m W (stormer (L / (k + 3)) m W 0 1) (k + 3))

theorem discreteTrace_eq (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L) (k : ℕ) (ε : ℝ) :
    discreteTrace m L W k ε = stormer (L / (k + 3)) m (fun t => W t + ε) 1 1 (k + 3) +
      (stormer (L / (k + 3)) m (fun t => W t + ε) 0 1 (k + 4) -
        stormer (L / (k + 3)) m (fun t => W t + ε) 0 1 (k + 3)) - 2 := by
  exact periodic_det_fundamental m _ _ hm.ne' (div_pos hL (by positivity)).ne' k

/-- The mesh estimates used for uniformity. -/
theorem mesh_bounds (m L K : ℝ) (hm : 0 < m) (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N) :
    (N + 1) * N * ((L / N) ^ 2 / m) ≤ 2 * L ^ 2 / m ∧
      (1 + (N + 1) * ((L / N) ^ 2 / m * K)) ^ N ≤ Real.exp (2 * L ^ 2 / m * K) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hQ : (N + 1) * N * ((L / N) ^ 2 / m) = (N + 1) / N * (L ^ 2 / m) := by
    field_simp
  have hR : ((N : ℝ) + 1) / N ≤ 2 := by
    rw [div_le_iff₀ hN0]; linarith
  have hL2 : 0 ≤ L ^ 2 / m := by positivity
  have hFirst : (N + 1) * N * ((L / N) ^ 2 / m) ≤ 2 * L ^ 2 / m := by
    rw [hQ, mul_div_assoc]; exact mul_le_mul_of_nonneg_right hR hL2
  refine ⟨hFirst, ?_⟩
  set x : ℝ := (N + 1) * ((L / N) ^ 2 / m * K) with hx
  have hx0 : 0 ≤ x := by positivity
  calc (1 + x) ^ N ≤ (Real.exp x) ^ N :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) N
    _ = Real.exp (N * x) := (Real.exp_natCast_mul N x).symm
    _ ≤ Real.exp (2 * L ^ 2 / m * K) := by
        apply Real.exp_le_exp.2
        have : (N : ℝ) * x = (N + 1) * N * ((L / N) ^ 2 / m) * K := by rw [hx]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hFirst hK

/-- **Uniform second-order bound** for the discrete trace:
`|F_k(ε) − F_k(0) − ε D_k| ≤ C ε²` for `|ε| ≤ 1`, with `C` independent of `k`. -/
theorem discrete_trace_sq_bound (m L : ℝ) (W : ℝ → ℝ) (Cw : ℝ) (hm : 0 < m) (hL : 0 < L)
    (hCw : 0 ≤ Cw) (hW : ∀ t ∈ Icc 0 L, |W t| ≤ Cw) :
    ∃ C, 0 ≤ C ∧ ∀ k : ℕ, ∀ ε : ℝ, |ε| ≤ 1 →
      |discreteTrace m L W k ε - discreteTrace m L W k 0 - ε * discreteTraceDeriv m L W k| ≤
        C * ε ^ 2 := by
  set Qm : ℝ := 2 * L ^ 2 / m with hQm
  set E : ℝ := Real.exp (2 * L ^ 2 / m * (Cw + 1)) with hEdef
  have hQm0 : 0 ≤ Qm := by positivity
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨Qm ^ 2 * (1 + Qm * Cw * E) * E ^ 2 + Qm ^ 2 * E ^ 3, by positivity, ?_⟩
  intro k ε hε
  set N : ℕ := k + 3 with hNdef
  set Δ : ℝ := L / (k + 3) with hΔdef
  have hΔN : Δ = L / N := by rw [hΔdef, hNdef]; push_cast; ring
  have hMesh := mesh_bounds m L (Cw + 1) hm (by linarith) N (by omega)
  rw [← hΔN] at hMesh
  obtain ⟨hQ, hE⟩ := hMesh
  have hE' : (1 + (N + 1) * (Δ ^ 2 / m * (Cw + 1))) ^ N ≤ E := by
    rw [hEdef]; convert hE using 3
  have hWj : ∀ j : ℕ, 1 ≤ j → j ≤ N → |W (j * Δ)| ≤ Cw := by
    intro j _ h2
    apply hW
    have hΔ0 : 0 ≤ Δ := by positivity
    refine ⟨by positivity, ?_⟩
    have hj : (j : ℝ) ≤ N := by exact_mod_cast h2
    calc (j : ℝ) * Δ ≤ N * Δ := mul_le_mul_of_nonneg_right hj hΔ0
      _ = L := by
          have hN0 : (N : ℝ) ≠ 0 := by positivity
          rw [hΔN]; field_simp
  set c₀ : ℝ := Δ ^ 2 / m with hc₀
  set Q : ℝ := (N + 1) * N * c₀ with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  -- Base solutions.
  set Ybu : ℝ := 1 + (N + 1) * (N * (c₀ * Cw)) * E with hYbu
  have hYu := stormer_one_one_bound Δ m W N Cw E hm hCw hWj hE'
  have hYu' : ∀ j : ℕ, 1 ≤ j → j ≤ N → |stormer Δ m W 1 1 j| ≤ Ybu := by
    intro j h1 h2
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact hYu i (by omega)
  have hYv := stormer_zero_one_bound Δ m W N Cw E hm hCw hWj hE'
  have hYv' : ∀ j : ℕ, 1 ≤ j → j ≤ N → |stormer Δ m W 0 1 j| ≤ (N + 1) * E := by
    intro j h1 h2
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact hYv i (by omega)
  have hYbu0 : 0 ≤ Ybu := by positivity
  -- Variational solutions.
  have hZu := stormerSrc_bound Δ m W (stormer Δ m W 1 1) N Cw Ybu E hm hCw hYbu0 hWj hYu' hE'
  have hZv := stormerSrc_bound Δ m W (stormer Δ m W 0 1) N Cw ((N + 1) * E) E hm hCw
    (by positivity) hWj hYv' hE'
  set Zbu : ℝ := (N + 1) * (N * (c₀ * Ybu)) * E with hZbu
  set Zbv : ℝ := (N + 1) * (N * (c₀ * ((N + 1) * E))) * E with hZbv
  have hZu' : ∀ j : ℕ, 1 ≤ j → j ≤ N →
      |stormerSrc Δ m W (stormer Δ m W 1 1) j| ≤ Zbu := by
    intro j h1 h2
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact (hZu i (by omega)).2
  have hZv' : ∀ j : ℕ, 1 ≤ j → j ≤ N →
      |stormerSrc Δ m W (stormer Δ m W 0 1) j| ≤ Zbv := by
    intro j h1 h2
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact (hZv i (by omega)).2
  -- Remainders.
  have hRu := (stormerRem_bound Δ m W 1 1 ε N Cw Zbu E hm hCw (by positivity) hε hWj hZu' hE'
    (k + 2) (by omega)).2
  have hRv := (stormerRem_bound Δ m W 0 1 ε N Cw Zbv E hm hCw (by positivity) hε hWj hZv' hE'
    (k + 3) (by omega)).1
  have hEq : discreteTrace m L W k ε - discreteTrace m L W k 0 - ε * discreteTraceDeriv m L W k =
      stormerRem Δ m W 1 1 ε (k + 2 + 1) +
        (stormerRem Δ m W 0 1 ε (k + 3 + 1) - stormerRem Δ m W 0 1 ε (k + 3)) := by
    have hW0 : (fun t => W t + 0) = W := by funext t; simp
    rw [discreteTrace_eq m L W hm hL, discreteTrace_eq m L W hm hL, discreteTraceDeriv, hW0]
    simp only [stormerRem, ← hΔdef]
    ring
  rw [hEq]
  have hNr : (N : ℝ) = k + 3 := by rw [hNdef]; push_cast; ring
  calc _ ≤ |stormerRem Δ m W 1 1 ε (k + 2 + 1)| +
        |stormerRem Δ m W 0 1 ε (k + 3 + 1) - stormerRem Δ m W 0 1 ε (k + 3)| := abs_add_le _ _
    _ ≤ (N + 1) * (N * (c₀ * (ε ^ 2 * Zbu))) * E + N * (c₀ * (ε ^ 2 * Zbv)) * E :=
        add_le_add hRu hRv
    _ = (Q ^ 2 * (1 + Q * Cw * E) * E ^ 2 + Q ^ 2 * E ^ 3) * ε ^ 2 := by
        rw [hZbu, hZbv, hYbu, hQdef]; ring
    _ ≤ (Qm ^ 2 * (1 + Qm * Cw * E) * E ^ 2 + Qm ^ 2 * E ^ 3) * ε ^ 2 := by
        have hQQ : Q ≤ Qm := by rw [hQdef, hc₀, hQm]; exact hQ
        gcongr

/-- The discrete derivative is the derivative of the discrete trace. -/
theorem discreteTrace_hasDerivAt (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (k : ℕ) :
    HasDerivAt (discreteTrace m L W k) (discreteTraceDeriv m L W k) 0 := by
  obtain ⟨Cw, hCw⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hW.continuousOn
  obtain ⟨C, _, hC⟩ := discrete_trace_sq_bound m L W (max Cw 0) hm hL (le_max_right _ _)
    (fun t ht => by rw [← Real.norm_eq_abs]; exact (hCw t ht).trans (le_max_left _ _))
  exact hasDerivAt_of_sq_bound _ _ C (hC k)

/-- **Exchange of limits.** The discrete derivatives converge to the continuum derivative of
`tr M_ε(L)`. -/
theorem discreteTraceDeriv_tendsto (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (uF u'F vF v'F : ℝ → ℝ → ℝ)
    (hu : ∀ ε t, HasDerivAt (uF ε) (u'F ε t) t)
    (hu' : ∀ ε t, HasDerivAt (u'F ε) ((W t + ε) * uF ε t / m) t)
    (hu0 : ∀ ε, uF ε 0 = 1) (hu'0 : ∀ ε, u'F ε 0 = 0)
    (hv : ∀ ε t, HasDerivAt (vF ε) (v'F ε t) t)
    (hv' : ∀ ε t, HasDerivAt (v'F ε) ((W t + ε) * vF ε t / m) t)
    (hv0 : ∀ ε, vF ε 0 = 0) (hv'0 : ∀ ε, v'F ε 0 = 1) :
    Tendsto (discreteTraceDeriv m L W) atTop
      (𝓝 (monodromyTraceDeriv m L (uF 0) (u'F 0) (vF 0) (v'F 0))) := by
  obtain ⟨Cw, hCw⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hW.continuousOn
  obtain ⟨C, hC0, hC⟩ := discrete_trace_sq_bound m L W (max Cw 0) hm hL (le_max_right _ _)
    (fun t ht => by rw [← Real.norm_eq_abs]; exact (hCw t ht).trans (le_max_left _ _))
  refine tendsto_deriv_of_uniform_sq (discreteTrace m L W)
    (fun ε => (monodromy (uF ε) (u'F ε) (vF ε) (v'F ε) L).trace - 2) _ _ C hC0 hC
    (fun ε => ?_) ?_
  · exact periodic_gelfand_yaglom m L (fun t => W t + ε) (uF ε) (u'F ε) (vF ε) (v'F ε) hm hL
      (by fun_prop) (hu ε) (hu' ε) (hu0 ε) (hu'0 ε) (hv ε) (hv' ε) (hv0 ε) (hv'0 ε)
  · exact (monodromy_trace_hasDerivAt m L W hm hL hW uF u'F vF v'F hu hu' hu0 hu'0 hv hv' hv0
      hv'0).sub_const 2

/-- With an exact discrete zero mode, the discrete derivative is the normalised primed
determinant. -/
theorem discreteTraceDeriv_eq_primedDet (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (k : ℕ) (i₀ : Fin (k + 3))
    (hZero : (periodicJacobi_isHermitian (k + 3) m (L / (k + 3)) W).eigenvalues i₀ = 0) :
    discreteTraceDeriv m L W k = ((L / (k + 3)) ^ 2 / m) ^ (k + 3) *
      primedDet (periodicJacobi_isHermitian (k + 3) m (L / (k + 3)) W) i₀ := by
  set Δ : ℝ := L / (k + 3) with hΔdef
  have hΔ0 : Δ ≠ 0 := (div_pos hL (by positivity)).ne'
  have hD := discreteTrace_hasDerivAt m L W hm hL hW k
  have hF0 : discreteTrace m L W k 0 = 0 := by
    simp only [discreteTrace, add_zero]
    rw [det_eq_eigenvalue_mul_primedDet _ (periodicJacobi_isHermitian (k + 3) m Δ W) i₀, hZero]
    ring
  have hSlope := hD.tendsto_slope_zero
  simp only [zero_add, hF0, sub_zero, smul_eq_mul] at hSlope
  have hLim := periodic_primedDet_eq_limit m Δ W hm.ne' hΔ0 k i₀ hZero
  have hcb : (m / Δ ^ 2) ^ (k + 3) * (Δ ^ 2 / m) ^ (k + 3) = 1 := by
    rw [← mul_pow]; field_simp; simp
  have hLim2 : Tendsto (fun ε : ℝ => ε⁻¹ * discreteTrace m L W k ε) (𝓝[≠] 0)
      (𝓝 ((Δ ^ 2 / m) ^ (k + 3) *
        primedDet (periodicJacobi_isHermitian (k + 3) m Δ W) i₀)) := by
    refine (hLim.const_mul ((Δ ^ 2 / m) ^ (k + 3))).congr fun ε => ?_
    rw [discreteTrace, ← periodic_gelfand_yaglom_discrete m Δ _ hm.ne' hΔ0 k]
    rw [← mul_assoc, mul_div_assoc', ← mul_assoc, mul_comm ((Δ ^ 2 / m) ^ (k + 3)), hcb]
    ring
  exact tendsto_nhds_unique hSlope hLim2

/-- **Continuum primed determinant as the bead limit.** If every discrete fluctuation matrix has
an exact zero mode, the normalised discrete primed determinants converge to the continuum
derivative `∂_ε tr M_ε(L)|₀`. -/
theorem primedDet_tendsto_continuum (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (uF u'F vF v'F : ℝ → ℝ → ℝ)
    (hu : ∀ ε t, HasDerivAt (uF ε) (u'F ε t) t)
    (hu' : ∀ ε t, HasDerivAt (u'F ε) ((W t + ε) * uF ε t / m) t)
    (hu0 : ∀ ε, uF ε 0 = 1) (hu'0 : ∀ ε, u'F ε 0 = 0)
    (hv : ∀ ε t, HasDerivAt (vF ε) (v'F ε t) t)
    (hv' : ∀ ε t, HasDerivAt (v'F ε) ((W t + ε) * vF ε t / m) t)
    (hv0 : ∀ ε, vF ε 0 = 0) (hv'0 : ∀ ε, v'F ε 0 = 1) (i : ∀ k : ℕ, Fin (k + 3))
    (hZero : ∀ k : ℕ,
      (periodicJacobi_isHermitian (k + 3) m (L / (k + 3)) W).eigenvalues (i k) = 0) :
    Tendsto (fun k : ℕ => ((L / (k + 3)) ^ 2 / m) ^ (k + 3) *
        primedDet (periodicJacobi_isHermitian (k + 3) m (L / (k + 3)) W) (i k)) atTop
      (𝓝 (monodromyTraceDeriv m L (uF 0) (u'F 0) (vF 0) (v'F 0))) := by
  exact (discreteTraceDeriv_tendsto m L W hm hL hW uF u'F vF v'F hu hu' hu0 hu'0 hv hv' hv0
    hv'0).congr fun k => discreteTraceDeriv_eq_primedDet m L W hm hL hW k (i k) (hZero k)

end Coelestis.RateTheory
