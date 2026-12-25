import CoelestisStatements.RateTheory.InstantonMonodromyDerivative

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
  sorry

/-- A uniform form of the discrete Gronwall bound. -/
theorem stab_uniform (N : ℕ) (e c τ : ℕ → ℝ) (κ A B E : ℝ) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (he0 : e 0 = 0) (he1 : |e 1| ≤ A)
    (hc : ∀ j, 1 ≤ j → j ≤ N → |c j| ≤ κ) (hτ : ∀ j, 1 ≤ j → j ≤ N → |τ j| ≤ B)
    (hRec : ∀ j, j < N → e (j + 2) = 2 * e (j + 1) - e j + c (j + 1) * e (j + 1) - τ (j + 1))
    (hE : (1 + (N + 1) * κ) ^ N ≤ E) :
    ∀ j, j ≤ N → |e (j + 1) - e j| ≤ (A + N * B) * E ∧
      |e (j + 1)| ≤ (N + 1) * (A + N * B) * E := by
  sorry

/-- The discrete variational scheme: Störmer recursion with source `Δ²/m · Y`, zero data. -/
noncomputable def stormerSrc (Δ m : ℝ) (W : ℝ → ℝ) (Y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | (j + 2) => 2 * stormerSrc Δ m W Y (j + 1) - stormerSrc Δ m W Y j +
      Δ ^ 2 / m * W ((j + 1) * Δ) * stormerSrc Δ m W Y (j + 1) + Δ ^ 2 / m * Y (j + 1)

theorem coeff_bound (Δ m : ℝ) (W : ℝ → ℝ) (N : ℕ) (Cw : ℝ) (hm : 0 < m)
    (hW : ∀ j : ℕ, 1 ≤ j → j ≤ N → |W (j * Δ)| ≤ Cw) (ε : ℝ) (hε : |ε| ≤ 1) :
    ∀ j : ℕ, 1 ≤ j → j ≤ N → |Δ ^ 2 / m * (W (j * Δ) + ε)| ≤ Δ ^ 2 / m * (Cw + 1) := by
  sorry

/-- Bound on the base solution with data `(1, 1)`. -/
theorem stormer_one_one_bound (Δ m : ℝ) (W : ℝ → ℝ) (N : ℕ) (Cw E : ℝ) (hm : 0 < m)
    (hCw : 0 ≤ Cw) (hW : ∀ j : ℕ, 1 ≤ j → j ≤ N → |W (j * Δ)| ≤ Cw)
    (hE : (1 + (N + 1) * (Δ ^ 2 / m * (Cw + 1))) ^ N ≤ E) :
    ∀ j, j ≤ N → |stormer Δ m W 1 1 (j + 1)| ≤ 1 + (N + 1) * (N * (Δ ^ 2 / m * Cw)) * E := by
  sorry

/-- Bound on the base solution with data `(0, 1)`. -/
theorem stormer_zero_one_bound (Δ m : ℝ) (W : ℝ → ℝ) (N : ℕ) (Cw E : ℝ) (hm : 0 < m)
    (hCw : 0 ≤ Cw)
    (hW : ∀ j : ℕ, 1 ≤ j → j ≤ N → |W (j * Δ)| ≤ Cw)
    (hE : (1 + (N + 1) * (Δ ^ 2 / m * (Cw + 1))) ^ N ≤ E) :
    ∀ j, j ≤ N → |stormer Δ m W 0 1 (j + 1)| ≤ (N + 1) * E := by
  sorry

/-- Bound on the variational solution. -/
theorem stormerSrc_bound (Δ m : ℝ) (W : ℝ → ℝ) (Y : ℕ → ℝ) (N : ℕ) (Cw Yb E : ℝ) (hm : 0 < m)
    (hCw : 0 ≤ Cw) (hYb : 0 ≤ Yb) (hW : ∀ j : ℕ, 1 ≤ j → j ≤ N → |W (j * Δ)| ≤ Cw)
    (hY : ∀ j : ℕ, 1 ≤ j → j ≤ N → |Y j| ≤ Yb)
    (hE : (1 + (N + 1) * (Δ ^ 2 / m * (Cw + 1))) ^ N ≤ E) :
    ∀ j, j ≤ N → |stormerSrc Δ m W Y (j + 1) - stormerSrc Δ m W Y j| ≤
        N * (Δ ^ 2 / m * Yb) * E ∧
      |stormerSrc Δ m W Y (j + 1)| ≤ (N + 1) * (N * (Δ ^ 2 / m * Yb)) * E := by
  sorry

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
  sorry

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
  sorry

/-- The mesh estimates used for uniformity. -/
theorem mesh_bounds (m L K : ℝ) (hm : 0 < m) (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N) :
    (N + 1) * N * ((L / N) ^ 2 / m) ≤ 2 * L ^ 2 / m ∧
      (1 + (N + 1) * ((L / N) ^ 2 / m * K)) ^ N ≤ Real.exp (2 * L ^ 2 / m * K) := by
  sorry

/-- **Uniform second-order bound** for the discrete trace:
`|F_k(ε) − F_k(0) − ε D_k| ≤ C ε²` for `|ε| ≤ 1`, with `C` independent of `k`. -/
theorem discrete_trace_sq_bound (m L : ℝ) (W : ℝ → ℝ) (Cw : ℝ) (hm : 0 < m) (hL : 0 < L)
    (hCw : 0 ≤ Cw) (hW : ∀ t ∈ Icc 0 L, |W t| ≤ Cw) :
    ∃ C, 0 ≤ C ∧ ∀ k : ℕ, ∀ ε : ℝ, |ε| ≤ 1 →
      |discreteTrace m L W k ε - discreteTrace m L W k 0 - ε * discreteTraceDeriv m L W k| ≤
        C * ε ^ 2 := by
  sorry

/-- The discrete derivative is the derivative of the discrete trace. -/
theorem discreteTrace_hasDerivAt (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (k : ℕ) :
    HasDerivAt (discreteTrace m L W k) (discreteTraceDeriv m L W k) 0 := by
  sorry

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
  sorry

/-- With an exact discrete zero mode, the discrete derivative is the normalised primed
determinant. -/
theorem discreteTraceDeriv_eq_primedDet (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (k : ℕ) (i₀ : Fin (k + 3))
    (hZero : (periodicJacobi_isHermitian (k + 3) m (L / (k + 3)) W).eigenvalues i₀ = 0) :
    discreteTraceDeriv m L W k = ((L / (k + 3)) ^ 2 / m) ^ (k + 3) *
      primedDet (periodicJacobi_isHermitian (k + 3) m (L / (k + 3)) W) i₀ := by
  sorry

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
  sorry

end Coelestis.RateTheory
