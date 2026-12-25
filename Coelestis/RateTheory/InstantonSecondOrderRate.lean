import Coelestis.RateTheory.InstantonPrimedLimit

/-!
# Second-order rates for the Gel'fand–Yaglom limits (RT-13)

Theory. For a fluctuation potential `W ∈ C²` the Störmer scheme `m (Y_{j+1} − 2Y_j + Y_{j−1}) =
Δτ² W(jΔτ) Y_j` started from exact samples `(y(0), y(Δτ))` has local truncation error
`O(Δτ⁴)` and global error `O(Δτ²)` (its discrete derivative `O(Δτ³)`). Consequently both
Gel'fand–Yaglom limits converge at rate `O(Δτ²)`:
* Dirichlet: `|det C_N(W)/det C_N(0) − y(L)/L| ≤ C Δτ²` for the solution with `y(0) = 0`,
  `ẏ(0) = 1`;
* periodic: `|(Δτ²/m)ⁿ det C_n(W) − (tr M(L) − 2)| ≤ C Δτ²` for an `L`-periodic `W`.
For the periodic limit the periodicity `W(τ + L) = W(τ)` is needed: without it the cyclic matrix
has a first-order error proportional to `W(L) − W(0)`. The proof uses the Floquet identity
`v(L + Δτ) = v(L) u(Δτ) + v̇(L) v(Δτ)`, which makes the comparison exact up to the discretisation
error.

Assumptions (explicit hypotheses): `m > 0`, `L > 0`; `W` twice differentiable with continuous
second derivative (`W₁`, `W₂`); the fundamental solutions given with `HasDerivAt` hypotheses.

Proof sketch: `sym_second_diff` and `fourth_order_local` (local truncation `≤ 2MΔτ⁴`, `M` a
bound on `(W y/m)''`); `taylor_second_bound`; `stormer_exact_start` (discrete Gronwall
`stab_uniform`); `periodic_shift_solution` (Floquet, from uniqueness via Gronwall); linearity of
the scheme to pass from exact-sample data to the data `(0, 1)`, `(1, 1)` of the determinant.

Rates are stated eventually in `N` (for all sufficiently fine meshes).

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology Matrix

namespace Coelestis.RateTheory

/-- Mean-value bound on an interval in either orientation. -/
theorem abs_sub_le_of_deriv_le (F F' : ℝ → ℝ) (a x B : ℝ) (hF : ∀ s, HasDerivAt F (F' s) s)
    (hB : ∀ s ∈ uIcc a (a + x), |F' s| ≤ B) : |F (a + x) - F a| ≤ B * |x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := F')
    (s := uIcc a (a + x)) (x := a) (y := a + x) (fun s _ => (hF s).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hB s hs) (convex_uIcc a (a + x)) left_mem_uIcc
    right_mem_uIcc
  simpa [Real.norm_eq_abs] using h

/-- Symmetric second difference: `|f(t + Δ) + f(t − Δ) − 2 f(t)| ≤ 2 M Δ²` if `|f''| ≤ M`. -/
theorem sym_second_diff (f f1 f2 : ℝ → ℝ) (t Δ M : ℝ) (hΔ : 0 ≤ Δ)
    (hf : ∀ s, HasDerivAt f (f1 s) s) (hf1 : ∀ s, HasDerivAt f1 (f2 s) s)
    (hM : ∀ s ∈ Icc (t - Δ) (t + Δ), |f2 s| ≤ M) :
    |f (t + Δ) + f (t - Δ) - 2 * f t| ≤ 2 * M * Δ ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t ⟨by linarith, by linarith⟩)
  have hD : ∀ r, HasDerivAt (fun r => f (t + r) + f (t - r) - 2 * f t)
      (f1 (t + r) - f1 (t - r)) r := by
    intro r
    have h1 := HasDerivAt.comp_const_add t r (hf (t + r))
    have h2 := HasDerivAt.comp_const_sub t r (hf (t - r))
    convert (h1.add h2).sub_const (2 * f t) using 1
  have hB : ∀ s ∈ uIcc 0 (0 + Δ), |f1 (t + s) - f1 (t - s)| ≤ 2 * M * Δ := by
    intro s hs
    rw [zero_add, uIcc_of_le hΔ] at hs
    have h := abs_sub_le_of_deriv_le f1 f2 (t - s) (2 * s) M hf1 (fun r hr => by
      apply hM
      rw [uIcc_of_le (by linarith [hs.1])] at hr
      exact ⟨by linarith [hr.1, hs.2], by linarith [hr.2, hs.2]⟩)
    rw [show t - s + 2 * s = t + s by ring,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 * s by linarith [hs.1])] at h
    calc _ ≤ M * (2 * s) := h
      _ ≤ 2 * M * Δ := by nlinarith [hs.2, hM0]
  have h := abs_sub_le_of_deriv_le _ _ 0 Δ (2 * M * Δ) hD hB
  simp only [zero_add, add_zero, sub_zero] at h
  rw [show f t + f t - 2 * f t = 0 by ring, sub_zero, abs_of_nonneg hΔ] at h
  linarith [h]

/-- **Fourth-order local truncation error.** If `ÿ = g` and `|g''| ≤ M` on `[t − Δ, t + Δ]`,
`|y(t + Δ) − 2 y(t) + y(t − Δ) − Δ² g(t)| ≤ 2 M Δ⁴`. -/
theorem fourth_order_local (y y1 g g1 g2 : ℝ → ℝ) (t Δ M : ℝ) (hΔ : 0 ≤ Δ)
    (hy : ∀ s, HasDerivAt y (y1 s) s) (hy1 : ∀ s, HasDerivAt y1 (g s) s)
    (hg : ∀ s, HasDerivAt g (g1 s) s) (hg1 : ∀ s, HasDerivAt g1 (g2 s) s)
    (hM : ∀ s ∈ Icc (t - Δ) (t + Δ), |g2 s| ≤ M) :
    |y (t + Δ) - 2 * y t + y (t - Δ) - Δ ^ 2 * g t| ≤ 2 * M * Δ ^ 4 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t ⟨by linarith, by linarith⟩)
  set H : ℝ → ℝ := fun r => y1 (t + r) - y1 (t - r) - 2 * r * g t with hH
  have hHd : ∀ r, HasDerivAt H (g (t + r) + g (t - r) - 2 * g t) r := by
    intro r
    have h1 := HasDerivAt.comp_const_add t r (hy1 (t + r))
    have h2 := HasDerivAt.comp_const_sub t r (hy1 (t - r))
    have h3 := (hasDerivAt_id r).mul_const (2 * g t)
    convert (h1.sub h2).sub h3 using 1
    · funext x; simp only [hH, Pi.sub_apply, id]; ring
    · simp
  have hHB : ∀ r ∈ Icc 0 Δ, |H r| ≤ 2 * M * Δ ^ 2 * Δ := by
    intro r hr
    have h := abs_sub_le_of_deriv_le H _ 0 r (2 * M * Δ ^ 2) hHd (fun s hs => by
      rw [zero_add, uIcc_of_le hr.1] at hs
      have h2 := sym_second_diff g g1 g2 t s M hs.1 hg hg1 (fun x hx => hM x
        ⟨by linarith [hx.1, hs.2, hr.2], by linarith [hx.2, hs.2, hr.2]⟩)
      calc _ ≤ 2 * M * s ^ 2 := h2
        _ ≤ 2 * M * Δ ^ 2 := by
          have : s ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ hs.1 (hs.2.trans hr.2) 2
          nlinarith)
    have hH0 : H 0 = 0 := by simp [hH]
    rw [zero_add, hH0, sub_zero, abs_of_nonneg hr.1] at h
    calc |H r| ≤ 2 * M * Δ ^ 2 * r := h
      _ ≤ 2 * M * Δ ^ 2 * Δ := mul_le_mul_of_nonneg_left hr.2 (by positivity)
  set Φ : ℝ → ℝ := fun r => y (t + r) + y (t - r) - 2 * y t - r ^ 2 * g t with hΦ
  have hΦd : ∀ r, HasDerivAt Φ (H r) r := by
    intro r
    have h1 := HasDerivAt.comp_const_add t r (hy (t + r))
    have h2 := HasDerivAt.comp_const_sub t r (hy (t - r))
    have h3 := (hasDerivAt_pow 2 r).mul_const (g t)
    convert ((h1.add h2).sub_const (2 * y t)).sub h3 using 1
    simp only [hH]; push_cast; ring
  have h := abs_sub_le_of_deriv_le Φ H 0 Δ (2 * M * Δ ^ 2 * Δ) hΦd (fun s hs => by
    rw [zero_add, uIcc_of_le hΔ] at hs
    exact hHB s hs)
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]; ring
  rw [zero_add, hΦ0, sub_zero, abs_of_nonneg hΔ] at h
  have hEq : Φ Δ = y (t + Δ) - 2 * y t + y (t - Δ) - Δ ^ 2 * g t := by simp only [hΦ]; ring
  rw [hEq] at h
  calc _ ≤ 2 * M * Δ ^ 2 * Δ * Δ := h
    _ = 2 * M * Δ ^ 4 := by ring

/-- Second-order Taylor bound: `|y(a + Δ) − y(a) − Δ ẏ(a) − Δ²/2 ÿ(a)| ≤ G Δ³` if `|y⃛| ≤ G`. -/
theorem taylor_second_bound (y y1 g g1 : ℝ → ℝ) (a Δ G : ℝ) (hΔ : 0 ≤ Δ)
    (hy : ∀ s, HasDerivAt y (y1 s) s) (hy1 : ∀ s, HasDerivAt y1 (g s) s)
    (hg : ∀ s, HasDerivAt g (g1 s) s) (hG : ∀ s ∈ Icc a (a + Δ), |g1 s| ≤ G) :
    |y (a + Δ) - y a - Δ * y1 a - Δ ^ 2 / 2 * g a| ≤ G * Δ ^ 3 := by
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG a ⟨le_rfl, by linarith⟩)
  set Φ : ℝ → ℝ := fun s => y (a + s) - s * y1 a - s ^ 2 / 2 * g a with hΦ
  have hΦd : ∀ s, HasDerivAt Φ (y1 (a + s) - y1 a - s * g a) s := by
    intro s
    have h1 := HasDerivAt.comp_const_add a s (hy (a + s))
    have h2 := (hasDerivAt_id s).mul_const (y1 a)
    have h3 := ((hasDerivAt_pow 2 s).div_const 2).mul_const (g a)
    convert (h1.sub h2).sub h3 using 1
    · funext x; simp only [hΦ, id, Pi.sub_apply]
    · push_cast; simp
  have h := abs_sub_le_of_deriv_le Φ _ 0 Δ (G * Δ ^ 2) hΦd (fun s hs => by
    rw [zero_add, uIcc_of_le hΔ] at hs
    have h1 := taylor_first_bound y1 g g1 a s G hs.1 hy1 hg (fun x hx => hG x
      ⟨hx.1, by linarith [hx.2, hs.2]⟩)
    calc _ ≤ G * s ^ 2 := h1
      _ ≤ G * Δ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 2) hG0)
  have hΦ0 : Φ 0 = y a := by simp [hΦ]
  rw [zero_add, hΦ0, abs_of_nonneg hΔ] at h
  have hEq : Φ Δ - y a = y (a + Δ) - y a - Δ * y1 a - Δ ^ 2 / 2 * g a := by simp only [hΦ]; ring
  rw [hEq] at h
  calc _ ≤ G * Δ ^ 2 * Δ := h
    _ = G * Δ ^ 3 := by ring

/-- **Störmer scheme from exact samples**: with data `(y(0), y(Δ))`, error `O(N² M Δ⁴)` and
discrete-derivative error `O(N M Δ⁴)`. -/
theorem stormer_exact_start (m Δ : ℝ) (W y y1 g1 g2 : ℝ → ℝ) (N : ℕ) (Cw M E : ℝ) (hm : 0 < m)
    (hΔ : 0 ≤ Δ) (hCw : 0 ≤ Cw) (hM0 : 0 ≤ M)
    (hy : ∀ t, HasDerivAt y (y1 t) t) (hy1 : ∀ t, HasDerivAt y1 (W t * y t / m) t)
    (hg : ∀ t, HasDerivAt (fun t => W t * y t / m) (g1 t) t)
    (hg1 : ∀ t, HasDerivAt g1 (g2 t) t)
    (hW : ∀ j : ℕ, 1 ≤ j → j ≤ N → |W (j * Δ)| ≤ Cw)
    (hM : ∀ s ∈ Icc 0 ((N + 1) * Δ), |g2 s| ≤ M)
    (hE : (1 + (N + 1) * (Δ ^ 2 / m * (Cw + 1))) ^ N ≤ E) :
    ∀ j, j ≤ N →
      |(stormer Δ m W (y 0) (y Δ) (j + 1) - y ((j + 1 : ℕ) * Δ)) -
          (stormer Δ m W (y 0) (y Δ) j - y (j * Δ))| ≤ N * (2 * M * Δ ^ 4) * E ∧
      |stormer Δ m W (y 0) (y Δ) (j + 1) - y ((j + 1 : ℕ) * Δ)| ≤
        (N + 1) * (N * (2 * M * Δ ^ 4)) * E := by
  have hS := stab_uniform N (fun j => stormer Δ m W (y 0) (y Δ) j - y (j * Δ))
    (fun j : ℕ => Δ ^ 2 / m * (W (j * Δ) + 0))
    (fun j : ℕ => y ((j : ℝ) * Δ + Δ) - 2 * y (j * Δ) + y ((j : ℝ) * Δ - Δ) -
      Δ ^ 2 * (W (j * Δ) * y (j * Δ) / m))
    (Δ ^ 2 / m * (Cw + 1)) 0 (2 * M * Δ ^ 4) E (by positivity) le_rfl (by positivity)
    (by simp [stormer]) (by simp [stormer]) (coeff_bound Δ m W N Cw hm hW 0 (by simp))
    (fun j h1 h2 => by
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
      have hjN : (j : ℝ) ≤ N := by exact_mod_cast h2
      exact fourth_order_local y y1 (fun t => W t * y t / m) g1 g2 (j * Δ) Δ M hΔ hy hy1 hg hg1
        (fun s hs => hM s ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩))
    (fun j _ => by
      simp only [add_zero]
      rw [stormer_succ_succ]
      push_cast
      rw [show ((j : ℝ) + 1) * Δ + Δ = ((j : ℝ) + 2) * Δ by ring,
        show ((j : ℝ) + 1) * Δ - Δ = (j : ℝ) * Δ by ring]
      field_simp
      ring) hE
  intro j hj
  have h := hS j hj
  simp only [zero_add] at h
  exact h

/-- The fourth-order data of a Jacobi solution: `(W y/m)'` and `(W y/m)''` for `W ∈ C²`. -/
theorem jacobi_g_derivs (m : ℝ) (W W1 W2 y y1 : ℝ → ℝ) (hm : 0 < m)
    (hW : ∀ t, HasDerivAt W (W1 t) t) (hW1 : ∀ t, HasDerivAt W1 (W2 t) t)
    (hy : ∀ t, HasDerivAt y (y1 t) t) (hy1 : ∀ t, HasDerivAt y1 (W t * y t / m) t) :
    (∀ t, HasDerivAt (fun t => W t * y t / m) ((W1 t * y t + W t * y1 t) / m) t) ∧
      ∀ t, HasDerivAt (fun t => (W1 t * y t + W t * y1 t) / m)
        ((W2 t * y t + 2 * W1 t * y1 t + W t * (W t * y t / m)) / m) t := by
  refine ⟨fun t => ((hW t).mul (hy t)).div_const m, fun t => ?_⟩
  have h := (((hW1 t).mul (hy t)).add ((hW t).mul (hy1 t))).div_const m
  convert h using 1
  ring

/-- Bound of a continuous function on `[0, T]`, made nonnegative. -/
theorem exists_abs_bound_Icc (f : ℝ → ℝ) (T : ℝ) (hf : Continuous f) :
    ∃ B, 0 ≤ B ∧ ∀ s ∈ Icc 0 T, |f s| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun s hs => by
    rw [← Real.norm_eq_abs]; exact (hB s hs).trans (le_max_left _ _)⟩

/-- **Floquet shift.** For an `L`-periodic `W`, every solution satisfies
`y(L + T) = y(L) u(T) + ẏ(L) v(T)` (`T ≥ 0`). -/
theorem periodic_shift_solution (m L T : ℝ) (W y y' u u' v v' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 ≤ T) (hWc : Continuous W) (hPer : ∀ t, W (t + L) = W t)
    (hy : ∀ t, HasDerivAt y (y' t) t) (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (W t * u t / m) t)
    (hu0 : u 0 = 1) (hu'0 : u' 0 = 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (W t * v t / m) t)
    (hv0 : v 0 = 0) (hv'0 : v' 0 = 1) :
    y (L + T) = y L * u T + y' L * v T := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_bound_Icc W T hWc
  set K : ℝ := max 1 (B / m) with hK
  have hd : ∀ t, HasDerivAt (fun t => y (t + L) - y L * u t - y' L * v t)
      (y' (t + L) - y L * u' t - y' L * v' t) t := fun t =>
    ((HasDerivAt.comp_add_const t L (hy (t + L))).sub ((hu t).const_mul (y L))).sub
      ((hv t).const_mul (y' L))
  have hd' : ∀ t, HasDerivAt (fun t => y' (t + L) - y L * u' t - y' L * v' t)
      (W t * (y (t + L) - y L * u t - y' L * v t) / m + (fun _ => (0 : ℝ)) t) t := by
    intro t
    have h := ((HasDerivAt.comp_add_const t L (hy' (t + L))).sub ((hu' t).const_mul (y L))).sub
      ((hv' t).const_mul (y' L))
    convert h using 1
    rw [hPer]
    ring
  have hBd := jacobi_perturbation_bound m T K 0 W _ _ (fun _ => (0 : ℝ)) hm hT (le_max_left _ _)
    (fun t ht => (div_le_div_of_nonneg_right (hB t ht) hm.le).trans (le_max_right _ _))
    (fun t _ => by simp) hd hd' (by simp [hu0, hv0]) (by simp [hu'0, hv'0])
  rw [gronwallBound_ε0_δ0] at hBd
  have h0 := abs_nonpos_iff.1 hBd.1
  rw [add_comm]
  linarith

/-- `L/(N+1)` tends to zero. -/
theorem mesh_eventually_le (L δ : ℝ) (hδ : 0 < δ) (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ N : ℕ in atTop, L / (N + c) ≤ δ := by
  have h : Tendsto (fun N : ℕ => L / ((N : ℝ) + c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop)
  exact h.eventually (ge_mem_nhds hδ)

/-- The zero solution of the scheme. -/
theorem stormer_zero_zero (Δ m : ℝ) (W : ℝ → ℝ) (j : ℕ) : stormer Δ m W 0 0 j = 0 := by
  have h := stormer_linear Δ m W 2 0 0 0 0 j
  simp only [mul_zero, add_zero] at h
  linarith

/-- **Second-order periodic Gel'fand–Yaglom rate.** For `W ∈ C²` with `W(τ + L) = W(τ)`,
`|(Δτ²/m)ⁿ det C_n − (tr M(L) − 2)| ≤ C Δτ²` for all sufficiently large `n = k + 3`. -/
theorem periodic_gelfand_yaglom_rate_sq (m L : ℝ) (W W1 W2 u u' v v' : ℝ → ℝ) (hm : 0 < m)
    (hL : 0 < L) (hW : ∀ t, HasDerivAt W (W1 t) t) (hW1 : ∀ t, HasDerivAt W1 (W2 t) t)
    (hW2 : Continuous W2) (hPer : ∀ t, W (t + L) = W t)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (W t * u t / m) t)
    (hu0 : u 0 = 1) (hu'0 : u' 0 = 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (W t * v t / m) t)
    (hv0 : v 0 = 0) (hv'0 : v' 0 = 1) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      |((L / (k + 3)) ^ 2 / m) ^ (k + 3) * (periodicJacobiMatrix (k + 3) m (L / (k + 3)) W).det -
        ((monodromy u u' v v' L).trace - 2)| ≤ C * (L / (k + 3)) ^ 2 := by
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun t => (hW t).continuousAt
  have hW1c : Continuous W1 := continuous_iff_continuousAt.2 fun t => (hW1 t).continuousAt
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hu'c : Continuous u' := continuous_iff_continuousAt.2 fun t => (hu' t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have hv'c : Continuous v' := continuous_iff_continuousAt.2 fun t => (hv' t).continuousAt
  obtain ⟨hgu, hgu1⟩ := jacobi_g_derivs m W W1 W2 u u' hm hW hW1 hu hu'
  obtain ⟨hgv, hgv1⟩ := jacobi_g_derivs m W W1 W2 v v' hm hW hW1 hv hv'
  obtain ⟨Mu, hMu0, hMu⟩ := exists_abs_bound_Icc
    (fun t => (W2 t * u t + 2 * W1 t * u' t + W t * (W t * u t / m)) / m) (2 * L) (by fun_prop)
  obtain ⟨Mv, hMv0, hMv⟩ := exists_abs_bound_Icc
    (fun t => (W2 t * v t + 2 * W1 t * v' t + W t * (W t * v t / m)) / m) (2 * L) (by fun_prop)
  obtain ⟨Cw, hCw0, hCw⟩ := exists_abs_bound_Icc W (2 * L) hWc
  obtain ⟨Gu, hGu0, hGu⟩ := exists_abs_bound_Icc (fun t => W t * u t / m) (2 * L) (by fun_prop)
  obtain ⟨Gv, hGv0, hGv⟩ := exists_abs_bound_Icc (fun t => W t * v t / m) (2 * L) (by fun_prop)
  set M : ℝ := max Mu Mv with hMdef
  have hM0 : 0 ≤ M := le_max_of_le_left hMu0
  set E : ℝ := Real.exp (2 * L ^ 2 / m * (Cw + 1)) with hEdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨4 * L ^ 2 * M * E + 8 * Gu * L ^ 2 * M * E + 4 * L * M * E, ?_⟩
  filter_upwards [mesh_eventually_le L (min 1 (1 / (2 * Gv + 1))) (by positivity) 3 (by norm_num)]
    with k hk
  set N : ℕ := k + 3 with hNdef
  set Δ : ℝ := L / (k + 3) with hΔdef
  have hΔpos : 0 < Δ := div_pos hL (by positivity)
  have hΔ1 : Δ ≤ 1 := hk.trans (min_le_left _ _)
  have hΔv : Δ ≤ 1 / (2 * Gv + 1) := hk.trans (min_le_right _ _)
  have hNr : (N : ℝ) = k + 3 := by rw [hNdef]; push_cast; ring
  have hNL : (N : ℝ) * Δ = L := by rw [hNr, hΔdef]; field_simp
  have hΔL : Δ ≤ L := div_le_self hL.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hN1L : ((N : ℝ) + 1) * Δ ≤ 2 * L := by nlinarith
  have hQ : ((N : ℝ) + 1) * N * Δ ^ 2 ≤ 2 * L ^ 2 := by
    have : ((N : ℝ) + 1) * N * Δ ^ 2 = (((N : ℝ) + 1) * Δ) * ((N : ℝ) * Δ) := by ring
    rw [this, hNL]; nlinarith
  have hE : (1 + (N + 1) * (Δ ^ 2 / m * (Cw + 1))) ^ N ≤ E := by
    have h := (mesh_bounds m L (Cw + 1) hm (by linarith) N (by omega)).2
    have hΔN : Δ = L / N := by rw [hNr]
    rw [hΔN]; exact h
  have hWj : ∀ j : ℕ, 1 ≤ j → j ≤ N → |W (j * Δ)| ≤ Cw := by
    intro j _ h2
    have hj : (j : ℝ) ≤ N := by exact_mod_cast h2
    exact hCw _ ⟨by positivity, by nlinarith⟩
  have hExU := stormer_exact_start m Δ W u u' _ _ N Cw M E hm hΔpos.le hCw0 hM0 hu hu' hgu hgu1
    hWj (fun s hs => (hMu s ⟨hs.1, hs.2.trans hN1L⟩).trans (le_max_left _ _)) hE
  have hExV := stormer_exact_start m Δ W v v' _ _ N Cw M E hm hΔpos.le hCw0 hM0 hv hv' hgv hgv1
    hWj (fun s hs => (hMv s ⟨hs.1, hs.2.trans hN1L⟩).trans (le_max_right _ _)) hE
  rw [hu0] at hExU
  rw [hv0] at hExV
  have eU := (hExU (k + 2) (by omega)).2
  have eV0 := (hExV (k + 2) (by omega)).2
  have eV1 := (hExV (k + 3) (by omega)).1
  have c1 : ((k + 2 + 1 : ℕ) : ℝ) * Δ = L := by
    rw [show ((k + 2 + 1 : ℕ) : ℝ) = (N : ℝ) by rw [hNr], hNL]
  have c2 : ((k + 3 + 1 : ℕ) : ℝ) * Δ = L + Δ := by
    rw [show ((k + 3 + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by rw [hNr]; push_cast; ring, add_mul, hNL,
      one_mul]
  have c3 : ((k + 3 : ℕ) : ℝ) * Δ = L := by
    rw [show ((k + 3 : ℕ) : ℝ) = (N : ℝ) by rw [hNr], hNL]
  rw [c1] at eU eV0
  rw [c2, c3] at eV1
  set U : ℕ → ℝ := stormer Δ m W 1 (u Δ) with hUdef
  set V : ℕ → ℝ := stormer Δ m W 0 (v Δ) with hVdef
  have eU' : |U (k + 3) - u L| ≤ (N + 1) * (N * (2 * M * Δ ^ 4)) * E := eU
  have eV0' : |V (k + 3) - v L| ≤ (N + 1) * (N * (2 * M * Δ ^ 4)) * E := eV0
  have eV1' : |(V (k + 4) - v (L + Δ)) - (V (k + 3) - v L)| ≤ N * (2 * M * Δ ^ 4) * E := eV1
  -- Taylor at the start.
  have hTu := taylor_first_bound u u' (fun t => W t * u t / m) 0 Δ Gu hΔpos.le hu hu'
    (fun s hs => hGu s ⟨hs.1, by linarith [hs.2]⟩)
  rw [zero_add, hu0, hu'0, mul_zero, sub_zero] at hTu
  have hTv := taylor_first_bound v v' (fun t => W t * v t / m) 0 Δ Gv hΔpos.le hv hv'
    (fun s hs => hGv s ⟨hs.1, by linarith [hs.2]⟩)
  rw [zero_add, hv0, hv'0, mul_one, sub_zero] at hTv
  have hGvΔ : Gv * Δ ≤ 1 / 2 := by
    have h1 : Gv * Δ ≤ Gv * (1 / (2 * Gv + 1)) := mul_le_mul_of_nonneg_left hΔv hGv0
    have h2 : Gv * (1 / (2 * Gv + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hvhalf : Δ / 2 ≤ v Δ := by
    have := (abs_le.1 hTv).1
    nlinarith
  have hvpos : 0 < v Δ := by linarith
  have hvne : v Δ ≠ 0 := hvpos.ne'
  -- Floquet and linearity.
  have hFl := periodic_shift_solution m L Δ W v v' u u' v v' hm hΔpos.le hWc hPer hv hv' hu hu'
    hu0 hu'0 hv hv' hv0 hv'0
  have hY01 : ∀ j, stormer Δ m W 0 1 j = V j / v Δ := by
    intro j
    have h := stormer_linear Δ m W (v Δ) 0 1 0 0 j
    simp only [mul_zero, add_zero, mul_one] at h
    rw [stormer_zero_zero, add_zero] at h
    rw [eq_div_iff hvne, mul_comm, hVdef]
    exact h.symm
  have hY11 : ∀ j, stormer Δ m W 1 1 j = U j + (1 - u Δ) / v Δ * V j := by
    intro j
    have h := stormer_linear Δ m W ((1 - u Δ) / v Δ) 0 (v Δ) 1 (u Δ) j
    rw [show (1 - u Δ) / v Δ * 0 + 1 = 1 by ring,
      show (1 - u Δ) / v Δ * v Δ + u Δ = 1 by field_simp; ring] at h
    rw [h, hUdef, hVdef]
    ring
  rw [periodic_det_fundamental m Δ W hm.ne' hΔpos.ne' k, hY11, hY01, hY01, monodromy,
    trace_fin_two_of]
  set a : ℝ := U (k + 3) - u L with ha
  set b : ℝ := V (k + 3) - v L with hb
  set c : ℝ := (V (k + 4) - v (L + Δ)) - (V (k + 3) - v L) with hc
  have hId : U (k + 3) + (1 - u Δ) / v Δ * V (k + 3) + (V (k + 4) / v Δ - V (k + 3) / v Δ) - 2 -
      (u L + v' L - 2) = a + (1 - u Δ) / v Δ * b + c / v Δ := by
    rw [ha, hb, hc, hFl]
    field_simp
    ring
  rw [hId]
  set X : ℝ := (N + 1) * (N * (2 * M * Δ ^ 4)) * E with hXdef
  have hX : X ≤ 4 * L ^ 2 * M * E * Δ ^ 2 := by
    have : X = 2 * M * E * Δ ^ 2 * (((N : ℝ) + 1) * N * Δ ^ 2) := by rw [hXdef]; ring
    rw [this]
    calc _ ≤ 2 * M * E * Δ ^ 2 * (2 * L ^ 2) := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = _ := by ring
  have hYc : N * (2 * M * Δ ^ 4) * E = 2 * M * E * Δ ^ 3 * L := by rw [← hNL]; ring
  have hs : |(1 - u Δ) / v Δ| ≤ 2 * Gu * Δ := by
    rw [abs_div, abs_of_pos hvpos, div_le_iff₀ hvpos, abs_sub_comm]
    calc |u Δ - 1| ≤ Gu * Δ ^ 2 := hTu
      _ = 2 * Gu * Δ * (Δ / 2) := by ring
      _ ≤ 2 * Gu * Δ * v Δ := mul_le_mul_of_nonneg_left hvhalf (by positivity)
  have hcv : |c / v Δ| ≤ 4 * L * M * E * Δ ^ 2 := by
    rw [abs_div, abs_of_pos hvpos, div_le_iff₀ hvpos]
    calc |c| ≤ 2 * M * E * Δ ^ 3 * L := by rw [← hYc]; exact eV1'
      _ = 4 * L * M * E * Δ ^ 2 * (Δ / 2) := by ring
      _ ≤ 4 * L * M * E * Δ ^ 2 * v Δ := mul_le_mul_of_nonneg_left hvhalf (by positivity)
  have hb' : |b| ≤ 4 * L ^ 2 * M * E * Δ ^ 2 := eV0'.trans hX
  have ha' : |a| ≤ 4 * L ^ 2 * M * E * Δ ^ 2 := eU'.trans hX
  have hsb : |(1 - u Δ) / v Δ * b| ≤ 8 * Gu * L ^ 2 * M * E * Δ ^ 2 := by
    rw [abs_mul]
    calc _ ≤ (2 * Gu * Δ) * (4 * L ^ 2 * M * E * Δ ^ 2) :=
          mul_le_mul hs hb' (abs_nonneg _) (by positivity)
      _ = 8 * Gu * L ^ 2 * M * E * Δ ^ 2 * Δ := by ring
      _ ≤ 8 * Gu * L ^ 2 * M * E * Δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hΔ1 (by positivity)
      _ = _ := by ring
  calc |a + (1 - u Δ) / v Δ * b + c / v Δ| ≤
        |a| + |(1 - u Δ) / v Δ * b| + |c / v Δ| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ _ := by linarith

/-- **Second-order Dirichlet Gel'fand–Yaglom rate.** For `W ∈ C²` and the solution with
`y(0) = 0`, `ẏ(0) = 1`, `|det C_N(W)/det C_N(0) − y(L)/L| ≤ C Δτ²` for all large `N`. -/
theorem gelfand_yaglom_rate_sq (m L : ℝ) (W W1 W2 y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : ∀ t, HasDerivAt W (W1 t) t) (hW1 : ∀ t, HasDerivAt W1 (W2 t) t)
    (hW2 : Continuous W2) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t) (hy0 : y 0 = 0) (hy'0 : y' 0 = 1) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      |(jacobiMatrix N m (L / (N + 1)) W).det / (jacobiMatrix N m (L / (N + 1)) (fun _ => 0)).det -
        y L / L| ≤ C * (L / (N + 1)) ^ 2 := by
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun t => (hW t).continuousAt
  have hW1c : Continuous W1 := continuous_iff_continuousAt.2 fun t => (hW1 t).continuousAt
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  have hy'c : Continuous y' := continuous_iff_continuousAt.2 fun t => (hy' t).continuousAt
  obtain ⟨hg, hg1⟩ := jacobi_g_derivs m W W1 W2 y y' hm hW hW1 hy hy'
  obtain ⟨M, hM0, hM⟩ := exists_abs_bound_Icc
    (fun t => (W2 t * y t + 2 * W1 t * y' t + W t * (W t * y t / m)) / m) L (by fun_prop)
  obtain ⟨Cw, hCw0, hCw⟩ := exists_abs_bound_Icc W L hWc
  obtain ⟨G3, hG30, hG3⟩ := exists_abs_bound_Icc (fun t => (W1 t * y t + W t * y' t) / m) L
    (by fun_prop)
  set E : ℝ := Real.exp (L ^ 2 * (Cw + 1) / m) with hEdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨(4 * M * L ^ 2 * E + 2 * G3 * |y L|) / L, ?_⟩
  filter_upwards [mesh_eventually_le L (min 1 (1 / (2 * G3 + 1))) (by positivity) 1 (by norm_num)]
    with N hN
  set Δ : ℝ := L / (N + 1) with hΔdef
  have hΔpos : 0 < Δ := div_pos hL (by positivity)
  have hΔ1 : Δ ≤ 1 := hN.trans (min_le_left _ _)
  have hΔg : Δ ≤ 1 / (2 * G3 + 1) := hN.trans (min_le_right _ _)
  have hNL : ((N : ℝ) + 1) * Δ = L := by rw [hΔdef]; field_simp
  have hΔL : Δ ≤ L := by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hQ : ((N : ℝ) + 1) * N * Δ ^ 2 ≤ L ^ 2 := by
    have : ((N : ℝ) + 1) * N * Δ ^ 2 = (((N : ℝ) + 1) * Δ) * ((N : ℝ) * Δ) := by ring
    rw [this, hNL]
    have : (N : ℝ) * Δ ≤ L := by nlinarith
    nlinarith
  have hE : (1 + (N + 1) * (Δ ^ 2 / m * (Cw + 1))) ^ N ≤ E := by
    set x : ℝ := (N + 1) * (Δ ^ 2 / m * (Cw + 1)) with hx
    have hx0 : 0 ≤ x := by positivity
    calc (1 + x) ^ N ≤ (Real.exp x) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) N
      _ = Real.exp (N * x) := (Real.exp_natCast_mul N x).symm
      _ ≤ E := by
          apply Real.exp_le_exp.2
          have : (N : ℝ) * x = (((N : ℝ) + 1) * N * Δ ^ 2) * ((Cw + 1) / m) := by rw [hx]; ring
          rw [this, show L ^ 2 * (Cw + 1) / m = L ^ 2 * ((Cw + 1) / m) by ring]
          exact mul_le_mul_of_nonneg_right hQ (by positivity)
  have hWj : ∀ j : ℕ, 1 ≤ j → j ≤ N → |W (j * Δ)| ≤ Cw := by
    intro j _ h2
    have hj : (j : ℝ) ≤ N := by exact_mod_cast h2
    exact hCw _ ⟨by positivity, by nlinarith⟩
  have hEx := stormer_exact_start m Δ W y y' _ _ N Cw M E hm hΔpos.le hCw0 hM0 hy hy' hg hg1
    hWj (fun s hs => hM s ⟨hs.1, hs.2.trans hNL.le⟩) hE
  rw [hy0] at hEx
  have e := (hEx N le_rfl).2
  rw [show ((N + 1 : ℕ) : ℝ) * Δ = L by push_cast; exact hNL] at e
  set Y : ℕ → ℝ := stormer Δ m W 0 (y Δ) with hYdef
  -- Taylor at the start: `y(Δ) = Δ + O(Δ³)`.
  have hT := taylor_second_bound y y' (fun t => W t * y t / m) _ 0 Δ G3 hΔpos.le hy hy' hg
    (fun s hs => hG3 s ⟨hs.1, by linarith [hs.2]⟩)
  simp only [zero_add, hy0, hy'0, mul_zero, zero_div, sub_zero, mul_one] at hT
  have hG3Δ : G3 * Δ ≤ 1 / 2 := by
    have h1 : G3 * Δ ≤ G3 * (1 / (2 * G3 + 1)) := mul_le_mul_of_nonneg_left hΔg hG30
    have h2 : G3 * (1 / (2 * G3 + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hT2 : |y Δ - Δ| ≤ G3 * Δ ^ 3 := hT
  have hyhalf : Δ / 2 ≤ y Δ := by
    have h1 := (abs_le.1 hT2).1
    have h2 : G3 * Δ ^ 3 ≤ Δ / 2 := by
      have : G3 * Δ ^ 3 = (G3 * Δ) * (Δ * Δ) := by ring
      rw [this]
      have hΔΔ : Δ * Δ ≤ Δ := by nlinarith
      nlinarith
    linarith
  have hypos : 0 < y Δ := by linarith
  have hY01 : stormer Δ m W 0 1 (N + 1) = Y (N + 1) / y Δ := by
    have h := stormer_linear Δ m W (y Δ) 0 1 0 0 (N + 1)
    simp only [mul_zero, add_zero, mul_one] at h
    rw [stormer_zero_zero, add_zero] at h
    rw [eq_div_iff hypos.ne', mul_comm, hYdef]
    exact h.symm
  rw [jacobi_det_ratio m Δ W hm.ne' hΔpos.ne' N, gyScheme_eq_stormer, hY01, hNL]
  have hId : Δ * (Y (N + 1) / y Δ) / L - y L / L =
      (Δ / y Δ * (Y (N + 1) - y L) + (Δ - y Δ) / y Δ * y L) / L := by
    field_simp
    ring
  rw [hId, abs_div, abs_of_pos hL, div_le_iff₀ hL]
  have hr1 : |Δ / y Δ| ≤ 2 := by
    rw [abs_div, abs_of_pos hΔpos, abs_of_pos hypos, div_le_iff₀ hypos]; linarith
  have hr2 : |(Δ - y Δ) / y Δ| ≤ 2 * G3 * Δ ^ 2 := by
    rw [abs_div, abs_of_pos hypos, div_le_iff₀ hypos, abs_sub_comm]
    calc |y Δ - Δ| ≤ G3 * Δ ^ 3 := hT2
      _ = 2 * G3 * Δ ^ 2 * (Δ / 2) := by ring
      _ ≤ 2 * G3 * Δ ^ 2 * y Δ := mul_le_mul_of_nonneg_left hyhalf (by positivity)
  have hX : (N + 1) * (N * (2 * M * Δ ^ 4)) * E ≤ 2 * M * L ^ 2 * E * Δ ^ 2 := by
    have : ((N : ℝ) + 1) * (N * (2 * M * Δ ^ 4)) * E =
        2 * M * E * Δ ^ 2 * (((N : ℝ) + 1) * N * Δ ^ 2) := by ring
    rw [this]
    calc _ ≤ 2 * M * E * Δ ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = _ := by ring
  have hL0 : L ≠ 0 := hL.ne'
  calc |Δ / y Δ * (Y (N + 1) - y L) + (Δ - y Δ) / y Δ * y L| ≤
        |Δ / y Δ| * |Y (N + 1) - y L| + |(Δ - y Δ) / y Δ| * |y L| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
    _ ≤ 2 * (2 * M * L ^ 2 * E * Δ ^ 2) + 2 * G3 * Δ ^ 2 * |y L| := by
        gcongr
        exact e.trans hX
    _ = (4 * M * L ^ 2 * E + 2 * G3 * |y L|) / L * (L / (N + 1)) ^ 2 * L := by
        rw [← hΔdef]; field_simp; ring

end Coelestis.RateTheory
