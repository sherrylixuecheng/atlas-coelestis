import Coelestis.RateTheory.InstantonPeriodicGY

/-!
# Periodic Gel'fand–Yaglom: the continuum limit (RT-13)

Theory. For the periodic fluctuation operator `−m d²/dτ² + W` on a circle of length `L`, the
normalised determinant of the `n`-bead cyclic matrix tends to `tr M(L) − 2`, where
`M(L) = [[u(L), v(L)], [u̇(L), v̇(L)]]` is the monodromy of the Jacobi equation `m ÿ = W y`
built from the fundamental solutions `u` (`u(0) = 1`, `u̇(0) = 0`) and `v` (`v(0) = 0`,
`v̇(0) = 1`).

Setting and assumptions (explicit hypotheses): `m > 0`, `L > 0`, `W` continuous on `ℝ`; the
fundamental solutions are given functions with `HasDerivAt` hypotheses on `ℝ` (their existence
is proved in `InstantonJacobiExistence`). Beads `τ_k = (k + 1)Δτ`, `Δτ = L/n`, `n = N + 3`.

Contents.
* `discrete_stability_pair`: discrete Gronwall bound for a perturbed three-term recursion,
  for both the values and the increments of the error.
* `taylor_first_bound`: `|y(a + Δ) − y(a) − Δ ẏ(a)| ≤ G Δ²` when `|ÿ| ≤ G`.
* `stormer_error_bound`: quantitative error of the Störmer scheme with initial data
  `(y(0), y(0) + Δ ẏ(0))`, for the value at `L` and for the difference quotient at `L`.
* `tendsto_of_mesh_bound`: a mesh-plus-modulus bound gives convergence.
* `stormer_tendsto`: `Y_{N+1} → y(L)` and `(Y_{N+2} − Y_{N+1})/Δτ → ẏ(L)`, `Δτ = L/(N + 1)`.
* `periodic_gelfand_yaglom`: `(Δτ²/m)ⁿ det C_n → tr M(L) − 2`.

Not covered: the continuum primed determinant (the `ε`-derivative of `tr M_ε(L)`, which would
need differentiability of the solutions in a parameter); error rates.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology Matrix

namespace Coelestis.RateTheory

/-- Discrete Gronwall bound for the error of a perturbed three-term recursion: values and
increments. -/
theorem discrete_stability_pair (N : ℕ) (e c τ : ℕ → ℝ) (κ A B : ℝ) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (he0 : e 0 = 0) (he1 : |e 1| ≤ A)
    (hc : ∀ j, 1 ≤ j → j ≤ N → |c j| ≤ κ) (hτ : ∀ j, 1 ≤ j → j ≤ N → |τ j| ≤ B)
    (hRec : ∀ j, j < N → e (j + 2) = 2 * e (j + 1) - e j + c (j + 1) * e (j + 1) - τ (j + 1)) :
    ∀ j, j ≤ N →
      |e (j + 1) - e j| ≤ (A + j * B) * (1 + (N + 1) * κ) ^ j ∧
      |e (j + 1)| ≤ (j + 1) * (A + j * B) * (1 + (N + 1) * κ) ^ j := by
  set h : ℝ := (N + 1) * κ with hh
  have hh0 : 0 ≤ h := by positivity
  have hClaim : ∀ j, j ≤ N →
      |e (j + 1) - e j| ≤ (A + j * B) * (1 + h) ^ j ∧
      |e (j + 1)| ≤ (j + 1) * (A + j * B) * (1 + h) ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [zero_add, he0, sub_zero, Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one,
        one_mul]
      exact ⟨he1, he1⟩
    | succ j ih =>
      intro hj
      obtain ⟨hD, hE⟩ := ih (by omega)
      set X : ℝ := A + j * B with hX
      set p : ℝ := (1 + h) ^ j with hp
      have hX0 : 0 ≤ X := by positivity
      have hp1 : 1 ≤ p := one_le_pow₀ (by linarith)
      have hrec := hRec j (by omega)
      have hcj := hc (j + 1) (by omega) hj
      have hτj := hτ (j + 1) (by omega) hj
      have hκj : κ * (j + 1) ≤ h := by
        rw [hh]
        have : (j : ℝ) + 1 ≤ N + 1 := by exact_mod_cast (show j + 1 ≤ N + 1 by omega)
        nlinarith
      have hDiff : e (j + 1 + 1) - e (j + 1) =
          (e (j + 1) - e j) + c (j + 1) * e (j + 1) - τ (j + 1) := by
        rw [show j + 1 + 1 = j + 2 by ring, hrec]; ring
      have hCE : |c (j + 1) * e (j + 1)| ≤ h * X * p := by
        rw [abs_mul]
        calc |c (j + 1)| * |e (j + 1)| ≤ κ * ((j + 1) * X * p) :=
              mul_le_mul hcj hE (abs_nonneg _) hκ
          _ = (κ * (j + 1)) * X * p := by ring
          _ ≤ h * X * p := by gcongr
      have hD' : |e (j + 1 + 1) - e (j + 1)| ≤ X * p * (1 + h) + B := by
        rw [hDiff]
        calc |(e (j + 1) - e j) + c (j + 1) * e (j + 1) - τ (j + 1)|
            ≤ |e (j + 1) - e j| + |c (j + 1) * e (j + 1)| + |τ (j + 1)| := by
              have h1 := abs_sub ((e (j + 1) - e j) + c (j + 1) * e (j + 1)) (τ (j + 1))
              have h2 := abs_add_le (e (j + 1) - e j) (c (j + 1) * e (j + 1))
              linarith
          _ ≤ X * p + h * X * p + B := by linarith
          _ = X * p * (1 + h) + B := by ring
      have hpow : (1 + h) ^ (j + 1) = p * (1 + h) := by rw [hp, pow_succ]
      have hX1 : (A + ((j + 1 : ℕ) : ℝ) * B) = X + B := by rw [hX]; push_cast; ring
      have hp1h : 1 ≤ p * (1 + h) := one_le_mul_of_one_le_of_one_le hp1 (by linarith)
      have hBB : B ≤ B * (p * (1 + h)) := le_mul_of_one_le_right hB hp1h
      have hNewD : |e (j + 1 + 1) - e (j + 1)| ≤ (X + B) * (p * (1 + h)) := by
        have hexp : (X + B) * (p * (1 + h)) = X * p * (1 + h) + B * (p * (1 + h)) := by ring
        rw [hexp]
        linarith
      refine ⟨by rw [hX1, hpow]; exact hNewD, ?_⟩
      rw [hX1, hpow]
      have hXp : X * p ≤ (X + B) * (p * (1 + h)) := by
        have hp0 : 0 ≤ p := by linarith
        calc X * p ≤ X * (p * (1 + h)) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp0 (by linarith)) hX0
          _ ≤ (X + B) * (p * (1 + h)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      calc |e (j + 1 + 1)| ≤ |e (j + 1)| + |e (j + 1 + 1) - e (j + 1)| := by
            have := abs_add_le (e (j + 1)) (e (j + 1 + 1) - e (j + 1))
            simpa using this
        _ ≤ (j + 1) * X * p + (X + B) * (p * (1 + h)) := by linarith
        _ ≤ (j + 1) * ((X + B) * (p * (1 + h))) + (X + B) * (p * (1 + h)) := by
            have : (j + 1 : ℝ) * X * p = (j + 1) * (X * p) := by ring
            rw [this]
            gcongr
        _ = ((j + 1 : ℕ) + 1 : ℝ) * (X + B) * (p * (1 + h)) := by push_cast; ring
  exact hClaim


/-- First-order Taylor bound: `|y(a + Δ) − y(a) − Δ ẏ(a)| ≤ G Δ²` when `|ÿ| ≤ G` on
`[a, a + Δ]`. -/
theorem taylor_first_bound (y y' g : ℝ → ℝ) (a Δ G : ℝ) (hΔ : 0 ≤ Δ)
    (hy : ∀ s, HasDerivAt y (y' s) s) (hy' : ∀ s, HasDerivAt y' (g s) s)
    (hG : ∀ s ∈ Icc a (a + Δ), |g s| ≤ G) :
    |y (a + Δ) - y a - Δ * y' a| ≤ G * Δ ^ 2 := by
  have hD : ∀ s ∈ Icc a (a + Δ), |y' s - y' a| ≤ G * (s - a) := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := y') (a := a) (b := a + Δ)
      (C := G) (fun s _ => (hy' s).hasDerivWithinAt)
      (fun s hs => by rw [Real.norm_eq_abs]; exact hG s (Ico_subset_Icc_self hs))
    intro s hs
    have := h s hs
    rwa [Real.norm_eq_abs] at this
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG a ⟨le_rfl, by linarith⟩)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => y s - s * y' a) (a := a)
    (b := a + Δ) (C := G * Δ)
    (fun s _ => ((hy s).sub ((hasDerivAt_id s).mul_const (y' a))).hasDerivWithinAt)
    (fun s hs => by
      rw [Real.norm_eq_abs]
      have h1 := hD s (Ico_subset_Icc_self hs)
      simp only [id, one_mul]
      have h2 : G * (s - a) ≤ G * Δ := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hG0
      linarith) (a + Δ) ⟨by linarith, le_rfl⟩
  rw [Real.norm_eq_abs] at h
  have hEq : y (a + Δ) - (a + Δ) * y' a - (y a - a * y' a) = y (a + Δ) - y a - Δ * y' a := by ring
  rw [hEq] at h
  calc |y (a + Δ) - y a - Δ * y' a| ≤ G * Δ * (a + Δ - a) := h
    _ = G * Δ ^ 2 := by ring

/-- **Quantitative error of the Störmer scheme** with initial data `(y(0), y(0) + Δ ẏ(0))`,
`Δ = L/(N + 1)`: bounds for the value at `L` and for the difference quotient at `L`, in terms
of bounds `G` on `ÿ = W y/m`, `C_w` on `W`, and a modulus `ε'` of `ÿ` at scale `Δ`, all on
`[0, 2L]`. -/
theorem stormer_error_bound (m L : ℝ) (N : ℕ) (W y y' : ℝ → ℝ) (G Cw ε' : ℝ) (hm : 0 < m)
    (hL : 0 < L) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t)
    (hG : ∀ s ∈ Icc 0 (2 * L), |W s * y s / m| ≤ G) (hCw : ∀ s ∈ Icc 0 (2 * L), |W s| ≤ Cw)
    (hε' : ∀ s ∈ Icc 0 (2 * L), ∀ t ∈ Icc 0 (2 * L), |s - t| ≤ L / (N + 1) →
      |W s * y s / m - W t * y t / m| ≤ ε') (hε'0 : 0 ≤ ε') :
    |stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1) - y L| ≤
        (L * G * Real.exp (2 * (Cw / m) * L ^ 2)) * (L / (N + 1)) +
          (2 * L ^ 2 * Real.exp (2 * (Cw / m) * L ^ 2)) * ε' ∧
      |(stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 2) -
          stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1)) / (L / (N + 1)) -
          y' L| ≤
        (G * Real.exp (2 * (Cw / m) * L ^ 2) + G) * (L / (N + 1)) +
          (2 * L * Real.exp (2 * (Cw / m) * L ^ 2)) * ε' := by
  set g : ℝ → ℝ := fun t => W t * y t / m with hg
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (2 * (Cw / m) * L ^ 2) := ⟨_, rfl⟩
  rw [← hK]
  have hKpos : 0 < K := by rw [hK]; exact Real.exp_pos _
  have hNpos : (0 : ℝ) < N + 1 := by positivity
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = L / (N + 1) := ⟨_, rfl⟩
  rw [← hΔ]
  rw [← hΔ] at hε'
  have hΔpos : 0 < Δ := by rw [hΔ]; exact div_pos hL hNpos
  have hLΔ : ((N : ℝ) + 1) * Δ = L := by rw [hΔ]; field_simp
  have hΔL : Δ ≤ L := by rw [← hLΔ]; nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 ⟨le_rfl, by linarith⟩)
  have hCw0 : 0 ≤ Cw := (abs_nonneg _).trans (hCw 0 ⟨le_rfl, by linarith⟩)
  set C : ℝ := Cw / m with hCdef
  have hC0 : 0 ≤ C := div_nonneg hCw0 hm.le
  have hMem : ∀ j : ℕ, j ≤ N + 2 → (j : ℝ) * Δ ∈ Icc 0 (2 * L) := by
    intro j hj
    refine ⟨by positivity, ?_⟩
    have : (j : ℝ) ≤ N + 2 := by exact_mod_cast hj
    nlinarith
  set Y : ℕ → ℝ := stormer Δ m W (y 0) (y 0 + Δ * y' 0) with hY
  set e : ℕ → ℝ := fun j => Y j - y (j * Δ) with he
  set c : ℕ → ℝ := fun j => Δ ^ 2 / m * W (j * Δ) with hc
  set τ : ℕ → ℝ := fun j =>
    y ((j + 1) * Δ) - 2 * y (j * Δ) + y ((j - 1) * Δ) - Δ ^ 2 * g (j * Δ) with hτ
  have hRec : ∀ j, j < N + 1 →
      e (j + 2) = 2 * e (j + 1) - e j + c (j + 1) * e (j + 1) - τ (j + 1) := by
    intro j _
    simp only [he, hc, hτ, hg, hY]
    rw [stormer_succ_succ]
    push_cast
    have h1 : ((j : ℝ) + 1 - 1) = j := by ring
    have h2 : ((j : ℝ) + 1 + 1) = j + 2 := by ring
    rw [h1, h2]
    field_simp
    ring
  have he0 : e 0 = 0 := by simp [he, hY, stormer]
  have he1 : |e 1| ≤ G * Δ ^ 2 := by
    have h := taylor_first_bound y y' g 0 Δ G hΔpos.le hy hy' (fun s hs =>
      hG s ⟨hs.1, by linarith [hs.2]⟩)
    simp only [he, hY, stormer, Nat.cast_one, one_mul]
    rw [zero_add] at h
    rw [show y 0 + Δ * y' 0 - y Δ = -(y Δ - y 0 - Δ * y' 0) by ring, abs_neg]
    exact h
  have hcB : ∀ j, 1 ≤ j → j ≤ N + 1 → |c j| ≤ C * Δ ^ 2 := by
    intro j _ hj
    simp only [hc, hCdef]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Δ ^ 2 / m)]
    have hWb := hCw _ (hMem j (by omega))
    calc Δ ^ 2 / m * |W (j * Δ)| ≤ Δ ^ 2 / m * Cw := by gcongr
      _ = Cw / m * Δ ^ 2 := by ring
  have hτB : ∀ j, 1 ≤ j → j ≤ N + 1 → |τ j| ≤ 2 * ε' * Δ ^ 2 := by
    intro j hj1 hj
    have hb := second_diff_bound y y' g (j * Δ) Δ ε' hΔpos.le hy hy' (fun s hs => by
      have hjm := hMem j (by omega)
      have hlo := hMem (j - 1) (by omega)
      have hhi := hMem (j + 1) (by omega)
      have hsL : s ∈ Icc 0 (2 * L) := by
        push_cast [Nat.cast_sub hj1] at hlo hhi
        exact ⟨by nlinarith [hs.1, hlo.1], by nlinarith [hs.2, hhi.2]⟩
      refine hε' s hsL (j * Δ) hjm ?_
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2])
    simp only [hτ]
    have e1 : ((j : ℝ) + 1) * Δ = j * Δ + Δ := by ring
    have e2 : ((j : ℝ) - 1) * Δ = j * Δ - Δ := by ring
    rw [e1, e2]
    exact hb
  have hStab := discrete_stability_pair (N + 1) e c τ (C * Δ ^ 2) (G * Δ ^ 2) (2 * ε' * Δ ^ 2)
    (by positivity) (by positivity) (by positivity) he0 he1 hcB hτB hRec
  set h : ℝ := ((N + 1 : ℕ) + 1 : ℝ) * (C * Δ ^ 2) with hh
  have hh0 : 0 ≤ h := by positivity
  have hPow : (1 + h) ^ (N + 1) ≤ K := by
    have h1 : (1 + h) ^ (N + 1) ≤ Real.exp h ^ (N + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp h]) _
    rw [← Real.exp_natCast_mul] at h1
    rw [hK]
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have h2 : ((N + 1 : ℕ) : ℝ) * h = C * ((N + 1) * Δ) * ((N + 2) * Δ) := by
      rw [hh]; push_cast; ring
    rw [h2, hLΔ]
    have h3 : ((N : ℝ) + 2) * Δ ≤ 2 * L := by nlinarith
    calc C * L * ((N + 2) * Δ) ≤ C * L * (2 * L) := by gcongr
      _ = 2 * C * L ^ 2 := by ring
  have hPowN : (1 + h) ^ N ≤ K :=
    (pow_le_pow_right₀ (by linarith) (Nat.le_succ N)).trans hPow
  have hNΔ : (N : ℝ) * Δ ≤ L := by rw [← hLΔ]; nlinarith
  constructor
  · -- The value at `L`.
    have hV := (hStab N (Nat.le_succ N)).2
    have hEnd : e (N + 1) = Y (N + 1) - y L := by simp only [he]; push_cast; rw [hLΔ]
    rw [hEnd] at hV
    have hPre : ((N : ℝ) + 1) * (G * Δ ^ 2 + N * (2 * ε' * Δ ^ 2)) ≤
        L * G * Δ + 2 * ε' * L ^ 2 := by
      have h4 : ((N : ℝ) + 1) * (G * Δ ^ 2 + N * (2 * ε' * Δ ^ 2)) =
          ((N + 1) * Δ) * G * Δ + 2 * ε' * ((N + 1) * Δ) * (N * Δ) := by ring
      rw [h4, hLΔ]
      have : 2 * ε' * L * (N * Δ) ≤ 2 * ε' * L * L := by gcongr
      nlinarith
    calc |Y (N + 1) - y L| ≤ ((N : ℝ) + 1) * (G * Δ ^ 2 + N * (2 * ε' * Δ ^ 2)) * (1 + h) ^ N :=
          hV
      _ ≤ (L * G * Δ + 2 * ε' * L ^ 2) * K :=
          mul_le_mul hPre hPowN (by positivity) (by positivity)
      _ = L * G * K * Δ + 2 * L ^ 2 * K * ε' := by ring
  · -- The difference quotient at `L`.
    have hD := (hStab (N + 1) le_rfl).1
    have hEq1 : e (N + 1 + 1) - e (N + 1) =
        (Y (N + 2) - Y (N + 1)) - (y (L + Δ) - y L) := by
      simp only [he]; push_cast
      rw [show ((N : ℝ) + 1 + 1) * Δ = (N + 1) * Δ + Δ by ring, hLΔ]
      ring
    rw [hEq1] at hD
    have hT := taylor_first_bound y y' g L Δ G hΔpos.le hy hy' (fun s hs =>
      hG s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hPre : (G * Δ ^ 2 + ((N + 1 : ℕ) : ℝ) * (2 * ε' * Δ ^ 2)) * (1 + h) ^ (N + 1) ≤
        (G * Δ + 2 * ε' * L) * K * Δ := by
      have h4 : (G * Δ ^ 2 + ((N + 1 : ℕ) : ℝ) * (2 * ε' * Δ ^ 2)) =
          (G * Δ + 2 * ε' * ((N + 1) * Δ)) * Δ := by push_cast; ring
      rw [h4, hLΔ]
      have : 0 ≤ (G * Δ + 2 * ε' * L) * Δ := by positivity
      nlinarith
    have hSplit : (Y (N + 2) - Y (N + 1)) / Δ - y' L =
        (((Y (N + 2) - Y (N + 1)) - (y (L + Δ) - y L)) + (y (L + Δ) - y L - Δ * y' L)) / Δ := by
      field_simp; ring
    rw [hSplit, abs_div, abs_of_pos hΔpos, div_le_iff₀ hΔpos]
    calc |((Y (N + 2) - Y (N + 1)) - (y (L + Δ) - y L)) + (y (L + Δ) - y L - Δ * y' L)|
        ≤ |(Y (N + 2) - Y (N + 1)) - (y (L + Δ) - y L)| + |y (L + Δ) - y L - Δ * y' L| :=
          abs_add_le _ _
      _ ≤ (G * Δ + 2 * ε' * L) * K * Δ + G * Δ ^ 2 := by linarith
      _ = ((G * K + G) * Δ + 2 * L * K * ε') * Δ := by ring

/-- A bound by the mesh plus a modulus that can be made arbitrarily small gives convergence. -/
theorem tendsto_of_mesh_bound (F : ℕ → ℝ) (L a b : ℝ) (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : ∀ ε' > 0, ∃ δ > 0, ∀ N : ℕ, L / (N + 1) < δ → |F N| ≤ a * (L / (N + 1)) + b * ε') :
    Tendsto F atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hFδ⟩ := hF (ε / (2 * (b + 1))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L / δ + 2 * a * L / ε)
  refine ⟨N₀, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N + 1 := by positivity
  have hNbig : L / δ + 2 * a * L / ε < N + 1 := by
    have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h0 : 0 ≤ 2 * a * L / ε := by positivity
  have h0' : 0 ≤ L / δ := by positivity
  have hΔδ : L / (N + 1) < δ := by
    rw [div_lt_iff₀ hNpos]
    have h1 : L / δ < N + 1 := by linarith
    rw [div_lt_iff₀ hδ] at h1
    linarith
  have haΔ : a * (L / (N + 1)) < ε / 2 + ε / 2 * 0 + 0 + 0 := by
    have h1 : 2 * a * L / ε < N + 1 := by linarith
    rw [div_lt_iff₀ hε] at h1
    rw [mul_div_assoc', div_lt_iff₀ hNpos]
    nlinarith
  have hbε : b * (ε / (2 * (b + 1))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  rw [Real.dist_eq, sub_zero]
  have := hFδ N hΔδ
  linarith

/-- **Convergence of the Störmer scheme with general data**, value and difference quotient:
with `Δτ = L/(N + 1)` and data `(y(0), y(0) + Δτ ẏ(0))`, `Y_{N+1} → y(L)` and
`(Y_{N+2} − Y_{N+1})/Δτ → ẏ(L)`. -/
theorem stormer_tendsto (m L : ℝ) (W y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t) :
    Tendsto (fun N : ℕ => stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1))
        atTop (𝓝 (y L)) ∧
      Tendsto (fun N : ℕ =>
        (stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 2) -
          stormer (L / (N + 1)) m W (y 0) (y 0 + L / (N + 1) * y' 0) (N + 1)) / (L / (N + 1)))
        atTop (𝓝 (y' L)) := by
  set g : ℝ → ℝ := fun t => W t * y t / m with hg
  have hyCont : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  have hgCont : Continuous g := by simp only [hg]; fun_prop
  have hIcc : IsCompact (Icc (0 : ℝ) (2 * L)) := isCompact_Icc
  obtain ⟨Gb, hGb⟩ := hIcc.exists_bound_of_continuousOn hgCont.continuousOn
  obtain ⟨Cb, hCb⟩ := hIcc.exists_bound_of_continuousOn hW.continuousOn
  set G : ℝ := max Gb 0 with hGdef
  set Cw : ℝ := max Cb 0 with hCwdef
  have hG0 : 0 ≤ G := le_max_right _ _
  have hG : ∀ s ∈ Icc 0 (2 * L), |W s * y s / m| ≤ G := fun s hs =>
    (hGb s hs).trans (le_max_left _ _)
  have hCw : ∀ s ∈ Icc 0 (2 * L), |W s| ≤ Cw := fun s hs => (hCb s hs).trans (le_max_left _ _)
  have hgU := hIcc.uniformContinuousOn_of_continuous hgCont.continuousOn
  have hMod : ∀ ε' > 0, ∃ δ > 0, ∀ N : ℕ, L / (N + 1) < δ →
      ∀ s ∈ Icc 0 (2 * L), ∀ t ∈ Icc 0 (2 * L), |s - t| ≤ L / (N + 1) →
        |W s * y s / m - W t * y t / m| ≤ ε' := by
    intro ε' hε'
    obtain ⟨δ, hδ, hδU⟩ := Metric.uniformContinuousOn_iff.1 hgU ε' hε'
    refine ⟨δ, hδ, fun N hN s hs t ht hst => ?_⟩
    have := hδU s hs t ht (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at this
    exact this.le
  set K : ℝ := Real.exp (2 * (Cw / m) * L ^ 2) with hK
  have hK0 : 0 ≤ K := (Real.exp_pos _).le
  constructor
  · rw [← tendsto_sub_nhds_zero_iff]
    refine tendsto_of_mesh_bound _ L (L * G * K) (2 * L ^ 2 * K) hL (by positivity)
      (by positivity) fun ε' hε' => ?_
    obtain ⟨δ, hδ, hU⟩ := hMod ε' hε'
    exact ⟨δ, hδ, fun N hN => (stormer_error_bound m L N W y y' G Cw ε' hm hL hy hy' hG hCw
      (hU N hN) hε'.le).1⟩
  · rw [← tendsto_sub_nhds_zero_iff]
    refine tendsto_of_mesh_bound _ L (G * K + G) (2 * L * K) hL (by positivity)
      (by positivity) fun ε' hε' => ?_
    obtain ⟨δ, hδ, hU⟩ := hMod ε' hε'
    exact ⟨δ, hδ, fun N hN => (stormer_error_bound m L N W y y' G Cw ε' hm hL hy hy' hG hCw
      (hU N hN) hε'.le).2⟩

/-- The monodromy matrix of the Jacobi equation over one period, from the fundamental
solutions `u` (`u(0) = 1`, `u̇(0) = 0`) and `v` (`v(0) = 0`, `v̇(0) = 1`). -/
def monodromy (u u' v v' : ℝ → ℝ) (L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u L, v L; u' L, v' L]

/-- **Periodic Gel'fand–Yaglom theorem (discretised operator).** With `n = N + 3` beads and
`Δτ = L/n`, the normalised determinant of the periodic fluctuation matrix of
`−m d²/dτ² + W` tends to `tr M(L) − 2`. -/
theorem periodic_gelfand_yaglom (m L : ℝ) (W u u' v v' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' (W t * u t / m) t) (hu0 : u 0 = 1) (hu'0 : u' 0 = 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (W t * v t / m) t)
    (hv0 : v 0 = 0) (hv'0 : v' 0 = 1) :
    Tendsto (fun N : ℕ => (((L / (N + 3)) ^ 2 / m) ^ (N + 3) *
        (periodicJacobiMatrix (N + 3) m (L / (N + 3)) W).det)) atTop
      (𝓝 ((monodromy u u' v v' L).trace - 2)) := by
  have hU := ((tendsto_add_atTop_iff_nat 2).2
    (stormer_tendsto m L W u u' hm hL hW hu hu').1)
  have hV := ((tendsto_add_atTop_iff_nat 2).2
    (stormer_tendsto m L W v v' hm hL hW hv hv').2)
  rw [monodromy, trace_fin_two_of]
  refine ((hU.add hV).sub_const 2).congr fun N => ?_
  have hΔ : L / (((N + 2 : ℕ) : ℝ) + 1) = L / (N + 3) := by push_cast; ring_nf
  have hΔ0 : L / ((N : ℝ) + 3) ≠ 0 := (div_pos hL (by positivity)).ne'
  simp only [hΔ, hu0, hu'0, hv0, hv'0, mul_zero, add_zero, zero_add, mul_one]
  rw [periodic_det_fundamental m _ W hm.ne' hΔ0 N]
  have hLin := fun j => stormer_linear (L / (N + 3)) m W (L / (N + 3)) 0 1 0 0 j
  simp only [mul_zero, add_zero, mul_one] at hLin
  have h00 : ∀ j, stormer (L / (N + 3)) m W 0 0 j = 0 := by
    intro j
    have h := stormer_linear (L / (N + 3)) m W 2 0 0 0 0 j
    simp only [mul_zero, add_zero] at h
    linarith
  rw [show N + 2 + 2 = N + 4 by rfl, show N + 2 + 1 = N + 3 by rfl, hLin, hLin, h00, h00]
  field_simp
  ring

end Coelestis.RateTheory
