import Coelestis.RateTheory.InstantonContinuumLink
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fluctuation determinants: discrete Gel'fand–Yaglom and the collective coordinate (RT-13)

Theory. The prefactor of the instanton rate contains the determinant of the fluctuation
operator `−m d²/dτ² + W(τ)` with `W = V''(q(τ))`, normalised by the free operator `−m d²/dτ²`.
On `[0, L]` with Dirichlet ends it is computed by the Gel'fand–Yaglom method: the ratio equals
`y(L)/L`, where `y` solves the Jacobi equation `m ÿ = W y`, `y(0) = 0`, `ẏ(0) = 1`. The time
translation zero mode of the bounce is traded for a collective coordinate with Jacobian
`√(S₀/m)`, where `S₀ = m ∫ q̇²` is the bounce action.

Setting and assumptions (explicit hypotheses).
* Discretisation: `N` interior beads at `τ_k = (k + 1)Δτ`, `L = (N + 1)Δτ`; the Dirichlet
  fluctuation matrix `jacobiMatrix` is tridiagonal, diagonal `2m/Δτ² + W(τ_k)`, off-diagonal
  `−m/Δτ²`.
* Convergence: `m > 0`, `L > 0`, `W` continuous, `y` twice differentiable on `ℝ` with
  `m ÿ = W y`, `y(0) = 0`, `ẏ(0) = 1` (the existence of `y` is a hypothesis).

Contents.
* `tridiag_det_succ_succ`: the three-term recursion for tridiagonal determinants (Laplace
  expansion and reversal).
* `discrete_gelfand_yaglom`: `Δτ (Δτ²/m)^N det J_N = Y_{N+1}`, where `Y` is the Störmer
  (central-difference) scheme for the Jacobi equation, `gyScheme`; `free_jacobi_det`:
  `det J_N⁰ = (N + 1)(m/Δτ²)^N`; `jacobi_det_ratio`: `det J_N / det J_N⁰ = Y_{N+1}/L`.
* `gyScheme_tendsto`: the scheme converges, `Y_{N+1} → y(L)` as `N → ∞` (consistency from a
  second-order Taylor bound with continuous `ÿ`, stability from a discrete Gronwall bound).
* `gelfand_yaglom`: `det J_N / det J_N⁰ → y(L)/L`.
* Collective coordinate: `bounce_velocity_sq_integral` (`m ∫_0^{2T} q̇² = S₀`, the bounce
  action), `bounce_translate_velocity_sq` (the same for every translate of the periodic
  bounce), `collective_coordinate_factor` (integrating the zero-mode Jacobian
  `√(m/2πħ)·‖∂_{τ₀} q(· + τ₀)‖` over the orbit gives `2T √(S₀/(2πħ))`), and
  `bounce_discrete_zero_mode_norm` (for the sampled ring, `Σ (x_{k+1} − x_k)²/Δτ → S₀/m`).

Not covered here: the primed determinant (in `InstantonPrimedDeterminant` and
`InstantonPeriodicGY`); the existence theorem for the Jacobi equation (in
`InstantonJacobiExistence`). Not covered: the full Faddeev–Popov change of variables in `ℝᴺ`
(collective plus transverse coordinates); error terms.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory Matrix

namespace Coelestis.RateTheory

/-! ### Tridiagonal determinants -/

/-- The symmetric tridiagonal `n × n` matrix with diagonal `d 0, …, d (n − 1)` and constant
off-diagonal `b`. -/
def tridiag (n : ℕ) (d : ℕ → ℝ) (b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i : ℕ) = j then d i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then b else 0

/-- Expansion along the first column. -/
theorem tridiag_det_top (n : ℕ) (d : ℕ → ℝ) (b : ℝ) :
    (tridiag (n + 2) d b).det = d 0 * (tridiag (n + 1) (fun i => d (i + 1)) b).det -
      b ^ 2 * (tridiag n (fun i => d (i + 2)) b).det := by
  have hz2 : ((0 : Fin (n + 2)) : ℕ) = 0 := rfl
  have hz1 : ((0 : Fin (n + 1)) : ℕ) = 0 := rfl
  have ho2 : ((Fin.succ 0 : Fin (n + 2)) : ℕ) = 1 := rfl
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hRest : ∑ i : Fin n, (-1 : ℝ) ^ ((i.succ.succ : Fin (n + 2)) : ℕ) *
      tridiag (n + 2) d b i.succ.succ 0 *
      ((tridiag (n + 2) d b).submatrix (i.succ.succ).succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : tridiag (n + 2) d b i.succ.succ 0 = 0 := by
      simp only [tridiag, Fin.val_succ, Fin.val_zero]
      split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [false_or, or_false] at *; omega) | (simp_all; done) | (exfalso; simp_all; omega)
    rw [h0, mul_zero, zero_mul]
  rw [hRest, add_zero]
  have hA00 : tridiag (n + 2) d b 0 0 = d 0 := by simp [tridiag]
  have hA10 : tridiag (n + 2) d b (Fin.succ 0) 0 = b := by
    simp only [tridiag, Fin.val_succ, Fin.val_zero]
    split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [false_or, or_false] at *; omega) | (simp_all; done) | (exfalso; simp_all; omega)
  have hM0 : (tridiag (n + 2) d b).submatrix (Fin.succAbove 0) Fin.succ =
      tridiag (n + 1) (fun i => d (i + 1)) b := by
    ext i j
    simp only [Fin.succAbove_zero, submatrix_apply, tridiag, Fin.val_succ]
    split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [false_or, or_false] at *; omega) | (simp_all; done) | (exfalso; simp_all; omega)
  set B := (tridiag (n + 2) d b).submatrix (Fin.succ 0 : Fin (n + 2)).succAbove Fin.succ with hB
  have h1 : ((Fin.succ 0 : Fin (n + 2)).succAbove 0 : ℕ) = 0 := rfl
  have hBdet : B.det = b * (tridiag n (fun i => d (i + 2)) b).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hRest2 : ∑ j : Fin n, (-1 : ℝ) ^ ((j.succ : Fin (n + 1)) : ℕ) * B 0 j.succ *
        (B.submatrix Fin.succ j.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : B 0 j.succ = 0 := by
        simp only [hB, submatrix_apply, tridiag, Fin.val_succ, h1]
        split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [false_or, or_false] at *; omega) | (simp_all; done) | (exfalso; simp_all; omega)
      rw [h0, mul_zero, zero_mul]
    rw [hRest2, add_zero]
    have hB00 : B 0 0 = b := by
      simp only [hB, submatrix_apply, tridiag, Fin.val_succ, h1, Fin.val_zero]
      split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [false_or, or_false] at *; omega) | (simp_all; done) | (exfalso; simp_all; omega)
    have hBsub : B.submatrix Fin.succ (Fin.succAbove 0) = tridiag n (fun i => d (i + 2)) b := by
      ext i j
      have h2 : ((Fin.succ 0 : Fin (n + 2)).succAbove i.succ : ℕ) = i + 2 := by
        rw [show (Fin.succ 0 : Fin (n + 2)) = 1 from rfl, Fin.one_succAbove_succ]
        simp
      simp only [hB, Fin.succAbove_zero, submatrix_apply, tridiag, h2, Fin.val_succ]
      split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [false_or, or_false] at *; omega) | (simp_all; done) | (exfalso; simp_all; omega)
    rw [hB00, hBsub]
    simp
  rw [hA00, hA10, hM0, hBdet]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one]
  ring

/-- Reversal: the determinant only depends on the diagonal read backwards or forwards. -/
theorem tridiag_det_rev (n : ℕ) (d d' : ℕ → ℝ) (b : ℝ)
    (hRev : ∀ i, i < n → d' i = d (n - 1 - i)) :
    (tridiag n d' b).det = (tridiag n d b).det := by
  have hEq : tridiag n d' b = (tridiag n d b).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    simp only [tridiag, submatrix_apply, Fin.revPerm_apply, Fin.val_rev]
    split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [false_or, or_false] at *; omega) | (simp_all; done) | (exfalso; simp_all; omega) | (rw [hRev i hi]; congr 1; omega)
  rw [hEq, Matrix.det_submatrix_equiv_self]

/-- **Three-term recursion** for the leading blocks:
`det T_{n+2} = d(n + 1) det T_{n+1} − b² det T_n`. -/
theorem tridiag_det_succ_succ (n : ℕ) (d : ℕ → ℝ) (b : ℝ) :
    (tridiag (n + 2) d b).det =
      d (n + 1) * (tridiag (n + 1) d b).det - b ^ 2 * (tridiag n d b).det := by
  rw [← tridiag_det_rev (n + 2) d (fun i => d (n + 1 - i)) b (fun i _ => by congr 1),
    tridiag_det_top]
  rw [tridiag_det_rev (n + 1) d (fun i => d (n + 1 - (i + 1))) b (fun i hi => by congr 1; omega),
    tridiag_det_rev n d (fun i => d (n + 1 - (i + 2))) b (fun i hi => by congr 1; omega)]
  simp

/-! ### Discrete Gel'fand–Yaglom -/

/-- The Dirichlet fluctuation matrix of `−m d²/dτ² + W` with `N` interior beads at
`τ_k = (k + 1)Δτ`. -/
noncomputable def jacobiMatrix (N : ℕ) (m Δ : ℝ) (W : ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  tridiag N (fun k => 2 * m / Δ ^ 2 + W ((k + 1) * Δ)) (-(m / Δ ^ 2))

/-- The Störmer (central-difference) scheme for `m ÿ = W y`, `y(0) = 0`, `ẏ(0) = 1`:
`Y₀ = 0`, `Y₁ = Δ`, `Y_{j+2} = 2Y_{j+1} − Y_j + (Δ²/m) W((j + 1)Δ) Y_{j+1}`. -/
noncomputable def gyScheme (Δ m : ℝ) (W : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => Δ
  | (j + 2) => 2 * gyScheme Δ m W (j + 1) - gyScheme Δ m W j +
      Δ ^ 2 / m * W ((j + 1) * Δ) * gyScheme Δ m W (j + 1)

/-- **Discrete Gel'fand–Yaglom identity.** The normalised determinant of the `N`-bead
fluctuation matrix is the `(N + 1)`-th step of the Störmer scheme for the Jacobi equation. -/
theorem discrete_gelfand_yaglom (m Δ : ℝ) (W : ℝ → ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0) (N : ℕ) :
    Δ * (Δ ^ 2 / m) ^ N * (jacobiMatrix N m Δ W).det = gyScheme Δ m W (N + 1) := by
  have hPair : ∀ k : ℕ,
      Δ * (Δ ^ 2 / m) ^ k * (jacobiMatrix k m Δ W).det = gyScheme Δ m W (k + 1) ∧
      Δ * (Δ ^ 2 / m) ^ (k + 1) * (jacobiMatrix (k + 1) m Δ W).det =
        gyScheme Δ m W (k + 2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [jacobiMatrix, gyScheme], ?_⟩
      simp only [jacobiMatrix, gyScheme]
      simp [tridiag]
      field_simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      unfold jacobiMatrix at ih ⊢
      rw [tridiag_det_succ_succ]
      have hY : gyScheme Δ m W (k + 1 + 2) = 2 * gyScheme Δ m W (k + 2) -
          gyScheme Δ m W (k + 1) + Δ ^ 2 / m * W ((((k + 1 : ℕ) : ℝ) + 1) * Δ) *
          gyScheme Δ m W (k + 2) := rfl
      rw [hY, ← ih.1, ← ih.2]
      generalize (tridiag (k + 1) (fun k => 2 * m / Δ ^ 2 + W ((↑k + 1) * Δ)) (-(m / Δ ^ 2))).det
        = D1
      generalize (tridiag k (fun k => 2 * m / Δ ^ 2 + W ((↑k + 1) * Δ)) (-(m / Δ ^ 2))).det = D0
      generalize W ((((k + 1 : ℕ) : ℝ) + 1) * Δ) = w
      rw [pow_succ (Δ ^ 2 / m) (k + 1), pow_succ (Δ ^ 2 / m) k]
      generalize (Δ ^ 2 / m) ^ k = u
      field_simp
      ring
  exact (hPair N).1

theorem gyScheme_free (Δ m : ℝ) (j : ℕ) : gyScheme Δ m (fun _ => 0) j = j * Δ := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp [gyScheme]
    | 1 => simp [gyScheme]
    | (j + 2) =>
      simp only [gyScheme, mul_zero, zero_mul, add_zero]
      rw [ih (j + 1) (by omega), ih j (by omega)]
      push_cast
      ring

/-- The free Dirichlet determinant: `det J_N⁰ = (N + 1)(m/Δτ²)^N`. -/
theorem free_jacobi_det (m Δ : ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0) (N : ℕ) :
    (jacobiMatrix N m Δ (fun _ => 0)).det = (N + 1) * (m / Δ ^ 2) ^ N := by
  have h := discrete_gelfand_yaglom m Δ (fun _ => 0) hm hΔ N
  rw [gyScheme_free] at h
  set u : ℝ := (Δ ^ 2 / m) ^ N with hu
  set v : ℝ := (m / Δ ^ 2) ^ N with hv
  have huv : u * v = 1 := by
    rw [hu, hv, ← mul_pow, div_mul_div_comm, mul_comm (Δ ^ 2) m, div_self, one_pow]
    exact mul_ne_zero hm (pow_ne_zero 2 hΔ)
  set D := (jacobiMatrix N m Δ (fun _ => 0)).det
  calc D = D * (u * v) := by rw [huv, mul_one]
    _ = (Δ * u * D) * v / Δ := by field_simp
    _ = (N + 1) * v := by rw [h]; push_cast; field_simp

/-- **Gel'fand–Yaglom ratio at finite `N`.** With `L = (N + 1)Δτ`,
`det J_N / det J_N⁰ = Y_{N+1}/L`. -/
theorem jacobi_det_ratio (m Δ : ℝ) (W : ℝ → ℝ) (hm : m ≠ 0) (hΔ : Δ ≠ 0) (N : ℕ) :
    (jacobiMatrix N m Δ W).det / (jacobiMatrix N m Δ (fun _ => 0)).det =
      gyScheme Δ m W (N + 1) / ((N + 1) * Δ) := by
  rw [free_jacobi_det m Δ hm hΔ, ← discrete_gelfand_yaglom m Δ W hm hΔ N]
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  have hv : (m / Δ ^ 2) ^ N ≠ 0 := pow_ne_zero _ (div_ne_zero hm (pow_ne_zero 2 hΔ))
  have huv : (Δ ^ 2 / m) ^ N * (m / Δ ^ 2) ^ N = 1 := by
    rw [← mul_pow, div_mul_div_comm, mul_comm (Δ ^ 2) m, div_self, one_pow]
    exact mul_ne_zero hm (pow_ne_zero 2 hΔ)
  rw [div_eq_div_iff (mul_ne_zero hN hv) (mul_ne_zero hN hΔ)]
  linear_combination (-((N + 1) * Δ * (jacobiMatrix N m Δ W).det)) * huv

/-! ### Convergence of the scheme -/

/-- Discrete Gronwall bound for the error of a perturbed three-term recursion. -/
theorem discrete_stability (N : ℕ) (e c τ : ℕ → ℝ) (κ A B : ℝ) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (he0 : e 0 = 0) (he1 : |e 1| ≤ A)
    (hc : ∀ j, 1 ≤ j → j ≤ N → |c j| ≤ κ) (hτ : ∀ j, 1 ≤ j → j ≤ N → |τ j| ≤ B)
    (hRec : ∀ j, j < N → e (j + 2) = 2 * e (j + 1) - e j + c (j + 1) * e (j + 1) - τ (j + 1)) :
    |e (N + 1)| ≤ (N + 1) * (A + N * B) * (1 + (N + 1) * κ) ^ N := by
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
  exact (hClaim N le_rfl).2

/-- Second-order Taylor bound for a central second difference. -/
theorem second_diff_bound (y y' g : ℝ → ℝ) (t Δ ε : ℝ) (hΔ : 0 ≤ Δ)
    (hy : ∀ s, HasDerivAt y (y' s) s) (hy' : ∀ s, HasDerivAt y' (g s) s)
    (hg : ∀ s ∈ Icc (t - Δ) (t + Δ), |g s - g t| ≤ ε) :
    |y (t + Δ) - 2 * y t + y (t - Δ) - Δ ^ 2 * g t| ≤ 2 * ε * Δ ^ 2 := by
  set H : ℝ → ℝ := fun r => y' (t + r) - y' (t - r) - 2 * r * g t with hH
  have hHDeriv : ∀ r, HasDerivAt H (g (t + r) + g (t - r) - 2 * g t) r := by
    intro r
    have h1 := HasDerivAt.comp_const_add t r (hy' (t + r))
    have h2 := HasDerivAt.comp_const_sub t r (hy' (t - r))
    have h3 := ((hasDerivAt_id r).mul_const (2 * g t))
    refine ((h1.sub h2).sub h3).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · simp
    · exact Filter.Eventually.of_forall fun x => by simp only [hH, Pi.sub_apply, id]; ring
  have hHBound : ∀ r ∈ Icc 0 Δ, |H r| ≤ 2 * ε * r := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := H) (a := 0) (b := Δ)
      (C := 2 * ε) (fun r _ => (hHDeriv r).hasDerivWithinAt) (fun r hr => by
        rw [Real.norm_eq_abs]
        have h1 := hg (t + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have h2 := hg (t - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
        calc |g (t + r) + g (t - r) - 2 * g t| = |(g (t + r) - g t) + (g (t - r) - g t)| := by
              ring_nf
          _ ≤ |g (t + r) - g t| + |g (t - r) - g t| := abs_add_le _ _
          _ ≤ 2 * ε := by linarith)
    intro r hr
    have := h r hr
    simp only [hH, add_zero, sub_zero, mul_zero, sub_self, Real.norm_eq_abs] at this
    simpa [hH] using this
  set G : ℝ → ℝ := fun s => y (t + s) + y (t - s) - 2 * y t - s ^ 2 * g t with hG
  have hGDeriv : ∀ s, HasDerivAt G (H s) s := by
    intro s
    have h1 := HasDerivAt.comp_const_add t s (hy (t + s))
    have h2 := HasDerivAt.comp_const_sub t s (hy (t - s))
    have h3 := (hasDerivAt_pow 2 s).mul_const (g t)
    refine (((h1.add h2).sub_const (2 * y t)).sub h3).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · simp only [hH]; push_cast; ring
    · exact Filter.Eventually.of_forall fun x => by simp only [hG, Pi.add_apply, Pi.sub_apply]
  have hε : 0 ≤ ε := by
    have := hg t ⟨by linarith, by linarith⟩
    rwa [sub_self, abs_zero] at this
  have hG' := norm_image_sub_le_of_norm_deriv_le_segment' (f := G) (a := 0) (b := Δ)
    (C := 2 * ε * Δ) (fun s _ => (hGDeriv s).hasDerivWithinAt) (fun s hs => by
      rw [Real.norm_eq_abs]
      have h1 := hHBound s (Ico_subset_Icc_self hs)
      exact h1.trans (mul_le_mul_of_nonneg_left hs.2.le (by linarith))) Δ ⟨hΔ, le_rfl⟩
  simp only [hG, add_zero, sub_zero, Real.norm_eq_abs] at hG'
  have hEq : y (t + Δ) + y (t - Δ) - 2 * y t - Δ ^ 2 * g t - (y t + y t - 2 * y t - 0 ^ 2 * g t) =
      y (t + Δ) - 2 * y t + y (t - Δ) - Δ ^ 2 * g t := by ring
  rw [hEq] at hG'
  nlinarith

/-- **Convergence of the Störmer scheme** to the solution of `m ÿ = W y`, `y(0) = 0`,
`ẏ(0) = 1`: with `Δτ = L/(N + 1)`, `Y_{N+1} → y(L)`. -/
theorem gyScheme_tendsto (m L : ℝ) (W y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t) (hy0 : y 0 = 0) (hy'0 : y' 0 = 1) :
    Tendsto (fun N : ℕ => gyScheme (L / (N + 1)) m W (N + 1)) atTop (𝓝 (y L)) := by
  set g : ℝ → ℝ := fun t => W t * y t / m with hg
  have hyCont : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  have hgCont : Continuous g := by simp only [hg]; fun_prop
  have hIcc : IsCompact (Icc (0 : ℝ) L) := isCompact_Icc
  obtain ⟨Gb, hGb⟩ := hIcc.exists_bound_of_continuousOn hgCont.continuousOn
  obtain ⟨Cw, hCw⟩ := hIcc.exists_bound_of_continuousOn hW.continuousOn
  set G : ℝ := max Gb 0 with hGdef
  set C : ℝ := max Cw 0 / m with hCdef
  have hG0 : 0 ≤ G := le_max_right _ _
  have hC0 : 0 ≤ C := div_nonneg (le_max_right _ _) hm.le
  have hgU := hIcc.uniformContinuousOn_of_continuous hgCont.continuousOn
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (C * L ^ 2) := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; exact Real.exp_pos _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ε / (4 * L ^ 2 * K) := ⟨_, rfl⟩
  have hε'pos : 0 < ε' := by rw [hε']; exact div_pos hε (mul_pos (by positivity) hKpos)
  obtain ⟨δ, hδpos, hδU⟩ := Metric.uniformContinuousOn_iff.1 hgU ε' hε'pos
  -- Choose `N₀` with `Δ < δ` and `L G Δ K < ε/2`.
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L / δ + 2 * L ^ 2 * G * K / ε)
  refine ⟨N₀, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N + 1 := by positivity
  set Δ : ℝ := L / (N + 1) with hΔ
  have hΔpos : 0 < Δ := div_pos hL hNpos
  have hNbig : L / δ + 2 * L ^ 2 * G * K / ε < N + 1 := by
    have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hΔδ : Δ < δ := by
    have h1 : L / δ < N + 1 := by
      have : 0 ≤ 2 * L ^ 2 * G * K / ε := by positivity
      linarith
    rw [div_lt_iff₀ hδpos] at h1
    rw [hΔ, div_lt_iff₀ hNpos]
    linarith
  have hΔsmall : L * G * Δ * K < ε / 2 := by
    have h1 : 2 * L ^ 2 * G * K / ε < N + 1 := by
      have : 0 ≤ L / δ := by positivity
      linarith
    rw [div_lt_iff₀ hε] at h1
    rw [hΔ]
    rw [show L * G * (L / (N + 1)) * K = L ^ 2 * G * K / (N + 1) by ring,
      div_lt_iff₀ hNpos]
    nlinarith
  have hLΔ : ((N : ℝ) + 1) * Δ = L := by rw [hΔ]; field_simp
  -- Error sequence.
  set e : ℕ → ℝ := fun j => gyScheme Δ m W j - y (j * Δ) with he
  set c : ℕ → ℝ := fun j => Δ ^ 2 / m * W (j * Δ) with hc
  set τ : ℕ → ℝ := fun j =>
    y ((j + 1) * Δ) - 2 * y (j * Δ) + y ((j - 1) * Δ) - Δ ^ 2 * g (j * Δ) with hτ
  have hMem : ∀ j : ℕ, j ≤ N + 1 → (j : ℝ) * Δ ∈ Icc 0 L := by
    intro j hj
    refine ⟨by positivity, ?_⟩
    rw [← hLΔ]
    have : (j : ℝ) ≤ N + 1 := by exact_mod_cast hj
    nlinarith
  have hRec : ∀ j, j < N → e (j + 2) = 2 * e (j + 1) - e j + c (j + 1) * e (j + 1) - τ (j + 1) := by
    intro j _
    simp only [he, hc, hτ, hg]
    have hY : gyScheme Δ m W (j + 2) = 2 * gyScheme Δ m W (j + 1) - gyScheme Δ m W j +
        Δ ^ 2 / m * W ((j + 1) * Δ) * gyScheme Δ m W (j + 1) := rfl
    rw [hY]
    push_cast
    have h1 : ((j : ℝ) + 1 - 1) = j := by ring
    have h2 : ((j : ℝ) + 1 + 1) = j + 2 := by ring
    rw [h1, h2]
    field_simp
    ring
  have he0 : e 0 = 0 := by simp [he, gyScheme, hy0]
  -- First step.
  have he1 : |e 1| ≤ G * Δ ^ 2 := by
    have hy'b : ∀ s ∈ Icc 0 Δ, |y' s - 1| ≤ G * s := by
      have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := y') (a := 0) (b := Δ)
        (C := G) (fun s _ => (hy' s).hasDerivWithinAt) (fun s hs => by
          have hsL : s ∈ Icc 0 L := ⟨hs.1, by
            have : Δ ≤ L := by rw [← hLΔ]; nlinarith
            linarith [hs.2]⟩
          exact (hGb s hsL).trans (le_max_left _ _))
      intro s hs
      have := h s hs
      rwa [Real.norm_eq_abs, hy'0, sub_zero] at this
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => y s - s) (a := 0)
      (b := Δ) (C := G * Δ) (fun s _ => ((hy s).sub (hasDerivAt_id s)).hasDerivWithinAt)
      (fun s hs => by
        rw [Real.norm_eq_abs]
        have := hy'b s (Ico_subset_Icc_self hs)
        nlinarith [hs.1, hs.2]) Δ ⟨hΔpos.le, le_rfl⟩
    simp only [hy0, sub_zero, Real.norm_eq_abs] at h
    simp only [he, gyScheme, Nat.cast_one, one_mul]
    rw [abs_sub_comm]
    nlinarith
  have hcB : ∀ j, 1 ≤ j → j ≤ N → |c j| ≤ C * Δ ^ 2 := by
    intro j _ hj
    simp only [hc, hCdef]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Δ ^ 2 / m)]
    have hWb := (hCw _ (hMem j (by omega))).trans (le_max_left Cw 0)
    rw [Real.norm_eq_abs] at hWb
    calc Δ ^ 2 / m * |W (j * Δ)| ≤ Δ ^ 2 / m * max Cw 0 := by gcongr
      _ = max Cw 0 / m * Δ ^ 2 := by ring
  have hτB : ∀ j, 1 ≤ j → j ≤ N → |τ j| ≤ 2 * ε' * Δ ^ 2 := by
    intro j hj1 hj
    have hb := second_diff_bound y y' g (j * Δ) Δ ε' hΔpos.le hy hy' (fun s hs => by
      have hjm := hMem j (by omega)
      have hlo := hMem (j - 1) (by omega)
      have hhi := hMem (j + 1) (by omega)
      have hsL : s ∈ Icc 0 L := by
        push_cast [Nat.cast_sub hj1] at hlo hhi
        exact ⟨by nlinarith [hs.1, hlo.1], by nlinarith [hs.2, hhi.2]⟩
      have hd : dist s (j * Δ) < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1, hs.2]
      have := hδU s hsL (j * Δ) hjm hd
      rw [Real.dist_eq] at this
      exact this.le)
    simp only [hτ]
    have e1 : ((j : ℝ) + 1) * Δ = j * Δ + Δ := by ring
    have e2 : ((j : ℝ) - 1) * Δ = j * Δ - Δ := by ring
    rw [e1, e2]
    exact hb
  have hStab := discrete_stability N e c τ (C * Δ ^ 2) (G * Δ ^ 2) (2 * ε' * Δ ^ 2)
    (by positivity) (by positivity) (by positivity) he0 he1 hcB hτB hRec
  have hEnd : e (N + 1) = gyScheme Δ m W (N + 1) - y L := by
    simp only [he]; push_cast; rw [hLΔ]
  rw [hEnd] at hStab
  rw [Real.dist_eq]
  -- Bound the right-hand side.
  have hPow : (1 + (N + 1) * (C * Δ ^ 2)) ^ N ≤ K := by
    have h1 : (1 + (N + 1) * (C * Δ ^ 2)) ^ N ≤ Real.exp ((N + 1) * (C * Δ ^ 2)) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((N + 1) * (C * Δ ^ 2))]) N
    rw [← Real.exp_natCast_mul] at h1
    rw [hK]
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have h2 : (N : ℝ) * ((N + 1) * (C * Δ ^ 2)) = C * (N * Δ) * ((N + 1) * Δ) := by ring
    rw [h2, hLΔ]
    have h3 : (N : ℝ) * Δ ≤ L := by rw [← hLΔ]; nlinarith
    calc C * (N * Δ) * L ≤ C * L * L := by gcongr
      _ = C * L ^ 2 := by ring
  have hPre : ((N : ℝ) + 1) * (G * Δ ^ 2 + N * (2 * ε' * Δ ^ 2)) ≤ L * G * Δ + 2 * ε' * L ^ 2 := by
    have h3 : (N : ℝ) * Δ ≤ L := by rw [← hLΔ]; nlinarith
    have h4 : ((N : ℝ) + 1) * (G * Δ ^ 2 + N * (2 * ε' * Δ ^ 2)) =
        ((N + 1) * Δ) * G * Δ + 2 * ε' * ((N + 1) * Δ) * (N * Δ) := by ring
    rw [h4, hLΔ]
    have : 2 * ε' * L * (N * Δ) ≤ 2 * ε' * L * L := by gcongr
    nlinarith
  have hε'K : 2 * ε' * L ^ 2 * K = ε / 2 := by
    rw [hε']
    have hL2 : L ^ 2 ≠ 0 := by positivity
    have hK0 : K ≠ 0 := hKpos.ne'
    field_simp
    ring
  calc |gyScheme Δ m W (N + 1) - y L|
      ≤ ((N : ℝ) + 1) * (G * Δ ^ 2 + N * (2 * ε' * Δ ^ 2)) * (1 + (N + 1) * (C * Δ ^ 2)) ^ N :=
        hStab
    _ ≤ (L * G * Δ + 2 * ε' * L ^ 2) * K := by
        apply mul_le_mul hPre hPow (by positivity) (by positivity)
    _ = L * G * Δ * K + 2 * ε' * L ^ 2 * K := by ring
    _ < ε := by rw [hε'K]; linarith

/-- **Gel'fand–Yaglom theorem (discretised operator).** With `Δτ = L/(N + 1)`, the ratio of the
Dirichlet determinants of `−m d²/dτ² + W` and `−m d²/dτ²` on `N` beads tends to `y(L)/L`,
where `m ÿ = W y`, `y(0) = 0`, `ẏ(0) = 1`. -/
theorem gelfand_yaglom (m L : ℝ) (W y y' : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hy' : ∀ t, HasDerivAt y' (W t * y t / m) t) (hy0 : y 0 = 0) (hy'0 : y' 0 = 1) :
    Tendsto (fun N : ℕ => (jacobiMatrix N m (L / (N + 1)) W).det /
      (jacobiMatrix N m (L / (N + 1)) (fun _ => 0)).det) atTop (𝓝 (y L / L)) := by
  have h := (gyScheme_tendsto m L W y y' hm hL hW hy hy' hy0 hy'0).div_const L
  refine h.congr fun N => ?_
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [jacobi_det_ratio m _ W hm.ne' (div_pos hL (by positivity)).ne' N]
  congr 1
  field_simp

/-! ### The collective coordinate -/

/-- The zero-mode norm: `m ∫_0^{2T} q̇² = S₀ = 2 ∫_a^b √(2m(V − E))`, the bounce action. -/
theorem bounce_velocity_sq_integral (m E a b T : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    m * ∫ τ in (0 : ℝ)..2 * T, deriv q τ ^ 2 = 2 * wkbBarrierIntegral m E V a b := by
  rw [← bounce_action_of_isBounce m E a b T V q q' hm hT hVDiff hA hBounce,
    ← intervalIntegral.integral_const_mul]
  unfold euclideanActionFrom
  have hEn := isBounce_energy m E a b T V q q' hVDiff hA hBounce hm
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (2 * T)] with τ hne hτ
  rw [uIoc_of_le (by linarith)] at hτ
  have hτ' : τ ∈ Ioo 0 (2 * T) := ⟨hτ.1, lt_of_le_of_ne hτ.2 hne⟩
  rw [(hBounce.1 τ hτ').1.deriv, ← hEn τ (Ioo_subset_Icc_self hτ')]
  ring

/-- The zero-mode norm along the orbit: every translate of the periodically continued bounce
has `m ∫_0^{2T} q̇² = S₀`. -/
theorem bounce_translate_velocity_sq (m E a b T c : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    m * ∫ τ in (0 : ℝ)..2 * T,
      deriv (fun σ => periodicContinuation (2 * T) (by linarith) q (σ + c)) τ ^ 2 =
      2 * wkbBarrierIntegral m E V a b := by
  have h2T : (0 : ℝ) < 2 * T := by linarith
  set p := periodicContinuation (2 * T) (by linarith) q with hp
  have hPer : Function.Periodic p (2 * T) := periodicContinuation_periodic _ _ q
  have hdPer : Function.Periodic (fun τ => deriv p τ ^ 2) (2 * T) := by
    intro τ
    have hd : deriv p (τ + 2 * T) = deriv p τ := by
      rw [← deriv_comp_add_const]
      congr 1
      funext x
      exact hPer x
    simp only [hd]
  simp_rw [deriv_comp_add_const]
  rw [intervalIntegral.integral_comp_add_right (fun τ => deriv p τ ^ 2) c, zero_add]
  have h := hdPer.intervalIntegral_add_eq c 0
  rw [zero_add] at h
  rw [add_comm (2 * T) c, h, ← bounce_velocity_sq_integral m E a b T V q q' hm hT hVDiff hA hBounce]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (2 * T)] with τ hne hτ
  rw [uIoc_of_le h2T.le] at hτ
  have hτ' : τ ∈ Ioo 0 (2 * T) := ⟨hτ.1, lt_of_le_of_ne hτ.2 hne⟩
  have hEv : p =ᶠ[𝓝 τ] q :=
    Filter.eventually_of_mem (Ioo_mem_nhds hτ'.1 hτ'.2) fun σ hσ =>
      periodicContinuation_eq _ _ q σ (Ioo_subset_Ico_self hσ)
  rw [hEv.deriv_eq]

/-- **Collective-coordinate factor.** The Jacobian of the zero-mode amplitude with respect to
the collective coordinate `τ₀` is the norm `‖∂_{τ₀} q(· + τ₀)‖ = (∫_0^{2T} q̇²)^{1/2}`. Integrated
over the orbit `τ₀ ∈ [0, 2T]` with the Gaussian normalisation `√(m/2πħ)` it gives
`2T √(S₀/(2πħ))`, `S₀ = 2 ∫_a^b √(2m(V − E))`. -/
theorem collective_coordinate_factor (m E a b T ħ : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hħ : 0 < ħ) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    ∫ τ₀ in (0 : ℝ)..2 * T, Real.sqrt (m / (2 * Real.pi * ħ)) *
      Real.sqrt (∫ τ in (0 : ℝ)..2 * T,
        deriv (fun σ => periodicContinuation (2 * T) (by linarith) q (σ + τ₀)) τ ^ 2) =
      2 * T * Real.sqrt (2 * wkbBarrierIntegral m E V a b / (2 * Real.pi * ħ)) := by
  have hConst : ∀ τ₀ : ℝ, Real.sqrt (m / (2 * Real.pi * ħ)) *
      Real.sqrt (∫ τ in (0 : ℝ)..2 * T,
        deriv (fun σ => periodicContinuation (2 * T) (by linarith) q (σ + τ₀)) τ ^ 2) =
      Real.sqrt (2 * wkbBarrierIntegral m E V a b / (2 * Real.pi * ħ)) := by
    intro τ₀
    have h := bounce_translate_velocity_sq m E a b T τ₀ V q q' hm hT hVDiff hA hBounce
    rw [← Real.sqrt_mul (by positivity), ← h]
    congr 1
    field_simp
  simp_rw [hConst]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- **Discrete zero-mode norm.** For the ring of `N + 1` beads sampled from the bounce, the
generator of the cyclic shift, `u_k = x_{k+1} − x_k`, satisfies `Σ u_k²/Δτ → S₀/m`. -/
theorem bounce_discrete_zero_mode_norm (m E a b T : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    Tendsto (fun N : ℕ => ∑ k : Fin (N + 1),
      (sampledPath N (2 * T) q (k + 1) - sampledPath N (2 * T) q k) ^ 2 / (2 * T / (N + 1)))
      atTop (𝓝 (2 * wkbBarrierIntegral m E V a b / m)) := by
  have h := ringPolymerAction_tendsto 2 0 (2 * T) (fun _ => 0) q q' (by linarith)
    continuous_const hBounce.2.1 hBounce.2.2.1 (fun τ hτ => (hBounce.1 τ hτ).1)
    (by rw [hBounce.2.2.2.2.2.2.1, hBounce.2.2.2.1])
  have hLim : euclideanActionFrom 2 0 (fun _ => 0) q 0 (2 * T) =
      2 * wkbBarrierIntegral m E V a b / m := by
    rw [← bounce_velocity_sq_integral m E a b T V q q' hm hT hVDiff hA hBounce]
    unfold euclideanActionFrom
    field_simp
    simp
  rw [hLim] at h
  refine h.congr fun N => ?_
  unfold ringPolymerAction
  refine Finset.sum_congr rfl fun k _ => ?_
  have hΔ : (2 * T / ((N : ℝ) + 1)) ≠ 0 := by positivity
  field_simp
  ring

end Coelestis.RateTheory
