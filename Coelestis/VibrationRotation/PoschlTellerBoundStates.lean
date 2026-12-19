import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-!
# Bound states of the integer-depth Pöschl–Teller well

Theory: the one-dimensional stationary Schrödinger equation with the reflectionless
Pöschl–Teller potential `V(x) = -ħ²κ²N(N+1) / (2m cosh²(κx))`, integer `N`, has the
negative energies `E_n = -ħ²κ²(N-n)² / (2m)`, `n = 0, …, N-1`, with explicit
eigenfunctions.

Setting and assumptions: a real line, real-valued wave functions, inverse length `κ`
(any real value for the equations; `κ ≠ 0` or `κ > 0` where stated), integer depth
`N`. Most results use the rescaled scalar equation (units with `ħ²/(2m) = 1`)
`-ψ'' - κ²N(N+1) sech²(κx) ψ = E ψ`; the last theorem restores `ħ` and `m`.

Version: the explicit family is built by supersymmetric intertwining. With the
raising operator `A_a† f = -f' + aκ tanh(κx) f`, one has
`A_a A_a† = H_{a-1} + κ²a²` and `A_a† A_a = H_a + κ²a²`, where
`H_a = -d²/dx² - κ²a(a+1) sech²(κx)`. Hence `A_a†` maps a solution of
`H_{a-1} φ = E φ` to a solution of `H_a ψ = E ψ` (`poschl_teller_raise_intertwining`,
proved for every real `a`). The ground state of depth `N` is `sech(κx)^N`, and level
`n + 1` of depth `N` is `A_N†` applied to level `n` of depth `N - 1`
(`ptBoundState`). Level `n` of depth `N` has the form
`sech(κx)^(N-n) · P(tanh κx)` for a real polynomial `P` with `P(1) ≠ 0` when `κ ≠ 0`.

Proof sketch: derivatives are computed with `HasDerivAt`, using
`tanh' = κ(1 - tanh²)` and `sech² = 1 - tanh²`, so every identity reduces to `ring`.
Nonvanishing: a nonzero polynomial has finitely many roots while `tanh(κx)` is
injective. Decay and square integrability follow from `|P(tanh)| ≤ C` on `[-1, 1]`,
`sech ≤ 1` and `sech²(y) ≤ (1 + y²)⁻¹`.

Not covered: completeness (that these are all the bound states), the
self-adjoint operator and its domain, normalisation constants, and the closed form
of `P` as an associated Legendre function.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open Filter
open scoped Topology

/-- The Pöschl–Teller raising operator `A_a† f = -f' + a κ tanh(κx) f`. -/
noncomputable def ptRaise (κ a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => -deriv f x + a * κ * Real.tanh (κ * x) * f x

/-- Level `n` of the integer-depth `N` Pöschl–Teller well, in the rescaled units:
the ground state is `sech(κx)^N`, and level `n + 1` of depth `N` is the raising
operator `A_N†` applied to level `n` of depth `N - 1`. -/
noncomputable def ptBoundState (κ : ℝ) : ℕ → ℕ → ℝ → ℝ
  | N, 0 => fun x => (Real.cosh (κ * x))⁻¹ ^ N
  | N, n + 1 => ptRaise κ N (ptBoundState κ (N - 1) n)

private lemma hasDerivAt_cosh_mul (κ x : ℝ) :
    HasDerivAt (fun u : ℝ => Real.cosh (κ * u)) (κ * Real.sinh (κ * x)) x := by
  simpa [Function.comp_def, mul_comm] using
    ((Real.hasDerivAt_cosh (κ * x)).comp x ((hasDerivAt_id' x).const_mul κ))

private lemma hasDerivAt_tanh_mul (κ x : ℝ) :
    HasDerivAt (fun u : ℝ => Real.tanh (κ * u)) (κ * (1 - Real.tanh (κ * x) ^ 2)) x := by
  have hS : HasDerivAt (fun u : ℝ => Real.sinh (κ * u)) (κ * Real.cosh (κ * x)) x := by
    simpa [Function.comp_def, mul_comm] using
      ((Real.hasDerivAt_sinh (κ * x)).comp x ((hasDerivAt_id' x).const_mul κ))
  have hc := (Real.cosh_pos (κ * x)).ne'
  have h := hS.div (hasDerivAt_cosh_mul κ x) hc
  simp only [Real.tanh_eq_sinh_div_cosh]
  convert h using 1
  field_simp

private lemma sech_sq_eq (κ x : ℝ) :
    (Real.cosh (κ * x))⁻¹ ^ 2 = 1 - Real.tanh (κ * x) ^ 2 := by
  have hc := (Real.cosh_pos (κ * x)).ne'
  have h := Real.cosh_sq_sub_sinh_sq (κ * x)
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith

private lemma hasDerivAt_sech_pow (κ x : ℝ) (m : ℕ) :
    HasDerivAt (fun u : ℝ => (Real.cosh (κ * u))⁻¹ ^ m)
      (-((m : ℝ) * κ * Real.tanh (κ * x)) * (Real.cosh (κ * x))⁻¹ ^ m) x := by
  have hc := (Real.cosh_pos (κ * x)).ne'
  have h1 : HasDerivAt (fun u : ℝ => (Real.cosh (κ * u))⁻¹)
      (-(κ * Real.tanh (κ * x)) * (Real.cosh (κ * x))⁻¹) x := by
    convert (hasDerivAt_cosh_mul κ x).inv hc using 1
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  convert h1.pow m using 1
  rcases m with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- Ground state: `sech(κx)^N` solves the rescaled equation with energy `-κ²N²`. -/
theorem poschl_teller_ground_state (κ : ℝ) (N : ℕ) (x : ℝ) :
    let ψ := fun t : ℝ => (Real.cosh (κ * t))⁻¹ ^ N
    (-(deriv (deriv ψ) x)) - κ ^ 2 * ((N : ℝ) * (N + 1)) * (Real.cosh (κ * x))⁻¹ ^ 2 * ψ x
      = -κ ^ 2 * (N : ℝ) ^ 2 * ψ x := by
  intro ψ
  have hd : deriv ψ = fun t => -((N : ℝ) * κ * Real.tanh (κ * t)) * (Real.cosh (κ * t))⁻¹ ^ N :=
    funext fun t => (hasDerivAt_sech_pow κ t N).deriv
  have h2 := (((hasDerivAt_tanh_mul κ x).const_mul ((N : ℝ) * κ)).neg).mul
    (hasDerivAt_sech_pow κ x N)
  rw [hd, show deriv (fun t : ℝ => -((N : ℝ) * κ * Real.tanh (κ * t))
      * (Real.cosh (κ * t))⁻¹ ^ N) x = _ from h2.deriv, sech_sq_eq]
  simp only [Pi.neg_apply]
  ring

/-- Supersymmetric intertwining: if `φ` (twice differentiable) solves
`-φ'' - κ²a(a-1) sech²(κx) φ = E φ`, then `A_a† φ = -φ' + aκ tanh(κx) φ` is twice
differentiable and solves `-ψ'' - κ²a(a+1) sech²(κx) ψ = E ψ` with the same `E`. -/
theorem poschl_teller_raise_intertwining (κ a E : ℝ) (φ : ℝ → ℝ)
    (hDiff : Differentiable ℝ φ) (hDiff' : Differentiable ℝ (deriv φ))
    (hEq : ∀ x, -(deriv (deriv φ) x)
      - κ ^ 2 * (a * (a - 1)) * (Real.cosh (κ * x))⁻¹ ^ 2 * φ x = E * φ x) :
    Differentiable ℝ (ptRaise κ a φ) ∧ Differentiable ℝ (deriv (ptRaise κ a φ)) ∧
      ∀ x, -(deriv (deriv (ptRaise κ a φ)) x)
        - κ ^ 2 * (a * (a + 1)) * (Real.cosh (κ * x))⁻¹ ^ 2 * ptRaise κ a φ x
          = E * ptRaise κ a φ x := by
  have hT := hasDerivAt_tanh_mul κ
  have h1 : ∀ x, HasDerivAt φ (deriv φ x) x := fun x => (hDiff x).hasDerivAt
  have h2 : ∀ x, HasDerivAt (deriv φ)
      (-((E + κ ^ 2 * (a * (a - 1)) * (1 - Real.tanh (κ * x) ^ 2)) * φ x)) x := by
    intro x
    refine (hDiff' x).hasDerivAt.congr_deriv ?_
    have h := hEq x
    rw [sech_sq_eq] at h
    linarith
  have hS : ∀ x, HasDerivAt (fun u : ℝ => 1 - Real.tanh (κ * u) ^ 2)
      (-(2 * Real.tanh (κ * x) * (κ * (1 - Real.tanh (κ * x) ^ 2)))) x := by
    intro x
    convert ((hT x).pow 2).const_sub 1 using 1
    ring
  have h3 : ∀ x, HasDerivAt
      (fun u : ℝ => -((E + κ ^ 2 * (a * (a - 1)) * (1 - Real.tanh (κ * u) ^ 2)) * φ u))
      (-((κ ^ 2 * (a * (a - 1)) * (-(2 * Real.tanh (κ * x) * (κ * (1 - Real.tanh (κ * x) ^ 2)))))
        * φ x + (E + κ ^ 2 * (a * (a - 1)) * (1 - Real.tanh (κ * x) ^ 2)) * deriv φ x)) x :=
    fun x => ((((hS x).const_mul (κ ^ 2 * (a * (a - 1)))).const_add E).mul (h1 x)).neg
  have hψ : ∀ x, HasDerivAt (ptRaise κ a φ)
      (-(-((E + κ ^ 2 * (a * (a - 1)) * (1 - Real.tanh (κ * x) ^ 2)) * φ x))
        + a * κ * (κ * (1 - Real.tanh (κ * x) ^ 2)) * φ x
        + a * κ * Real.tanh (κ * x) * deriv φ x) x := by
    intro x
    have h := (h2 x).neg.add (((hT x).const_mul (a * κ)).mul (h1 x))
    exact h.congr_deriv (by ring)
  have hdψ : deriv (ptRaise κ a φ) = fun x =>
      -(-((E + κ ^ 2 * (a * (a - 1)) * (1 - Real.tanh (κ * x) ^ 2)) * φ x))
        + a * κ * (κ * (1 - Real.tanh (κ * x) ^ 2)) * φ x
        + a * κ * Real.tanh (κ * x) * deriv φ x :=
    funext fun x => (hψ x).deriv
  have hD : ∀ x, HasDerivAt (deriv (ptRaise κ a φ)) _ x := fun x => by
    rw [hdψ]
    exact ((h3 x).neg.add ((((hS x).const_mul κ).const_mul (a * κ)).mul (h1 x))).add
      (((hT x).const_mul (a * κ)).mul (h2 x))
  refine ⟨fun x => (hψ x).differentiableAt, fun x => (hD x).differentiableAt, fun x => ?_⟩
  rw [(hD x).deriv]
  simp only [ptRaise]
  rw [sech_sq_eq]
  ring

private lemma bound_state_spec (κ : ℝ) : ∀ n N : ℕ, n ≤ N →
    Differentiable ℝ (ptBoundState κ N n) ∧ Differentiable ℝ (deriv (ptBoundState κ N n)) ∧
      ∀ x, -(deriv (deriv (ptBoundState κ N n)) x)
        - κ ^ 2 * ((N : ℝ) * (N + 1)) * (Real.cosh (κ * x))⁻¹ ^ 2 * ptBoundState κ N n x
          = -κ ^ 2 * ((N : ℝ) - n) ^ 2 * ptBoundState κ N n x
  | 0, N, _ => by
    simp only [ptBoundState]
    have hd : deriv (fun t : ℝ => (Real.cosh (κ * t))⁻¹ ^ N)
        = fun t => -((N : ℝ) * κ * Real.tanh (κ * t)) * (Real.cosh (κ * t))⁻¹ ^ N :=
      funext fun t => (hasDerivAt_sech_pow κ t N).deriv
    refine ⟨fun x => (hasDerivAt_sech_pow κ x N).differentiableAt, ?_, fun x => ?_⟩
    · rw [hd]
      exact fun x => ((((hasDerivAt_tanh_mul κ x).const_mul ((N : ℝ) * κ)).neg).mul
        (hasDerivAt_sech_pow κ x N)).differentiableAt
    · have h := poschl_teller_ground_state κ N x
      simp only [Nat.cast_zero, sub_zero]
      exact h
  | n + 1, N, hn => by
    obtain ⟨hd1, hd2, heq⟩ := bound_state_spec κ n (N - 1) (by omega)
    have hN : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have hEq : ∀ x, -(deriv (deriv (ptBoundState κ (N - 1) n)) x)
        - κ ^ 2 * ((N : ℝ) * ((N : ℝ) - 1)) * (Real.cosh (κ * x))⁻¹ ^ 2
          * ptBoundState κ (N - 1) n x
        = (-κ ^ 2 * ((N : ℝ) - 1 - n) ^ 2) * ptBoundState κ (N - 1) n x := by
      intro x
      have h := heq x
      rw [hN] at h
      linear_combination h
    obtain ⟨r1, r2, r3⟩ := poschl_teller_raise_intertwining κ N _ _ hd1 hd2 hEq
    simp only [ptBoundState]
    refine ⟨r1, r2, fun x => ?_⟩
    push_cast
    linear_combination r3 x

private lemma bound_state_poly (κ : ℝ) : ∀ n N : ℕ, n ≤ N → ∃ p : Polynomial ℝ,
    (κ ≠ 0 → p.eval 1 ≠ 0) ∧
      ∀ x, ptBoundState κ N n x = (Real.cosh (κ * x))⁻¹ ^ (N - n) * p.eval (Real.tanh (κ * x))
  | 0, N, _ => ⟨1, by simp, fun x => by simp [ptBoundState]⟩
  | n + 1, N, hn => by
    obtain ⟨p, hp1, hp⟩ := bound_state_poly κ n (N - 1) (by omega)
    have hm : N - (n + 1) = N - 1 - n := by omega
    refine ⟨Polynomial.C κ * (Polynomial.C (((N - 1 - n : ℕ) : ℝ) + N) * Polynomial.X * p
      - (1 - Polynomial.X ^ 2) * Polynomial.derivative p), fun hκ => ?_, fun x => ?_⟩
    · have hNpos : (0 : ℝ) < ((N - 1 - n : ℕ) : ℝ) + N := by
        have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
        have h0 : (0 : ℝ) ≤ ((N - 1 - n : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hval : (Polynomial.C κ * (Polynomial.C (((N - 1 - n : ℕ) : ℝ) + N) * Polynomial.X * p
          - (1 - Polynomial.X ^ 2) * Polynomial.derivative p)).eval 1
          = κ * ((((N - 1 - n : ℕ) : ℝ) + N) * p.eval 1) := by
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
        ring
      rw [hval]
      exact mul_ne_zero hκ (mul_ne_zero hNpos.ne' (hp1 hκ))
    · have hfun : ptBoundState κ (N - 1) n = fun u =>
          (Real.cosh (κ * u))⁻¹ ^ (N - 1 - n) * p.eval (Real.tanh (κ * u)) :=
        funext hp
      have hd : HasDerivAt (ptBoundState κ (N - 1) n)
          (-(((N - 1 - n : ℕ) : ℝ) * κ * Real.tanh (κ * x)) * (Real.cosh (κ * x))⁻¹ ^ (N - 1 - n)
              * p.eval (Real.tanh (κ * x))
            + (Real.cosh (κ * x))⁻¹ ^ (N - 1 - n)
              * ((Polynomial.derivative p).eval (Real.tanh (κ * x))
                * (κ * (1 - Real.tanh (κ * x) ^ 2)))) x := by
        rw [hfun]
        exact (hasDerivAt_sech_pow κ x (N - 1 - n)).mul
          ((p.hasDerivAt _).comp x (hasDerivAt_tanh_mul κ x))
      simp only [ptBoundState, ptRaise]
      rw [hd.deriv, hp x, hm]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
      ring

/-- Every level `n ≤ N` is differentiable with differentiable derivative. -/
theorem poschl_teller_bound_state_differentiable (κ : ℝ) {N n : ℕ} (hn : n ≤ N) :
    Differentiable ℝ (ptBoundState κ N n) ∧ Differentiable ℝ (deriv (ptBoundState κ N n)) :=
  ⟨(bound_state_spec κ n N hn).1, (bound_state_spec κ n N hn).2.1⟩

/-- Bound-state equation: level `n < N` solves the rescaled Pöschl–Teller equation
`-ψ'' - κ²N(N+1) sech²(κx) ψ = -κ²(N-n)² ψ` at every point. -/
theorem poschl_teller_bound_state_eigen (κ : ℝ) {N n : ℕ} (hn : n < N) (x : ℝ) :
    -(deriv (deriv (ptBoundState κ N n)) x)
      - κ ^ 2 * ((N : ℝ) * (N + 1)) * (Real.cosh (κ * x))⁻¹ ^ 2 * ptBoundState κ N n x
        = -κ ^ 2 * ((N : ℝ) - n) ^ 2 * ptBoundState κ N n x :=
  (bound_state_spec κ n N hn.le).2.2 x

/-- For `κ ≠ 0`, each level `n < N` is not identically zero. -/
theorem poschl_teller_bound_state_ne_zero {κ : ℝ} (hκ : κ ≠ 0) {N n : ℕ} (hn : n < N) :
    ∃ x, ptBoundState κ N n x ≠ 0 := by
  obtain ⟨p, hp1, hp⟩ := bound_state_poly κ n N hn.le
  have hp0 : p ≠ 0 := fun h => hp1 hκ (by simp [h])
  have hinj : Function.Injective (fun x : ℝ => Real.tanh (κ * x)) := by
    intro x y hxy
    have h := congrArg Real.artanh hxy
    simp only [Real.artanh_tanh] at h
    exact mul_left_cancel₀ hκ h
  have hfin : ((fun x : ℝ => Real.tanh (κ * x)) ⁻¹' {y | p.IsRoot y}).Finite :=
    (Polynomial.finite_setOfPred_isRoot hp0).preimage hinj.injOn
  by_contra hall
  simp only [not_exists, not_not] at hall
  have huniv : (Set.univ : Set ℝ) = (fun x : ℝ => Real.tanh (κ * x)) ⁻¹' {y | p.IsRoot y} := by
    ext x
    simp only [Set.mem_univ, Set.mem_preimage, Set.mem_ofPred_eq, true_iff]
    have h := hall x
    rw [hp x] at h
    have hs : (Real.cosh (κ * x))⁻¹ ^ (N - n) ≠ 0 :=
      pow_ne_zero _ (inv_ne_zero (Real.cosh_pos _).ne')
    exact (mul_eq_zero.mp h).resolve_left hs
  exact Set.infinite_univ (huniv ▸ hfin)

/-- Envelope: each level `n ≤ N` is bounded by a constant times `sech(κx)^(N-n)`. -/
theorem poschl_teller_bound_state_bound (κ : ℝ) {N n : ℕ} (hn : n ≤ N) :
    ∃ C : ℝ, ∀ x, |ptBoundState κ N n x| ≤ C * (Real.cosh (κ * x))⁻¹ ^ (N - n) := by
  obtain ⟨p, -, hp⟩ := bound_state_poly κ n N hn
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    p.continuous.continuousOn
  refine ⟨C, fun x => ?_⟩
  have hs : 0 < (Real.cosh (κ * x))⁻¹ ^ (N - n) := pow_pos (inv_pos.mpr (Real.cosh_pos _)) _
  rw [hp x, abs_mul, abs_of_pos hs, mul_comm C]
  have hb := hC (Real.tanh (κ * x)) ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
  rw [Real.norm_eq_abs] at hb
  exact mul_le_mul_of_nonneg_left hb hs.le

private lemma tendsto_sech {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun t : ℝ => (Real.cosh (κ * t))⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => (Real.cosh (κ * t))⁻¹) atBot (𝓝 0) := by
  have hPos : Tendsto (fun t : ℝ => Real.exp (κ * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hκ)
  have hNeg : Tendsto (fun t : ℝ => Real.exp (-(κ * t))) atBot atTop := by
    apply Real.tendsto_exp_atTop.comp
    simpa [neg_mul] using tendsto_id.const_mul_atBot_of_neg (neg_lt_zero.mpr hκ)
  have hCoshTop : Tendsto (fun t : ℝ => Real.cosh (κ * t)) atTop atTop := by
    apply tendsto_atTop_mono (fun t => ?_) (hPos.atTop_div_const (by norm_num : 0 < (2 : ℝ)))
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(κ * t))]
  have hCoshBot : Tendsto (fun t : ℝ => Real.cosh (κ * t)) atBot atTop := by
    apply tendsto_atTop_mono (fun t => ?_) (hNeg.atTop_div_const (by norm_num : 0 < (2 : ℝ)))
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (κ * t)]
  exact ⟨tendsto_inv_atTop_zero.comp hCoshTop, tendsto_inv_atTop_zero.comp hCoshBot⟩

/-- For `κ > 0`, each level `n < N` decays at both spatial infinities. -/
theorem poschl_teller_bound_state_decay {κ : ℝ} (hκ : 0 < κ) {N n : ℕ} (hn : n < N) :
    Tendsto (ptBoundState κ N n) atTop (𝓝 0) ∧ Tendsto (ptBoundState κ N n) atBot (𝓝 0) := by
  obtain ⟨C, hC⟩ := poschl_teller_bound_state_bound κ hn.le
  have hm : N - n ≠ 0 := by omega
  obtain ⟨hTop, hBot⟩ := tendsto_sech hκ
  have key : ∀ l : Filter ℝ, Tendsto (fun t : ℝ => (Real.cosh (κ * t))⁻¹) l (𝓝 0) →
      Tendsto (ptBoundState κ N n) l (𝓝 0) := by
    intro l hl
    have h := (hl.pow (N - n)).const_mul C
    rw [zero_pow hm, mul_zero] at h
    exact squeeze_zero_norm (fun x => by rw [Real.norm_eq_abs]; exact hC x) h
  exact ⟨key _ hTop, key _ hBot⟩

/-- For `κ ≠ 0`, each level `n < N` is square integrable on the line. -/
theorem poschl_teller_bound_state_memLp {κ : ℝ} (hκ : κ ≠ 0) {N n : ℕ} (hn : n < N) :
    MeasureTheory.MemLp (ptBoundState κ N n) 2 MeasureTheory.volume := by
  obtain ⟨C, hC⟩ := poschl_teller_bound_state_bound κ hn.le
  have hcont : Continuous (ptBoundState κ N n) := (bound_state_spec κ n N hn.le).1.continuous
  rw [MeasureTheory.memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  refine ((integrable_inv_one_add_sq.comp_mul_left' hκ).const_mul (C ^ 2)).mono'
    (hcont.pow 2).aestronglyMeasurable (MeasureTheory.ae_of_all _ fun x => ?_)
  have hm : N - n ≠ 0 := by omega
  have hs0 : 0 < (Real.cosh (κ * x))⁻¹ := inv_pos.mpr (Real.cosh_pos _)
  have hs1 : (Real.cosh (κ * x))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have hpow : (Real.cosh (κ * x))⁻¹ ^ (N - n) ≤ (Real.cosh (κ * x))⁻¹ :=
    pow_le_of_le_one hs0.le hs1 hm
  have hsinh : (κ * x) ^ 2 ≤ Real.sinh (κ * x) ^ 2 := by
    rw [sq_le_sq, Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  have hsech : (Real.cosh (κ * x))⁻¹ ^ 2 ≤ (1 + (κ * x) ^ 2)⁻¹ := by
    rw [inv_pow]
    apply inv_anti₀ (by positivity)
    rw [Real.cosh_sq']
    linarith
  have hb := hC x
  calc ‖ptBoundState κ N n x ^ 2‖ = |ptBoundState κ N n x| ^ 2 := by
        rw [Real.norm_eq_abs, abs_pow]
    _ ≤ (C * (Real.cosh (κ * x))⁻¹ ^ (N - n)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    _ = C ^ 2 * ((Real.cosh (κ * x))⁻¹ ^ (N - n)) ^ 2 := by ring
    _ ≤ C ^ 2 * (Real.cosh (κ * x))⁻¹ ^ 2 := by gcongr
    _ ≤ C ^ 2 * (1 + (κ * x) ^ 2)⁻¹ := by gcongr

/-- Physical units: with `ħ` and mass `m`, level `n < N` solves
`-(ħ²/(2m)) ψ'' + V ψ = E ψ` with `V(x) = -ħ²κ²N(N+1) / (2m cosh²(κx))` and
`E = -ħ²κ²(N-n)² / (2m)`. -/
theorem poschl_teller_bound_state_physical (hbar m κ : ℝ) {N n : ℕ} (hn : n < N) (x : ℝ) :
    let V := fun t : ℝ =>
      -(hbar ^ 2 * κ ^ 2 * ((N : ℝ) * (N + 1))) / (2 * m * Real.cosh (κ * t) ^ 2)
    let E := -(hbar ^ 2 * κ ^ 2 * ((N : ℝ) - n) ^ 2) / (2 * m)
    (-(hbar ^ 2 / (2 * m))) * deriv (deriv (ptBoundState κ N n)) x
      + V x * ptBoundState κ N n x = E * ptBoundState κ N n x := by
  intro V E
  have h := poschl_teller_bound_state_eigen κ hn x
  simp only [V, E]
  linear_combination (hbar ^ 2 / (2 * m)) * h

end Coelestis.VibrationRotation
