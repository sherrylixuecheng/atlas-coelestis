import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-!
# Bound states of the Morse oscillator (VR-04 extension)

Theory: the one-dimensional stationary Schrödinger equation with the Morse potential
`V(x) = λ²(1 - e^{-x})²` (dimensionless coordinate `x = a(r - r_e)`, energies in units of
`ħ²a²/(2m)`, depth parameter `λ = √(2mD)/(aħ)`) has, for every integer
`0 ≤ n < λ - 1/2`, the bound level `E_n = λ² - (λ - 1/2 - n)²` with an explicit
eigenfunction. Equivalently `E_n = 2λ(n + 1/2) - (n + 1/2)²`, the Morse term formula.

Setting and assumptions: a real line, real-valued wave functions, the rescaled equation
`-ψ'' + λ²(1 - e^{-x})² ψ = E ψ`. The equations hold for every real `λ` and every `n`;
the nonvanishing, envelope, decay and square-integrability results assume the bound-level
condition `n < λ - 1/2` as the explicit hypothesis `hBound`.

Version: the eigenfunctions are built by supersymmetric intertwining, as for the
Pöschl–Teller well (VR-22). For fixed `β` and real `α` put
`H_α = -d²/dx² + β² e^{-2x} - β(2α + 1) e^{-x}` and `W_α = α - β e^{-x}`. The raising
operator `A_α† f = -f' + W_α f` satisfies `A_α A_α† = H_{α-1} + α²` and
`A_α† A_α = H_α + α²`, so it maps solutions of `H_{α-1} φ = E φ` to solutions of
`H_α ψ = E ψ` (`morse_raise_intertwining`). The ground level of `H_α` is
`exp(-αx - βe^{-x})` with energy `-α²`, and level `n + 1` at `α` is `A_α†` applied to
level `n` at `α - 1` (`morseLevel`), with energy `-(α - n)²`. The Morse Hamiltonian is
`H_α + λ²` at `β = λ`, `α = λ - 1/2`. Level `n` equals
`exp(-(α - n)x - βe^{-x}) P(e^{-x})` for a real polynomial `P` with `P(0) ≠ 0` when
`n < α` (up to normalisation an associated Laguerre polynomial in `2λe^{-x}`).

Proof sketch: derivatives are computed with `HasDerivAt` and every identity reduces to
`ring`. Nonvanishing: a nonzero polynomial has finitely many roots and `x ↦ e^{-x}` is
injective. Envelope: `ψ(x) cosh((α - n)x/2)` is continuous and tends to zero at both
ends (polynomial times `y^s e^{-βy}` as `y = e^{-x} → ∞`, and `e^{-sx} → 0` as
`x → ∞`), hence bounded; decay and square integrability then follow as for VR-22.

Not covered: completeness (that these are all bound states), the self-adjoint operator
and its domain, normalisation constants, orthogonality, the identification of `P` with
an associated Laguerre polynomial, scattering states, and the physical-units rescaling,
which is stated only in words above.
Catalogue id: VR-04 (new local extension; parent unchanged). Written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open Filter
open scoped Topology

/-- The Morse raising operator `A_α† f = -f' + (α - β e^{-x}) f`. -/
noncomputable def morseRaise (α β : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => -deriv f x + (α - β * Real.exp (-x)) * f x

/-- Level `n` of `H_α = -d²/dx² + β² e^{-2x} - β(2α + 1) e^{-x}`: the ground level is
`exp(-αx - βe^{-x})`, and level `n + 1` at `α` is the raising operator `A_α†` applied to
level `n` at `α - 1`. The Morse level `n` of depth `λ` is `morseLevel λ n (λ - 1/2)`. -/
noncomputable def morseLevel (β : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, α => fun x => Real.exp (-α * x - β * Real.exp (-x))
  | n + 1, α => morseRaise α β (morseLevel β n (α - 1))

private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
  simpa using (hasDerivAt_neg x).exp

/-- Supersymmetric intertwining: if `φ` (twice differentiable) solves
`-φ'' + (β² e^{-2x} - β(2α - 1) e^{-x}) φ = E φ`, then `A_α† φ = -φ' + (α - βe^{-x}) φ`
is twice differentiable and solves `-ψ'' + (β² e^{-2x} - β(2α + 1) e^{-x}) ψ = E ψ`. -/
theorem morse_raise_intertwining (α β E : ℝ) (φ : ℝ → ℝ)
    (hDiff : Differentiable ℝ φ) (hDiff' : Differentiable ℝ (deriv φ))
    (hEq : ∀ x, -(deriv (deriv φ) x)
      + (β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α - 1) * Real.exp (-x)) * φ x = E * φ x) :
    Differentiable ℝ (morseRaise α β φ) ∧ Differentiable ℝ (deriv (morseRaise α β φ)) ∧
      ∀ x, -(deriv (deriv (morseRaise α β φ)) x)
        + (β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α + 1) * Real.exp (-x)) * morseRaise α β φ x
          = E * morseRaise α β φ x := by
  have hU := hasDerivAt_exp_neg
  have h1 : ∀ x, HasDerivAt φ (deriv φ x) x := fun x => (hDiff x).hasDerivAt
  have h2 : ∀ x, HasDerivAt (deriv φ)
      ((β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α - 1) * Real.exp (-x) - E) * φ x) x := by
    intro x
    refine (hDiff' x).hasDerivAt.congr_deriv ?_
    linear_combination (-1 : ℝ) * hEq x
  have hV : ∀ x, HasDerivAt
      (fun y : ℝ => β ^ 2 * Real.exp (-y) ^ 2 - β * (2 * α - 1) * Real.exp (-y) - E)
      (-(2 * β ^ 2 * Real.exp (-x) ^ 2) + β * (2 * α - 1) * Real.exp (-x)) x := by
    intro x
    refine ((((hU x).fun_pow 2).const_mul (β ^ 2)).sub
      ((hU x).const_mul (β * (2 * α - 1)))).sub_const E |>.congr_deriv ?_
    ring
  have hW : ∀ x, HasDerivAt (fun y : ℝ => α - β * Real.exp (-y)) (β * Real.exp (-x)) x :=
    fun x => (((hU x).const_mul β).const_sub α).congr_deriv (by ring)
  have hψ : ∀ x, HasDerivAt (morseRaise α β φ)
      (-((β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α - 1) * Real.exp (-x) - E) * φ x)
        + β * Real.exp (-x) * φ x + (α - β * Real.exp (-x)) * deriv φ x) x := by
    intro x
    exact ((h2 x).fun_neg.add ((hW x).mul (h1 x))).congr_deriv (by ring)
  have hdψ : deriv (morseRaise α β φ) = fun x =>
      -((β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α - 1) * Real.exp (-x) - E) * φ x)
        + β * Real.exp (-x) * φ x + (α - β * Real.exp (-x)) * deriv φ x :=
    funext fun x => (hψ x).deriv
  have hD : ∀ x, HasDerivAt (deriv (morseRaise α β φ)) _ x := fun x => by
    rw [hdψ]
    exact (((hV x).mul (h1 x)).fun_neg.add (((hU x).const_mul β).mul (h1 x))).add
      ((hW x).mul (h2 x))
  refine ⟨fun x => (hψ x).differentiableAt, fun x => (hD x).differentiableAt, fun x => ?_⟩
  rw [(hD x).deriv]
  simp only [morseRaise]
  ring

private lemma level_spec (β : ℝ) : ∀ (n : ℕ) (α : ℝ),
    Differentiable ℝ (morseLevel β n α) ∧ Differentiable ℝ (deriv (morseLevel β n α)) ∧
      ∀ x, -(deriv (deriv (morseLevel β n α)) x)
        + (β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α + 1) * Real.exp (-x)) * morseLevel β n α x
          = -(α - n) ^ 2 * morseLevel β n α x
  | 0, α => by
    simp only [morseLevel]
    have hg : ∀ x, HasDerivAt (fun y : ℝ => -α * y - β * Real.exp (-y))
        (-α + β * Real.exp (-x)) x := fun x =>
      (((hasDerivAt_id' x).const_mul (-α)).sub
        ((hasDerivAt_exp_neg x).const_mul β)).congr_deriv (by ring)
    have hF : ∀ x, HasDerivAt (fun y : ℝ => Real.exp (-α * y - β * Real.exp (-y)))
        (Real.exp (-α * x - β * Real.exp (-x)) * (-α + β * Real.exp (-x))) x :=
      fun x => (hg x).exp
    have hdF : deriv (fun y : ℝ => Real.exp (-α * y - β * Real.exp (-y))) =
        fun y => Real.exp (-α * y - β * Real.exp (-y)) * (-α + β * Real.exp (-y)) :=
      funext fun y => (hF y).deriv
    have hF2 : ∀ x, HasDerivAt
        (fun y : ℝ => Real.exp (-α * y - β * Real.exp (-y)) * (-α + β * Real.exp (-y)))
        (Real.exp (-α * x - β * Real.exp (-x)) * (-α + β * Real.exp (-x))
            * (-α + β * Real.exp (-x))
          + Real.exp (-α * x - β * Real.exp (-x)) * (β * -Real.exp (-x))) x := fun x =>
      (hF x).mul (((hasDerivAt_exp_neg x).const_mul β).const_add (-α))
    refine ⟨fun x => (hF x).differentiableAt, ?_, fun x => ?_⟩
    · rw [hdF]
      exact fun x => (hF2 x).differentiableAt
    · rw [hdF, (hF2 x).deriv]
      simp only [Nat.cast_zero, sub_zero]
      ring
  | n + 1, α => by
    obtain ⟨hd1, hd2, heq⟩ := level_spec β n (α - 1)
    have hEq : ∀ x, -(deriv (deriv (morseLevel β n (α - 1))) x)
        + (β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α - 1) * Real.exp (-x))
          * morseLevel β n (α - 1) x
        = (-(α - 1 - n) ^ 2) * morseLevel β n (α - 1) x := by
      intro x
      linear_combination heq x
    obtain ⟨r1, r2, r3⟩ := morse_raise_intertwining α β _ _ hd1 hd2 hEq
    simp only [morseLevel]
    refine ⟨r1, r2, fun x => ?_⟩
    push_cast
    linear_combination r3 x

private lemma level_poly (β : ℝ) : ∀ (n : ℕ) (α : ℝ), ∃ p : Polynomial ℝ,
    ((n : ℝ) < α → p.eval 0 ≠ 0) ∧
      ∀ x, morseLevel β n α x
        = Real.exp (-(α - n) * x - β * Real.exp (-x)) * p.eval (Real.exp (-x))
  | 0, α => ⟨1, fun _ => by simp, fun x => by simp [morseLevel]⟩
  | n + 1, α => by
    obtain ⟨p, hp0, hp⟩ := level_poly β n (α - 1)
    refine ⟨Polynomial.C (2 * α - 1 - n) * p - Polynomial.C (2 * β) * Polynomial.X * p
      + Polynomial.X * Polynomial.derivative p, fun hlt => ?_, fun x => ?_⟩
    · have hn' : (n : ℝ) + 1 < α := by
        push_cast at hlt
        exact hlt
      have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have key : (2 * α - 1 - n) * p.eval 0 ≠ 0 :=
        mul_ne_zero (show (0 : ℝ) < 2 * α - 1 - n by linarith).ne' (hp0 (by linarith))
      intro hQ
      apply key
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at hQ
      linear_combination hQ
    · have hm : α - ((n + 1 : ℕ) : ℝ) = α - 1 - n := by
        push_cast
        ring
      rw [hm]
      have hfun : morseLevel β n (α - 1) = fun u =>
          Real.exp (-(α - 1 - n) * u - β * Real.exp (-u)) * p.eval (Real.exp (-u)) :=
        funext hp
      have hg : HasDerivAt (fun u : ℝ => -(α - 1 - n) * u - β * Real.exp (-u))
          (-(α - 1 - n) + β * Real.exp (-x)) x :=
        (((hasDerivAt_id' x).const_mul (-(α - 1 - n))).sub
          ((hasDerivAt_exp_neg x).const_mul β)).congr_deriv (by ring)
      have hd : HasDerivAt (morseLevel β n (α - 1))
          (Real.exp (-(α - 1 - n) * x - β * Real.exp (-x)) * (-(α - 1 - n) + β * Real.exp (-x))
              * p.eval (Real.exp (-x))
            + Real.exp (-(α - 1 - n) * x - β * Real.exp (-x))
              * ((Polynomial.derivative p).eval (Real.exp (-x)) * -Real.exp (-x))) x := by
        rw [hfun]
        exact hg.exp.mul ((p.hasDerivAt _).comp x (hasDerivAt_exp_neg x))
      simp only [morseLevel, morseRaise]
      rw [hd.deriv, hp x]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      ring

/-- A continuous real function with limit zero at both ends is bounded. -/
private lemma exists_abs_le_of_tendsto {G : ℝ → ℝ} (hG : Continuous G)
    (hTop : Tendsto G atTop (𝓝 0)) (hBot : Tendsto G atBot (𝓝 0)) :
    ∃ C : ℝ, ∀ x, |G x| ≤ C := by
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp
    (hTop.eventually_mem (Metric.closedBall_mem_nhds (0 : ℝ) one_pos))
  obtain ⟨a, ha⟩ := Filter.eventually_atBot.mp
    (hBot.eventually_mem (Metric.closedBall_mem_nhds (0 : ℝ) one_pos))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hG.continuousOn
  refine ⟨max M 1, fun x => ?_⟩
  rcases le_or_gt x a with hxa | hxa
  · have h := ha x hxa
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
    exact h.trans (le_max_right _ _)
  rcases le_or_gt b x with hxb | hxb
  · have h := hb x hxb
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
    exact h.trans (le_max_right _ _)
  · have h := hM x ⟨hxa.le, hxb.le⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)

/-- `exp(-a x - β e^{-x}) P(e^{-x})` tends to zero at both ends for `a, β > 0`. -/
private lemma tendsto_exp_poly {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (p : Polynomial ℝ) :
    Tendsto (fun x : ℝ => Real.exp (-a * x - β * Real.exp (-x)) * p.eval (Real.exp (-x)))
        atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ => Real.exp (-a * x - β * Real.exp (-x)) * p.eval (Real.exp (-x)))
        atBot (𝓝 0) := by
  constructor
  · have hqc : Continuous (fun y : ℝ => Real.exp (-β * y) * p.eval y) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul p.continuous
    have hq : Tendsto (fun x : ℝ => Real.exp (-β * Real.exp (-x)) * p.eval (Real.exp (-x)))
        atTop (𝓝 (Real.exp (-β * 0) * p.eval 0)) :=
      (hqc.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
    have he : Tendsto (fun x : ℝ => Real.exp (-a * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    have h := he.mul hq
    rw [zero_mul] at h
    refine Tendsto.congr (fun x => ?_) h
    show Real.exp (-a * x) * (Real.exp (-β * Real.exp (-x)) * p.eval (Real.exp (-x)))
      = Real.exp (-a * x - β * Real.exp (-x)) * p.eval (Real.exp (-x))
    rw [show -a * x - β * Real.exp (-x) = -a * x + -β * Real.exp (-x) by ring, Real.exp_add]
    ring
  · have hsum : Tendsto (fun y : ℝ => y ^ a * Real.exp (-β * y) * p.eval y) atTop (𝓝 0) := by
      have hlim : Tendsto (fun y : ℝ => ∑ i ∈ Finset.range (p.natDegree + 1),
          p.coeff i * (y ^ (a + i) * Real.exp (-β * y))) atTop
          (𝓝 (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * 0)) :=
        tendsto_finsetSum _ fun i _ =>
          (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a + i) β hβ).const_mul (p.coeff i)
      simp only [mul_zero, Finset.sum_const_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with y hy
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.rpow_add hy, Real.rpow_natCast]
      ring
    have hu : Tendsto (fun x : ℝ => Real.exp (-x)) atBot atTop :=
      Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
    refine Tendsto.congr (fun x => ?_) (hsum.comp hu)
    show Real.exp (-x) ^ a * Real.exp (-β * Real.exp (-x)) * p.eval (Real.exp (-x)) = _
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
      show -a * x - β * Real.exp (-x) = -x * a + -β * Real.exp (-x) by ring, Real.exp_add]

private lemma level_bound {β α : ℝ} {n : ℕ} (hβ : 0 < β) (hn : (n : ℝ) < α) :
    ∃ C : ℝ, ∀ x, |morseLevel β n α x| ≤ C * (Real.cosh ((α - n) / 2 * x))⁻¹ := by
  obtain ⟨p, -, hp⟩ := level_poly β n α
  obtain ⟨t1, b1⟩ := tendsto_exp_poly (a := (α - n) / 2) (by linarith) hβ p
  obtain ⟨t2, b2⟩ := tendsto_exp_poly (a := 3 * (α - n) / 2) (by linarith) hβ p
  have hGeq : ∀ x, 1 / 2 * (Real.exp (-((α - n) / 2) * x - β * Real.exp (-x))
        * p.eval (Real.exp (-x))
      + Real.exp (-(3 * (α - n) / 2) * x - β * Real.exp (-x)) * p.eval (Real.exp (-x)))
      = morseLevel β n α x * Real.cosh ((α - n) / 2 * x) := by
    intro x
    have e1 : Real.exp (-((α - n) / 2) * x - β * Real.exp (-x))
        = Real.exp (-(α - n) * x - β * Real.exp (-x)) * Real.exp ((α - n) / 2 * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (-(3 * (α - n) / 2) * x - β * Real.exp (-x))
        = Real.exp (-(α - n) * x - β * Real.exp (-x)) * Real.exp (-((α - n) / 2 * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hp x, Real.cosh_eq, e1, e2]
    ring
  have hTop := (t1.add t2).const_mul (1 / 2 : ℝ)
  have hBot := (b1.add b2).const_mul (1 / 2 : ℝ)
  rw [add_zero, mul_zero] at hTop hBot
  have hcont : Continuous (fun x => morseLevel β n α x * Real.cosh ((α - n) / 2 * x)) :=
    (level_spec β n α).1.continuous.mul
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
  obtain ⟨C, hC⟩ :=
    exists_abs_le_of_tendsto hcont (Tendsto.congr hGeq hTop) (Tendsto.congr hGeq hBot)
  refine ⟨C, fun x => ?_⟩
  have hc : 0 < Real.cosh ((α - n) / 2 * x) := Real.cosh_pos _
  have hφ : morseLevel β n α x = morseLevel β n α x * Real.cosh ((α - n) / 2 * x)
      * (Real.cosh ((α - n) / 2 * x))⁻¹ := by
    rw [mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
  rw [hφ, abs_mul, abs_of_pos (inv_pos.mpr hc)]
  exact mul_le_mul_of_nonneg_right (hC x) (inv_pos.mpr hc).le

/-- Every level is differentiable with differentiable derivative. -/
theorem morse_level_differentiable (β α : ℝ) (n : ℕ) :
    Differentiable ℝ (morseLevel β n α) ∧ Differentiable ℝ (deriv (morseLevel β n α)) :=
  ⟨(level_spec β n α).1, (level_spec β n α).2.1⟩

/-- Ladder equation: level `n` at `α` solves
`-ψ'' + (β² e^{-2x} - β(2α + 1) e^{-x}) ψ = -(α - n)² ψ` at every point. -/
theorem morse_level_eigen (β α : ℝ) (n : ℕ) (x : ℝ) :
    -(deriv (deriv (morseLevel β n α)) x)
      + (β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α + 1) * Real.exp (-x)) * morseLevel β n α x
        = -(α - n) ^ 2 * morseLevel β n α x :=
  (level_spec β n α).2.2 x

/-- Morse eigenvalue equation: level `n` of depth `λ` solves
`-ψ'' + λ²(1 - e^{-x})² ψ = (λ² - (λ - 1/2 - n)²) ψ` at every point. -/
theorem morse_bound_state_eigen (depth : ℝ) (n : ℕ) (x : ℝ) :
    -(deriv (deriv (morseLevel depth n (depth - 1 / 2))) x)
      + depth ^ 2 * (1 - Real.exp (-x)) ^ 2 * morseLevel depth n (depth - 1 / 2) x
        = (depth ^ 2 - (depth - 1 / 2 - n) ^ 2) * morseLevel depth n (depth - 1 / 2) x := by
  have h := morse_level_eigen depth (depth - 1 / 2) n x
  linear_combination h

/-- Each bound level `n < λ - 1/2` lies strictly below the dissociation limit `λ²`. -/
theorem morse_bound_state_energy_lt {depth : ℝ} {n : ℕ} (hBound : (n : ℝ) < depth - 1 / 2) :
    depth ^ 2 - (depth - 1 / 2 - n) ^ 2 < depth ^ 2 := by
  have hSq : 0 < (depth - 1 / 2 - n) ^ 2 := pow_pos (by linarith) 2
  linarith

/-- Each bound level `n < λ - 1/2` is not identically zero. -/
theorem morse_bound_state_ne_zero {depth : ℝ} {n : ℕ} (hBound : (n : ℝ) < depth - 1 / 2) :
    ∃ x, morseLevel depth n (depth - 1 / 2) x ≠ 0 := by
  obtain ⟨p, hp0, hp⟩ := level_poly depth n (depth - 1 / 2)
  have hpne : p ≠ 0 := fun h => hp0 hBound (by simp [h])
  have hinj : Function.Injective (fun x : ℝ => Real.exp (-x)) :=
    fun x y hxy => neg_injective (Real.exp_injective hxy)
  have hfin : ((fun x : ℝ => Real.exp (-x)) ⁻¹' {y | p.IsRoot y}).Finite :=
    (Polynomial.finite_setOfPred_isRoot hpne).preimage hinj.injOn
  by_contra hall
  simp only [not_exists, not_not] at hall
  have huniv : (Set.univ : Set ℝ) = (fun x : ℝ => Real.exp (-x)) ⁻¹' {y | p.IsRoot y} := by
    ext x
    simp only [Set.mem_univ, Set.mem_preimage, Set.mem_ofPred_eq, true_iff]
    have h := hall x
    rw [hp x] at h
    exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'
  exact Set.infinite_univ (huniv ▸ hfin)

/-- Envelope: each bound level `n < λ - 1/2` is bounded by a constant times
`sech((λ - 1/2 - n) x / 2)`. -/
theorem morse_bound_state_bound {depth : ℝ} {n : ℕ} (hBound : (n : ℝ) < depth - 1 / 2) :
    ∃ C : ℝ, ∀ x, |morseLevel depth n (depth - 1 / 2) x|
      ≤ C * (Real.cosh ((depth - 1 / 2 - n) / 2 * x))⁻¹ := by
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact level_bound (by linarith) hBound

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

/-- Each bound level `n < λ - 1/2` decays at both spatial infinities. -/
theorem morse_bound_state_decay {depth : ℝ} {n : ℕ} (hBound : (n : ℝ) < depth - 1 / 2) :
    Tendsto (morseLevel depth n (depth - 1 / 2)) atTop (𝓝 0) ∧
      Tendsto (morseLevel depth n (depth - 1 / 2)) atBot (𝓝 0) := by
  obtain ⟨C, hC⟩ := morse_bound_state_bound hBound
  obtain ⟨hTop, hBot⟩ := tendsto_sech (κ := (depth - 1 / 2 - n) / 2) (by linarith)
  have key : ∀ l : Filter ℝ,
      Tendsto (fun t : ℝ => (Real.cosh ((depth - 1 / 2 - n) / 2 * t))⁻¹) l (𝓝 0) →
      Tendsto (morseLevel depth n (depth - 1 / 2)) l (𝓝 0) := by
    intro l hl
    have h := hl.const_mul C
    rw [mul_zero] at h
    exact squeeze_zero_norm (fun x => by rw [Real.norm_eq_abs]; exact hC x) h
  exact ⟨key _ hTop, key _ hBot⟩

/-- Each bound level `n < λ - 1/2` is square integrable on the line. -/
theorem morse_bound_state_memLp {depth : ℝ} {n : ℕ} (hBound : (n : ℝ) < depth - 1 / 2) :
    MeasureTheory.MemLp (morseLevel depth n (depth - 1 / 2)) 2 MeasureTheory.volume := by
  obtain ⟨C, hC⟩ := morse_bound_state_bound hBound
  have hκ : (0 : ℝ) < (depth - 1 / 2 - n) / 2 := by linarith
  have hcont : Continuous (morseLevel depth n (depth - 1 / 2)) :=
    (level_spec depth n (depth - 1 / 2)).1.continuous
  rw [MeasureTheory.memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  refine ((integrable_inv_one_add_sq.comp_mul_left' hκ.ne').const_mul (C ^ 2)).mono'
    (hcont.pow 2).aestronglyMeasurable (MeasureTheory.ae_of_all _ fun x => ?_)
  have hsinh : ((depth - 1 / 2 - n) / 2 * x) ^ 2
      ≤ Real.sinh ((depth - 1 / 2 - n) / 2 * x) ^ 2 := by
    rw [sq_le_sq, Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  have hsech : (Real.cosh ((depth - 1 / 2 - n) / 2 * x))⁻¹ ^ 2
      ≤ (1 + ((depth - 1 / 2 - n) / 2 * x) ^ 2)⁻¹ := by
    rw [inv_pow]
    apply inv_anti₀ (by positivity)
    rw [Real.cosh_sq']
    linarith
  calc ‖morseLevel depth n (depth - 1 / 2) x ^ 2‖
        = |morseLevel depth n (depth - 1 / 2) x| ^ 2 := by
        rw [Real.norm_eq_abs, abs_pow]
    _ ≤ (C * (Real.cosh ((depth - 1 / 2 - n) / 2 * x))⁻¹) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
    _ = C ^ 2 * (Real.cosh ((depth - 1 / 2 - n) / 2 * x))⁻¹ ^ 2 := by ring
    _ ≤ C ^ 2 * (1 + ((depth - 1 / 2 - n) / 2 * x) ^ 2)⁻¹ := by gcongr

end Coelestis.VibrationRotation
