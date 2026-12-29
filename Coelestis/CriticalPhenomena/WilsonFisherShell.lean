import Coelestis.CriticalPhenomena.WilsonFisher
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CP-16 · Wilson–Fisher fixed point from the one-loop momentum-shell computation

Single real scalar with bare potential `r φ²/2 + u φ⁴/24` in formal dimension `d`, momenta
measured in units of the cutoff. Integrating out the shell `e^{-l} ≤ |p| ≤ 1` at one loop and for
a constant background field `φ` adds the effective potential

  `V_l(φ) = (K/2) ∫_{e^{-l}}^{1} p^{d-1} log(p² + r + u φ²/2) dp`

(`shellPotential`; `K` is the angular factor `S_d/(2π)^d`). The new couplings are read off from the
second and fourth `φ`-derivatives at `φ = 0` and rescaled by `e^{2l}` and `e^{(4-d)l}`
(`shellMassStep`, `shellQuarticStep`). The flow is the `l`-derivative at `l = 0` (`oneLoopFlow`).
This is the standard one-loop Wilsonian recursion (Wilson and Fisher 1972; the constant-background
reading follows the review literature, e.g. Täuber §2.6).

* **Flow (derived).** For `r > -1` the shell steps are differentiable at `l = 0` and
  `oneLoopFlow d K (r, u) = (2r + K u / (2(1+r)), (4-d) u - 3 K u² / (2(1+r)²))`. The proof
  differentiates the parametric shell integral four times under the integral sign (`φ`-derivatives
  of `log(p² + r + uφ²/2)` at `φ = 0` are `u/(p²+r)` and `-3u²/(p²+r)²`) and then applies the
  fundamental theorem of calculus at the moving lower limit `e^{-l}`.
* **Wilson–Fisher fixed point (derived).** For `d = 4 - ε`, `0 < ε ≤ 1` and `K > 0`, the only
  zero with `r > -1` and `u ≠ 0` is `r* = -ε/(6+ε)`, `K u* = 24ε/(6+ε)²`. The flow is Fréchet
  differentiable there; its linearization has an irrelevant eigenvalue `y_u < 0` and a thermal
  eigenvalue `y_t` with `|y_t - (2 - ε/3)| ≤ ε²/3` and `|1/y_t - (1/2 + ε/12)| ≤ ε²/5`.

This removes the supplied loop coefficient `3` and the assumed thermal eigenvalue `y_t = 2 - g`
of CP-16.1/.2: both now follow from the shell integral. Not covered: deriving the shell effective
potential from the Gaussian integral over the shell modes of the `φ⁴` action, the anomalous
dimension (`η = 0` at this order; the constant-background approximation has no wave-function
renormalization), and error control for the full field theory.

Catalogue: CP-16.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Coelestis.CriticalPhenomena

/-- One-loop effective potential of the momentum shell `e^{-l} ≤ p ≤ 1` at constant field `φ`.
`K` is the angular factor; the bare potential is `r φ²/2 + u φ⁴/24`. -/
noncomputable def shellPotential (d K r u l φ : ℝ) : ℝ :=
  K / 2 * ∫ p in Real.exp (-l)..1, p ^ (d - 1) * Real.log (p ^ 2 + r + u * φ ^ 2 / 2)

/-- Rescaled mass after integrating out the shell of logarithmic width `l`. -/
noncomputable def shellMassStep (d K r u l : ℝ) : ℝ :=
  Real.exp (2 * l) * (r + iteratedDeriv 2 (shellPotential d K r u l) 0)

/-- Rescaled quartic coupling after integrating out the shell of logarithmic width `l`. -/
noncomputable def shellQuarticStep (d K r u l : ℝ) : ℝ :=
  Real.exp ((4 - d) * l) * (u + iteratedDeriv 4 (shellPotential d K r u l) 0)

/-- The one-loop Wilsonian flow: the `l`-derivatives at `l = 0` of the shell steps. -/
noncomputable def oneLoopFlow (d K : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (deriv (shellMassStep d K x.1 x.2) 0, deriv (shellQuarticStep d K x.1 x.2) 0)

/-! ### Differentiation under the shell integral -/

/-- Differentiation under an interval integral, for an integrand that is jointly continuous with
its parameter derivative on an open parameter set times the interval. -/
private theorem shell_hasDerivAt_integral {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} {F F' : ℝ → ℝ → ℝ}
    (hF : ∀ φ ∈ U, ∀ p ∈ [[a, b]], HasDerivAt (fun φ => F φ p) (F' φ p) φ)
    (hFc : ContinuousOn (Function.uncurry F) (U ×ˢ [[a, b]]))
    (hF'c : ContinuousOn (Function.uncurry F') (U ×ˢ [[a, b]]))
    {φ₀ : ℝ} (h₀ : φ₀ ∈ U) :
    HasDerivAt (fun φ => ∫ p in a..b, F φ p) (∫ p in a..b, F' φ₀ p) φ₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU φ₀ h₀
  have hcb : Metric.closedBall φ₀ (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hK : IsCompact (Metric.closedBall φ₀ (ε / 2) ×ˢ [[a, b]]) :=
    (isCompact_closedBall _ _).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF'c.mono (prod_mono hcb le_rfl))
  have hs : Metric.ball φ₀ (ε / 2) ∈ 𝓝 φ₀ := Metric.ball_mem_nhds _ (by linarith)
  have hslice : ∀ φ ∈ U, ContinuousOn (F φ) [[a, b]] := fun φ hφ =>
    hFc.comp (continuousOn_const.prodMk continuousOn_id) (fun p hp => ⟨hφ, hp⟩)
  have hslice' : ∀ φ ∈ U, ContinuousOn (F' φ) [[a, b]] := fun φ hφ =>
    hF'c.comp (continuousOn_const.prodMk continuousOn_id) (fun p hp => ⟨hφ, hp⟩)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => M) hs ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hU.mem_nhds h₀] with φ hφ
    exact ((hslice φ hφ).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact (hslice φ₀ h₀).intervalIntegrable
  · exact ((hslice' φ₀ h₀).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun p hp φ hφ =>
      hM (φ, p) ⟨Metric.ball_subset_closedBall hφ, uIoc_subset_uIcc hp⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun p hp φ hφ =>
      hF φ (hcb (Metric.ball_subset_closedBall hφ)) p (uIoc_subset_uIcc hp)

section Shell

variable (d K r u : ℝ)

/-- `φ`-derivatives of the shell integrand `(K/2) p^{d-1} log q`, `q = p² + r + uφ²/2`. -/
private noncomputable def shellIntegrand : ℕ → ℝ → ℝ → ℝ
  | 0, φ, p => K / 2 * p ^ (d - 1) * Real.log (p ^ 2 + r + u * φ ^ 2 / 2)
  | 1, φ, p => K / 2 * p ^ (d - 1) * (u * φ / (p ^ 2 + r + u * φ ^ 2 / 2))
  | 2, φ, p => K / 2 * p ^ (d - 1) *
      (u / (p ^ 2 + r + u * φ ^ 2 / 2) - u ^ 2 * φ ^ 2 / (p ^ 2 + r + u * φ ^ 2 / 2) ^ 2)
  | 3, φ, p => K / 2 * p ^ (d - 1) *
      (-3 * u ^ 2 * φ / (p ^ 2 + r + u * φ ^ 2 / 2) ^ 2 +
        2 * u ^ 3 * φ ^ 3 / (p ^ 2 + r + u * φ ^ 2 / 2) ^ 3)
  | _, φ, p => K / 2 * p ^ (d - 1) *
      (-3 * u ^ 2 / (p ^ 2 + r + u * φ ^ 2 / 2) ^ 2 +
        12 * u ^ 3 * φ ^ 2 / (p ^ 2 + r + u * φ ^ 2 / 2) ^ 3 -
        6 * u ^ 4 * φ ^ 4 / (p ^ 2 + r + u * φ ^ 2 / 2) ^ 4)

variable {d K r u}

/-- The derivative of the field-dependent shell mass `q = p² + r + uφ²/2`. -/
private theorem shell_hasDerivAt_q (p φ : ℝ) :
    HasDerivAt (fun φ => p ^ 2 + r + u * φ ^ 2 / 2) (u * φ) φ := by
  refine ((((hasDerivAt_pow 2 φ).const_mul u).div_const 2).const_add (p ^ 2 + r)).congr_deriv ?_
  norm_num
  ring

private theorem shell_hasDerivAt_qpow (p φ : ℝ) (n : ℕ) :
    HasDerivAt (fun φ => (p ^ 2 + r + u * φ ^ 2 / 2) ^ n)
      (n * (p ^ 2 + r + u * φ ^ 2 / 2) ^ (n - 1) * (u * φ)) φ :=
  (hasDerivAt_pow n _).comp φ (shell_hasDerivAt_q p φ)

/-- Each shell integrand has the next one as its `φ`-derivative wherever `q ≠ 0`. -/
private theorem shellIntegrand_hasDerivAt (k : ℕ) (hk : k < 4) (p φ : ℝ)
    (hq : p ^ 2 + r + u * φ ^ 2 / 2 ≠ 0) :
    HasDerivAt (fun φ => shellIntegrand d K r u k φ p) (shellIntegrand d K r u (k + 1) φ p) φ := by
  have hQ := shell_hasDerivAt_q (r := r) (u := u) p φ
  have hQ2 := shell_hasDerivAt_qpow (r := r) (u := u) p φ 2
  have hQ3 := shell_hasDerivAt_qpow (r := r) (u := u) p φ 3
  have hq2 : (p ^ 2 + r + u * φ ^ 2 / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hq3 : (p ^ 2 + r + u * φ ^ 2 / 2) ^ 3 ≠ 0 := pow_ne_zero 3 hq
  have hφ1 : HasDerivAt (fun φ : ℝ => φ) 1 φ := hasDerivAt_id' φ
  have hφ2 := hasDerivAt_pow 2 φ
  have hφ3 := hasDerivAt_pow 3 φ
  have hc : ∀ c : ℝ, HasDerivAt (fun _ : ℝ => c) 0 φ := fun c => hasDerivAt_const φ c
  interval_cases k
  · exact (hQ.log hq).const_mul (K / 2 * p ^ (d - 1))
  · refine (((hφ1.const_mul u).fun_div hQ hq).const_mul (K / 2 * p ^ (d - 1))).congr_deriv ?_
    simp only [shellIntegrand]
    congr 1
    field_simp
  · refine ((((hc u).fun_div hQ hq).sub ((hφ2.const_mul (u ^ 2)).fun_div hQ2 hq2)).const_mul
      (K / 2 * p ^ (d - 1))).congr_deriv ?_
    simp only [shellIntegrand]
    congr 1
    norm_num
    field_simp
    ring
  · refine ((((hφ1.const_mul (-3 * u ^ 2)).fun_div hQ2 hq2).add
      ((hφ3.const_mul (2 * u ^ 3)).fun_div hQ3 hq3)).const_mul
        (K / 2 * p ^ (d - 1))).congr_deriv ?_
    simp only [shellIntegrand]
    congr 1
    norm_num
    field_simp
    ring

/-- The shell integrands are jointly continuous where `p > 0` and `q ≠ 0`. -/
private theorem shellIntegrand_continuousOn (k : ℕ) {S : Set (ℝ × ℝ)}
    (hS : ∀ x ∈ S, 0 < x.2 ∧ x.2 ^ 2 + r + u * x.1 ^ 2 / 2 ≠ 0) :
    ContinuousOn (Function.uncurry (shellIntegrand d K r u k)) S := by
  refine fun x hx => ContinuousAt.continuousWithinAt ?_
  obtain ⟨hp, hq⟩ := hS x hx
  have hp' : x.2 ≠ 0 ∨ 0 ≤ d - 1 := Or.inl hp.ne'
  have hw : ContinuousAt (fun y : ℝ × ℝ => K / 2 * y.2 ^ (d - 1)) x :=
    continuousAt_const.mul ((continuous_snd.continuousAt).rpow_const hp')
  have hQ : ContinuousAt (fun y : ℝ × ℝ => y.2 ^ 2 + r + u * y.1 ^ 2 / 2) x := by fun_prop
  change ContinuousAt (fun y : ℝ × ℝ => shellIntegrand d K r u k y.1 y.2) x
  match k with
  | 0 => exact hw.mul (hQ.log hq)
  | 1 => exact hw.mul ((continuousAt_const.mul continuous_fst.continuousAt).div hQ hq)
  | 2 =>
    exact hw.mul ((continuousAt_const.div hQ hq).sub
      ((continuousAt_const.mul (continuous_fst.continuousAt.pow 2)).div (hQ.pow 2)
        (pow_ne_zero 2 hq)))
  | 3 =>
    exact hw.mul (((continuousAt_const.mul continuous_fst.continuousAt).div (hQ.pow 2)
        (pow_ne_zero 2 hq)).add
      ((continuousAt_const.mul (continuous_fst.continuousAt.pow 3)).div (hQ.pow 3)
        (pow_ne_zero 3 hq)))
  | k + 4 =>
    exact hw.mul (((continuousAt_const.div (hQ.pow 2) (pow_ne_zero 2 hq)).add
      ((continuousAt_const.mul (continuous_fst.continuousAt.pow 2)).div (hQ.pow 3)
        (pow_ne_zero 3 hq))).sub
      ((continuousAt_const.mul (continuous_fst.continuousAt.pow 4)).div (hQ.pow 4)
        (pow_ne_zero 4 hq)))

/-- **Field derivatives of the shell potential.** If on the shell `p > 0` and `p² + r ≥ c₀ > 0`,
the second and fourth `φ`-derivatives at `φ = 0` of `(K/2) ∫_a^1 p^{d-1} log(p² + r + uφ²/2) dp`
are `(K/2) ∫ p^{d-1} u/(p²+r)` and `(K/2) ∫ p^{d-1} (-3u²/(p²+r)²)`. -/
theorem shell_iteratedDeriv (a c₀ : ℝ) (hc₀ : 0 < c₀)
    (hp : ∀ p ∈ [[a, 1]], 0 < p ∧ c₀ ≤ p ^ 2 + r) :
    iteratedDeriv 2 (fun φ => K / 2 *
        ∫ p in a..1, p ^ (d - 1) * Real.log (p ^ 2 + r + u * φ ^ 2 / 2)) 0 =
      ∫ p in a..1, K / 2 * p ^ (d - 1) * (u / (p ^ 2 + r)) ∧
    iteratedDeriv 4 (fun φ => K / 2 *
        ∫ p in a..1, p ^ (d - 1) * Real.log (p ^ 2 + r + u * φ ^ 2 / 2)) 0 =
      ∫ p in a..1, K / 2 * p ^ (d - 1) * (-3 * u ^ 2 / (p ^ 2 + r) ^ 2) := by
  let U : Set ℝ := {φ | |u| * φ ^ 2 < c₀}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have h0U : (0 : ℝ) ∈ U := by simp [U, hc₀]
  have hq : ∀ φ ∈ U, ∀ p ∈ [[a, 1]], 0 < p ^ 2 + r + u * φ ^ 2 / 2 := by
    intro φ hφ p hpI
    have h1 := (hp p hpI).2
    have h2 : -(|u| * φ ^ 2) ≤ u * φ ^ 2 := by
      have := neg_abs_le u
      nlinarith [sq_nonneg φ]
    have h3 : |u| * φ ^ 2 < c₀ := hφ
    linarith
  have hS : ∀ x ∈ U ×ˢ [[a, 1]], 0 < x.2 ∧ x.2 ^ 2 + r + u * x.1 ^ 2 / 2 ≠ 0 :=
    fun x hx => ⟨(hp x.2 hx.2).1, (hq x.1 hx.1 x.2 hx.2).ne'⟩
  let G : ℕ → ℝ → ℝ := fun k φ => ∫ p in a..1, shellIntegrand d K r u k φ p
  have hD : ∀ k < 4, ∀ φ ∈ U, HasDerivAt (G k) (G (k + 1) φ) φ := fun k hk φ hφ =>
    shell_hasDerivAt_integral hU
      (fun φ' hφ' p hpI => shellIntegrand_hasDerivAt k hk p φ' (hq φ' hφ' p hpI).ne')
      (shellIntegrand_continuousOn k hS) (shellIntegrand_continuousOn (k + 1) hS) hφ
  have hG0 : (fun φ => K / 2 *
      ∫ p in a..1, p ^ (d - 1) * Real.log (p ^ 2 + r + u * φ ^ 2 / 2)) = G 0 := by
    funext φ
    simp only [G, shellIntegrand, ← intervalIntegral.integral_const_mul, mul_assoc]
  -- iterate: the `j`-th derivative agrees with `G j` on `U`
  have hIter : ∀ j ≤ 4, ∀ φ ∈ U, (deriv^[j] (G 0)) φ = G j φ := by
    intro j
    induction j with
    | zero => intro _ φ _; rfl
    | succ j ih =>
      intro hj φ hφ
      have hEq : (deriv^[j] (G 0)) =ᶠ[𝓝 φ] G j :=
        eventually_of_mem (hU.mem_nhds hφ) (ih (by omega))
      rw [Function.iterate_succ_apply', hEq.deriv_eq]
      exact (hD j (by omega) φ hφ).deriv
  refine ⟨?_, ?_⟩
  · rw [hG0, iteratedDeriv_eq_iterate, hIter 2 (by norm_num) 0 h0U]
    simp only [G, shellIntegrand]
    congr 1
    funext p
    ring
  · rw [hG0, iteratedDeriv_eq_iterate, hIter 4 (by norm_num) 0 h0U]
    simp only [G, shellIntegrand]
    congr 1
    funext p
    ring

/-- The moving lower limit: `l ↦ ∫_{e^{-l}}^1 g` has derivative `g 1` at `l = 0` when `g` is
continuous near `1`. -/
private theorem shell_hasDerivAt_lowerLimit (g : ℝ → ℝ) {V : Set ℝ} (hV : IsOpen V) (h1 : (1 : ℝ) ∈ V)
    (hg : ContinuousOn g V) :
    HasDerivAt (fun l => ∫ p in Real.exp (-l)..1, g p) (g 1) 0 := by
  have hFTC := intervalIntegral.integral_hasDerivAt_left (f := g) (a := 1) (b := 1)
    IntervalIntegrable.refl (hg.stronglyMeasurableAtFilter hV 1 h1)
    (hg.continuousAt (hV.mem_nhds h1))
  have hexp : HasDerivAt (fun l : ℝ => Real.exp (-l)) (Real.exp (-0) * (-1)) 0 :=
    (hasDerivAt_neg 0).exp
  have h := HasDerivAt.comp_of_eq 0 hFTC hexp (by simp)
  exact h.congr_deriv (by simp)

/-- Near `l = 0` the shell lies where `p > 0` and `p² + r ≥ (1+r)/2`. -/
private theorem shell_bounds (hr : -1 < r) {l : ℝ} (hl : |l| < (1 + r) / 4) :
    ∀ p ∈ [[Real.exp (-l), 1]], 0 < p ∧ (1 + r) / 2 ≤ p ^ 2 + r := by
  intro p hpI
  have hexp : 1 - 2 * |l| ≤ Real.exp (-l) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    have := Real.add_one_le_exp ((2 : ℕ) * -l)
    have hl' : l ≤ |l| := le_abs_self l
    push_cast at this ⊢
    linarith
  rcases Set.mem_uIcc.mp hpI with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp : 0 < p := (Real.exp_pos _).trans_le h1
    refine ⟨hp, ?_⟩
    have : Real.exp (-l) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h1 2
    linarith
  · refine ⟨one_pos.trans_le h1, ?_⟩
    have : (1 : ℝ) ≤ p ^ 2 := one_le_pow₀ h1
    linarith

/-- On the shell near `l = 0`, the second and fourth field derivatives of the shell potential are
the integrals of `(K/2) p^{d-1} u/(p²+r)` and `(K/2) p^{d-1} (-3u²/(p²+r)²)`. -/
theorem shellPotential_iteratedDeriv (hr : -1 < r) {l : ℝ} (hl : |l| < (1 + r) / 4) :
    iteratedDeriv 2 (shellPotential d K r u l) 0 =
      ∫ p in Real.exp (-l)..1, K / 2 * p ^ (d - 1) * (u / (p ^ 2 + r)) ∧
    iteratedDeriv 4 (shellPotential d K r u l) 0 =
      ∫ p in Real.exp (-l)..1, K / 2 * p ^ (d - 1) * (-3 * u ^ 2 / (p ^ 2 + r) ^ 2) :=
  shell_iteratedDeriv (Real.exp (-l)) ((1 + r) / 2) (by linarith) (shell_bounds hr hl)

/-- The shell integrands at `φ = 0` are continuous near `p = 1`. -/
private theorem shell_profile_continuousOn (c : ℝ) (k : ℕ) :
    ContinuousOn (fun p : ℝ => K / 2 * p ^ (d - 1) * (c / (p ^ 2 + r) ^ k))
      {p | 0 < p ∧ 0 < p ^ 2 + r} := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have hp' : p ≠ 0 ∨ 0 ≤ d - 1 := Or.inl hp.1.ne'
  exact (continuousAt_const.mul (continuousAt_id.rpow_const hp')).mul
    (continuousAt_const.div ((by fun_prop : ContinuousAt (fun p : ℝ => p ^ 2 + r) p).pow k)
      (pow_ne_zero k hp.2.ne'))

private theorem shell_profile_open : IsOpen {p : ℝ | 0 < p ∧ 0 < p ^ 2 + r} :=
  show IsOpen ({p : ℝ | 0 < p} ∩ {p | 0 < p ^ 2 + r}) from (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt continuous_const (by fun_prop : Continuous fun p : ℝ => p ^ 2 + r))

private theorem shell_profile_one (hr : -1 < r) : (1 : ℝ) ∈ {p : ℝ | 0 < p ∧ 0 < p ^ 2 + r} :=
  ⟨one_pos, by linarith⟩

/-- **One-loop shell flow (derived).** For `r > -1` both shell steps are differentiable at
`l = 0` and the flow is `(2r + K u/(2(1+r)), (4-d) u - 3 K u²/(2(1+r)²))`. -/
theorem oneLoopFlow_eq (d K r u : ℝ) (hr : -1 < r) :
    DifferentiableAt ℝ (shellMassStep d K r u) 0 ∧
    DifferentiableAt ℝ (shellQuarticStep d K r u) 0 ∧
    oneLoopFlow d K (r, u) =
      (2 * r + K * u / (2 * (1 + r)),
       (4 - d) * u - 3 * K * u ^ 2 / (2 * (1 + r) ^ 2)) := by
  have hδ : (0 : ℝ) < (1 + r) / 4 := by linarith
  have hnhds : {l : ℝ | |l| < (1 + r) / 4} ∈ 𝓝 (0 : ℝ) := by
    have : Metric.ball (0 : ℝ) ((1 + r) / 4) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ
    filter_upwards [this] with l hl
    simpa [Real.dist_eq] using hl
  have h1r : (1 : ℝ) + r ≠ 0 := by linarith
  -- second derivative profile
  let g2 : ℝ → ℝ := fun p => K / 2 * p ^ (d - 1) * (u / (p ^ 2 + r) ^ 1)
  let g4 : ℝ → ℝ := fun p => K / 2 * p ^ (d - 1) * (-3 * u ^ 2 / (p ^ 2 + r) ^ 2)
  have hV2 : HasDerivAt (fun l => ∫ p in Real.exp (-l)..1, g2 p) (g2 1) 0 :=
    shell_hasDerivAt_lowerLimit g2 shell_profile_open (shell_profile_one hr)
      (shell_profile_continuousOn u 1)
  have hV4 : HasDerivAt (fun l => ∫ p in Real.exp (-l)..1, g4 p) (g4 1) 0 :=
    shell_hasDerivAt_lowerLimit g4 shell_profile_open (shell_profile_one hr)
      (shell_profile_continuousOn (-3 * u ^ 2) 2)
  have hEq2 : (fun l => iteratedDeriv 2 (shellPotential d K r u l) 0) =ᶠ[𝓝 0]
      fun l => ∫ p in Real.exp (-l)..1, g2 p := by
    filter_upwards [hnhds] with l hl
    rw [(shellPotential_iteratedDeriv hr hl).1]
    simp only [g2, pow_one]
  have hEq4 : (fun l => iteratedDeriv 4 (shellPotential d K r u l) 0) =ᶠ[𝓝 0]
      fun l => ∫ p in Real.exp (-l)..1, g4 p := by
    filter_upwards [hnhds] with l hl
    exact (shellPotential_iteratedDeriv hr hl).2
  have hZero : ∀ g : ℝ → ℝ, (∫ p in Real.exp (-0)..1, g p) = 0 := fun g => by simp
  have hMass : HasDerivAt (shellMassStep d K r u)
      (2 * r + K * u / (2 * (1 + r))) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul 2).exp).mul (hV2.const_add r)
    have hc : (fun l => Real.exp (2 * l) * (r + ∫ p in Real.exp (-l)..1, g2 p)) =ᶠ[𝓝 0]
        shellMassStep d K r u := by
      filter_upwards [hEq2] with l hl
      simp only [shellMassStep, hl]
    refine (h.congr_of_eventuallyEq hc.symm).congr_deriv ?_
    simp only [id, mul_zero, Real.exp_zero, hZero, g2]
    simp
    field_simp
  have hQuart : HasDerivAt (shellQuarticStep d K r u)
      ((4 - d) * u - 3 * K * u ^ 2 / (2 * (1 + r) ^ 2)) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul (4 - d)).exp).mul (hV4.const_add u)
    have hc : (fun l => Real.exp ((4 - d) * l) * (u + ∫ p in Real.exp (-l)..1, g4 p)) =ᶠ[𝓝 0]
        shellQuarticStep d K r u := by
      filter_upwards [hEq4] with l hl
      simp only [shellQuarticStep, hl]
    refine (h.congr_of_eventuallyEq hc.symm).congr_deriv ?_
    simp only [id, mul_zero, Real.exp_zero, hZero, g4]
    simp
    field_simp
    ring
  refine ⟨hMass.differentiableAt, hQuart.differentiableAt, ?_⟩
  simp only [oneLoopFlow, hMass.deriv, hQuart.deriv]

end Shell

/-! ### The Wilson–Fisher fixed point of the shell flow -/

/-- The derivative of the closed-form one-loop flow. -/
theorem oneLoopClosed_hasFDerivAt (d K : ℝ) (x : ℝ × ℝ) (hx : 1 + x.1 ≠ 0) :
    HasFDerivAt (fun y : ℝ × ℝ => (2 * y.1 + K * y.2 / (2 * (1 + y.1)),
        (4 - d) * y.2 - 3 * K * y.2 ^ 2 / (2 * (1 + y.1) ^ 2)))
      (((2 - K * x.2 / (2 * (1 + x.1) ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (K / (2 * (1 + x.1))) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((3 * K * x.2 ^ 2 / (1 + x.1) ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((4 - d) - 3 * K * x.2 / (1 + x.1) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
  have hfst : HasFDerivAt (fun y : ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun y : ℝ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    hasFDerivAt_snd
  have hA : HasFDerivAt (fun y : ℝ × ℝ => 1 + y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
    simpa using hfst.const_add 1
  have hInv : HasFDerivAt (fun y : ℝ × ℝ => (1 + y.1)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((1 + x.1) ^ 2)⁻¹)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) x :=
    (hasFDerivAt_inv hx).comp x hA
  have h1 := (hfst.const_mul 2).add (((hsnd.const_mul (K / 2)).mul hInv))
  have h2 := (hsnd.const_mul (4 - d)).sub
    (((hsnd.pow 2).const_mul (3 * K / 2)).mul (hInv.pow 2))
  have h := h1.prodMk h2
  have hfun : (fun y : ℝ × ℝ => (2 * y.1 + K * y.2 / (2 * (1 + y.1)),
        (4 - d) * y.2 - 3 * K * y.2 ^ 2 / (2 * (1 + y.1) ^ 2))) =
      fun y => (2 * y.1 + K / 2 * y.2 * (1 + y.1)⁻¹,
        (4 - d) * y.2 - 3 * K / 2 * y.2 ^ 2 * ((1 + y.1)⁻¹) ^ 2) := by
    funext y
    ext <;> simp only <;> field_simp
  rw [hfun]
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  ext
  · simp
    field_simp
    ring
  · simp
    field_simp
    ring

/-- **Wilson–Fisher fixed point of the one-loop shell flow (CP-16).** In `d = 4 - ε` with
`0 < ε ≤ 1` and `K > 0`, the only zero of the shell flow with `r > -1` and `u ≠ 0` is
`(-ε/(6+ε), 24ε/(K(6+ε)²))`. The flow is differentiable there, and its linearization has an
eigenvalue `y_u < 0` and a thermal eigenvalue `y_t` with `|y_t - (2 - ε/3)| ≤ ε²/3`, so that
`ν = 1/y_t` obeys `|ν - (1/2 + ε/12)| ≤ ε²/5`. -/
theorem oneLoop_wilsonFisher (ε K : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 0 < K) :
    (∀ x : ℝ × ℝ, -1 < x.1 → x.2 ≠ 0 → (oneLoopFlow (4 - ε) K x = 0 ↔
      x = (-ε / (6 + ε), 24 * ε / (K * (6 + ε) ^ 2)))) ∧
    ∃ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      HasFDerivAt (oneLoopFlow (4 - ε) K) L
        (-ε / (6 + ε), 24 * ε / (K * (6 + ε) ^ 2)) ∧
      ∃ yt yu : ℝ,
        Module.End.HasEigenvalue (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) yt ∧
        Module.End.HasEigenvalue (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) yu ∧
        yu < 0 ∧ |yt - (2 - ε / 3)| ≤ ε ^ 2 / 3 ∧
        |1 / yt - (1 / 2 + ε / 12)| ≤ ε ^ 2 / 5 := by
  have h6 : (0 : ℝ) < 6 + ε := by linarith
  have hKne : K ≠ 0 := hK.ne'
  refine ⟨fun x hx1 hx2 => ?_, ?_⟩
  · obtain ⟨r, u⟩ := x
    have ha : (0 : ℝ) < 1 + r := by linarith
    rw [(oneLoopFlow_eq (4 - ε) K r u hx1).2.2]
    constructor
    · intro h
      simp only [Prod.mk_eq_zero] at h
      obtain ⟨h1, h2⟩ := h
      have e1 : 4 * r * (1 + r) + K * u = 0 := by
        field_simp at h1
        linarith
      have e2 : 2 * ε * (1 + r) ^ 2 = 3 * K * u := by
        have : u * (2 * ε * (1 + r) ^ 2 - 3 * K * u) = 0 := by
          field_simp at h2
          linear_combination h2
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hx2
        · linarith
      have e3 : 12 * r + 2 * ε * (1 + r) = 0 := by
        have : (1 + r) * (12 * r + 2 * ε * (1 + r)) = 0 := by linear_combination 3 * e1 + e2
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact h
      have hr : r = -ε / (6 + ε) := by
        field_simp
        linarith
      have hu : u = 24 * ε / (K * (6 + ε) ^ 2) := by
        subst hr
        field_simp
        field_simp at e2
        linear_combination (-(1 / 3 : ℝ)) * e2
      simp [hr, hu]
    · intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Prod.mk_eq_zero]
      constructor
      · field_simp
        ring
      · field_simp
        ring
  · -- the linearization at the fixed point
    set r₀ := -ε / (6 + ε) with hr₀
    set u₀ := 24 * ε / (K * (6 + ε) ^ 2) with hu₀
    have ha : 1 + r₀ = 6 / (6 + ε) := by
      rw [hr₀]
      field_simp
      ring
    have ha0 : 1 + r₀ ≠ 0 := by rw [ha]; positivity
    have hr₀1 : -1 < r₀ := by
      have : 0 < 1 + r₀ := by rw [ha]; positivity
      linarith
    let J := ((2 - K * u₀ / (2 * (1 + r₀) ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (K / (2 * (1 + r₀))) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((3 * K * u₀ ^ 2 / (1 + r₀) ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((4 - (4 - ε)) - 3 * K * u₀ / (1 + r₀) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    refine ⟨J, ?_, ?_⟩
    · have hOpen : {y : ℝ × ℝ | -1 < y.1} ∈ 𝓝 (r₀, u₀) :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds hr₀1
      refine (oneLoopClosed_hasFDerivAt (4 - ε) K (r₀, u₀) ha0).congr_of_eventuallyEq ?_
      filter_upwards [hOpen] with y hy
      obtain ⟨r, u⟩ := y
      exact (oneLoopFlow_eq (4 - ε) K r u hy).2.2
    · -- entries of the Jacobian
      have hA : 2 - K * u₀ / (2 * (1 + r₀) ^ 2) = 2 - ε / 3 := by
        rw [ha, hu₀]
        field_simp
        ring
      have hB : K / (2 * (1 + r₀)) = K * (6 + ε) / 12 := by
        rw [ha]
        field_simp
        ring
      have hC : 3 * K * u₀ ^ 2 / (1 + r₀) ^ 3 = 8 * ε ^ 2 / (K * (6 + ε)) := by
        rw [ha, hu₀]
        field_simp
        ring
      have hD : (4 - (4 - ε)) - 3 * K * u₀ / (1 + r₀) ^ 2 = -ε := by
        rw [ha, hu₀]
        field_simp
        ring
      -- eigenvalues of [[A, B], [C, D]] with A = 2 - ε/3, D = -ε, B C = 2ε²/3
      set A : ℝ := 2 - ε / 3
      set B : ℝ := K * (6 + ε) / 12
      set C : ℝ := 8 * ε ^ 2 / (K * (6 + ε))
      have hBC : B * C = 2 * ε ^ 2 / 3 := by
        simp only [B, C]
        field_simp
        ring
      have hB0 : B ≠ 0 := by simp only [B]; positivity
      set disc : ℝ := (A + ε) ^ 2 + 4 * (B * C)
      have hdisc : 0 ≤ disc := by positivity
      set s := Real.sqrt disc
      have hs : s ^ 2 = (A + ε) ^ 2 + 4 * (B * C) := Real.sq_sqrt hdisc
      have hAval : A = 2 - ε / 3 := rfl
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hJ : ∀ v : ℝ × ℝ, J v = (A * v.1 + B * v.2, C * v.1 + (-ε) * v.2) := by
        intro v
        simp only [J, ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul]
        rw [hA, hB, hC, hD]
      have hEig : ∀ μ : ℝ, (μ - A) * (μ + ε) = B * C →
          Module.End.HasEigenvalue (J : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) μ := by
        intro μ hμ
        refine Module.End.hasEigenvalue_of_hasEigenvector (x := (B, μ - A)) ⟨?_, ?_⟩
        · rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, hJ]
          ext
          · simp only [Prod.smul_mk, smul_eq_mul]
            ring
          · simp only [Prod.smul_mk, smul_eq_mul]
            linear_combination (-1 : ℝ) * hμ
        · intro h
          exact hB0 (congrArg Prod.fst h)
      refine ⟨(A - ε + s) / 2, (A - ε - s) / 2, hEig _ ?_, hEig _ ?_, ?_, ?_, ?_⟩
      · linear_combination (1 / 4 : ℝ) * hs
      · linear_combination (1 / 4 : ℝ) * hs
      · -- s > A + ε > A - ε
        have hAε : 0 < A + ε := by simp only [A]; linarith
        have : A + ε < s := by
          rw [← Real.sqrt_sq hAε.le]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by simp only [disc]; nlinarith)
        linarith
      · -- y_t - A = (s - (A + ε))/2 ∈ [0, ε²/3]
        have hAε : 0 < A + ε := by simp only [A]; linarith
        have hlow : A + ε ≤ s := by
          rw [← Real.sqrt_sq hAε.le]
          exact Real.sqrt_le_sqrt (by simp only [disc]; nlinarith)
        have hup : (s - (A + ε)) * (s + (A + ε)) = 8 * ε ^ 2 / 3 := by
          have : s ^ 2 - (A + ε) ^ 2 = 4 * (B * C) := by rw [hs]; ring
          rw [hBC] at this
          linear_combination this
        have hsum : 4 ≤ s + (A + ε) := by rw [hAval] at hlow ⊢; linarith
        rw [abs_le]
        constructor <;> nlinarith
      · -- 1/y_t
        have hAε : 0 < A + ε := by simp only [A]; linarith
        have hlow : A + ε ≤ s := by
          rw [← Real.sqrt_sq hAε.le]
          exact Real.sqrt_le_sqrt (by simp only [disc]; nlinarith)
        have hup : (s - (A + ε)) * (s + (A + ε)) = 8 * ε ^ 2 / 3 := by
          have : s ^ 2 - (A + ε) ^ 2 = 4 * (B * C) := by rw [hs]; ring
          rw [hBC] at this
          linear_combination this
        have hsum : 4 ≤ s + (A + ε) := by rw [hAval] at hlow ⊢; linarith
        set t := (A - ε + s) / 2 with ht
        have ht1 : A ≤ t := by rw [ht]; linarith
        have ht2 : t ≤ A + ε ^ 2 / 3 := by rw [ht]; nlinarith
        have hA5 : 5 / 3 ≤ A := by simp only [A]; linarith
        have htpos : 0 < t := by linarith
        rw [abs_le]
        constructor
        · rw [le_sub_iff_add_le, le_div_iff₀ htpos]
          simp only [A] at ht2 ht1
          nlinarith
        · rw [sub_le_iff_le_add, div_le_iff₀ htpos]
          simp only [A] at ht2 ht1
          nlinarith

end Coelestis.CriticalPhenomena
