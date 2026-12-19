import Mathlib
import LandauDamping.Volterra.Resolvent.CausalAlgebra

/-!
# The majorized Neumann series for a scalar Volterra equation (P10a Layer 1)

`thm:P10a-existence` Steps 1–2, stated for a **scalar** kernel `K : ℝ → ℂ` obeying a pure
exponential majorant `‖K t‖ ≤ β e^{-αt}` on `[0,∞)`. Nothing in this file mentions a frequency, a
lattice, a potential or an equilibrium: the whole layer is one complex-valued function of one real
variable and two real constants `(β, α)`. The P10 kernel enters exactly once, downstream, in
`Perturbative/Kernel.lean`, by instantiating `β := κ|k|⁻¹` and `α := ν|k|`.

## What is here

* `convPow K n` — the causal convolution powers, indexed so that `convPow K n` is the source's
  `K^{∗(n+1)}` (the index shift is deliberate: `ℕ` starts at `0`, the tex's `n` at `1`).
* `norm_convPow_le` (`eq:P10a-conv-bound`) — the Gamma/Erlang bound
  `‖K^{∗(n+1)}(t)‖ ≤ β^{n+1} t^n/n! · e^{-αt}`, by induction on `n`.
* `neumannSum K = ∑' n, convPow K n` (`eq:P10a-neumann`), its measurability, and the closed-form
  bound `‖R(t)‖ ≤ β e^{(β−α)t}` (`eq:P10a-Rbound-raw`).
* `neumannSum_ident` — the resolvent identity `R = K + R ∗ K`, **using no smallness hypothesis**
  (`rem:P10a-where-small`).

## Placement

This layer is Landau-damping-free and is an `AnalysisBase` promotion candidate, filed as
`_formalization/deferrals.yaml#PROM-P10a-neumann`; it must move in the same cross-repo unit as
`PROM-P10-scalars` and `PROM-P10-causalconv`, whose `causalConv` it is written against. Per
`run_acceleration.md`'s promotion discipline it is written here first, and the move is a separate,
later step.

**No bridge to the Gaussian tree.** Nothing here imports `Volterra.ModelKernelBound`,
`Volterra.eps0`, `rhoNeumann` or `volterraSolution_unique`: those solve a Volterra equation at a
Gaussian-type kernel bound `‖K(t,k)‖ ≤ C*δt e^{-a*|k|²t²}`, provably incompatible with the
exponential decay used here (`rem:P10a-no-bridge`).
-/

open MeasureTheory Filter Topology

namespace Volterra.Resolvent

variable {K : ℝ → ℂ} {α β : ℝ}

/-! ## Causal convolution powers -/

/-- **The causal convolution powers of a scalar kernel.** `convPow K n` is the source's
`K^{∗(n+1)}`: `convPow K 0 = K` and `convPow K (n+1) = (convPow K n) ∗ K`.

The index shift relative to the tex (whose powers start at `n = 1`) is deliberate and is carried
consistently through every statement below. -/
noncomputable def convPow (K : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => K
  | n + 1 => causalConv (convPow K n) K

@[simp] theorem convPow_zero (K : ℝ → ℂ) : convPow K 0 = K := rfl

theorem convPow_succ (K : ℝ → ℂ) (n : ℕ) :
    convPow K (n + 1) = causalConv (convPow K n) K := rfl

/-- Every convolution power of a measurable kernel is measurable, by `measurable_causalConv`. -/
theorem measurable_convPow (hKm : Measurable K) (n : ℕ) : Measurable (convPow K n) := by
  induction n with
  | zero => simpa using hKm
  | succ n ih => exact measurable_causalConv ih hKm

/-- The positive convolution powers vanish on `(-∞,0]`: `causalConv` integrates over the empty
set there. Implicit in the source's restriction of everything to `[0,∞)`. -/
theorem convPow_eq_zero_of_nonpos (K : ℝ → ℂ) {n : ℕ} (hn : n ≠ 0) {t : ℝ} (ht : t ≤ 0) :
    convPow K n t = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero hn).symm⟩
  rw [convPow_succ]
  exact causalConv_eq_zero_of_nonpos _ _ ht

/-! ## `eq:P10a-conv-bound` — the Gamma/Erlang majorant -/

/-- The elementary integral `∫_{(0,t]} (t−τ)^n dτ = t^{n+1}/(n+1)` for `t ≥ 0`, the substitution
`σ = t − τ` behind the induction step of `norm_convPow_le`. -/
theorem integral_sub_pow_Ioc {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (∫ τ in Set.Ioc (0 : ℝ) t, (t - τ) ^ n) = t ^ (n + 1) / (n + 1) := by
  rw [← intervalIntegral.integral_of_le ht]
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
    (fun u : ℝ => u ^ n) t
  rw [show t - t = (0 : ℝ) by ring, show t - 0 = t by ring] at hsub
  rw [hsub, integral_pow]
  simp

/-- The **pointwise majorant of the induction step**: given the `eq:P10a-conv-bound` bound for
`K^{∗(n+1)}` at `t − τ`, the integrand of `K^{∗(n+2)}(t)` is majorized by
`β^{n+2}/n! · e^{-αt} · (t−τ)^n`.

The two exponential factors `e^{-α(t−τ)}` and `e^{-ατ}` combine to the **constant** `e^{-αt}`,
which is what makes the remaining integral the elementary `integral_sub_pow_Ioc`. Stated with the
convolution-power bound as a hypothesis rather than as a consequence, so that it serves both the
induction in `norm_convPow_le` and the `ℝ≥0∞` side condition of `causalConv_neumannSum_eq`. -/
theorem norm_mul_le_of_norm_convPow_le {n : ℕ} {t τ : ℝ} (hβ : 0 ≤ β)
    (hKb : ∀ s : ℝ, 0 ≤ s → ‖K s‖ ≤ β * Real.exp (-(α * s)))
    (hn : ‖convPow K n (t - τ)‖
      ≤ β ^ (n + 1) * (t - τ) ^ n / (n.factorial : ℝ) * Real.exp (-(α * (t - τ))))
    (hτ : τ ∈ Set.Ioc (0 : ℝ) t) :
    ‖convPow K n (t - τ)‖ * ‖K τ‖
      ≤ β ^ (n + 2) / (n.factorial : ℝ) * Real.exp (-(α * t)) * (t - τ) ^ n := by
  have hfpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hstau : (0 : ℝ) ≤ t - τ := by linarith [hτ.2]
  have h2 := hKb τ hτ.1.le
  have hAnn : (0 : ℝ) ≤ β ^ (n + 1) * (t - τ) ^ n / (n.factorial : ℝ)
      * Real.exp (-(α * (t - τ))) :=
    mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg hβ _) (pow_nonneg hstau _)) hfpos.le)
      (Real.exp_pos _).le
  have hexp : Real.exp (-(α * (t - τ))) * Real.exp (-(α * τ)) = Real.exp (-(α * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖convPow K n (t - τ)‖ * ‖K τ‖
      ≤ (β ^ (n + 1) * (t - τ) ^ n / (n.factorial : ℝ) * Real.exp (-(α * (t - τ))))
        * (β * Real.exp (-(α * τ))) := mul_le_mul hn h2 (norm_nonneg _) hAnn
    _ = β ^ (n + 2) / (n.factorial : ℝ) * (t - τ) ^ n
        * (Real.exp (-(α * (t - τ))) * Real.exp (-(α * τ))) := by ring
    _ = β ^ (n + 2) / (n.factorial : ℝ) * Real.exp (-(α * t)) * (t - τ) ^ n := by
        rw [hexp]; ring

/-- The **majorant integral of the induction step**, `∫_{(0,t]} β^{n+2}/n!·e^{-αt}·(t−τ)^n dτ =
β^{n+2}·t^{n+1}/(n+1)!·e^{-αt}`, i.e. the source's `∫_0^t (t−τ)^n/n! dτ = t^{n+1}/(n+1)!`
(sympy-checked for `n ≤ 4`, `sec:P10a-machine` S1) with the constants carried along. -/
theorem integral_convBoundStep (β α : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in Set.Ioc (0 : ℝ) t,
        β ^ (n + 2) / (n.factorial : ℝ) * Real.exp (-(α * t)) * (t - τ) ^ n)
      = β ^ (n + 2) * t ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ) * Real.exp (-(α * t)) := by
  have hfne : (n.factorial : ℝ) ≠ 0 := by
    have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    exact hf.ne'
  have hm1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hfact : (((n + 1).factorial : ℕ) : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [MeasureTheory.integral_const_mul, integral_sub_pow_Ioc ht n, hfact]
  field_simp

/-- **`eq:P10a-conv-bound`.** With this file's index shift (`convPow K n` = the source's
`K^{∗(n+1)}`), the Gamma/Erlang majorant

`‖K^{∗(n+1)}(t)‖ ≤ β^{n+1} · t^n/n! · e^{-αt}`  for `t ≥ 0`.

Proved by induction on `n`: the base case is the hypothesis `hKb`, and the step is
`norm_causalConv_le` against `norm_mul_le_of_norm_convPow_le`'s majorant, followed by
`integral_convBoundStep`.

Regime: every `t ≥ 0`, every real `α` — **no sign hypothesis on `α` and no smallness**. Both
enter only downstream, in `resDecay_perturbativeRes`. -/
theorem norm_convPow_le (hKm : Measurable K) (hβ : 0 ≤ β)
    (hKb : ∀ t : ℝ, 0 ≤ t → ‖K t‖ ≤ β * Real.exp (-(α * t))) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖convPow K n t‖ ≤ β ^ (n + 1) * t ^ n / (n.factorial : ℝ) * Real.exp (-(α * t)) := by
  suffices h : ∀ (m : ℕ) (s : ℝ), 0 ≤ s →
      ‖convPow K m s‖ ≤ β ^ (m + 1) * s ^ m / (m.factorial : ℝ) * Real.exp (-(α * s)) from
    h n t ht
  intro m
  induction m with
  | zero => intro s hs; simpa using hKb s hs
  | succ m ih =>
      intro s hs
      have hgcont : Continuous fun τ : ℝ =>
          β ^ (m + 2) / (m.factorial : ℝ) * Real.exp (-(α * s)) * (s - τ) ^ m := by fun_prop
      have hgint : IntegrableOn
          (fun τ : ℝ => β ^ (m + 2) / (m.factorial : ℝ) * Real.exp (-(α * s)) * (s - τ) ^ m)
          (Set.Ioc 0 s) := hgcont.integrableOn_Ioc
      have hbd := norm_causalConv_le (measurable_convPow hKm m) hKm hgint
        (fun τ hτ => norm_mul_le_of_norm_convPow_le hβ hKb (ih (s - τ) (by linarith [hτ.2])) hτ)
      rw [convPow_succ]
      exact hbd.trans_eq (integral_convBoundStep β α m hs)

/-! ## Summability and the closed-form sum of the majorant -/

/-- The scalar majorant sequence of `eq:P10a-conv-bound` is summable at every `t`: it is
`β·(βt)^n/n!` times the constant `e^{-αt}`, i.e. termwise the Taylor series of `βe^{βt}`
(`sec:P10a-machine` S2). No sign hypothesis is needed — the series is entire. -/
theorem summable_convBound (β α t : ℝ) :
    Summable fun n : ℕ => β ^ (n + 1) * t ^ n / (n.factorial : ℝ) * Real.exp (-(α * t)) := by
  have hbase : Summable fun n : ℕ => (β * t) ^ n / (n.factorial : ℝ) :=
    Real.summable_pow_div_factorial (β * t)
  refine ((hbase.mul_left β).mul_right (Real.exp (-(α * t)))).congr fun n => ?_
  rw [mul_pow]
  ring

/-- **`sec:P10a-machine` S2, the closed form.** `∑_{n≥0} β^{n+1}t^n/n! · e^{-αt} = β e^{(β−α)t}`
— the source's `∑_{n≥1} β^n t^{n−1}/(n−1)! = βe^{βt}`, re-indexed, times `e^{-αt}`. -/
theorem tsum_convBound (β α t : ℝ) :
    (∑' n : ℕ, β ^ (n + 1) * t ^ n / (n.factorial : ℝ) * Real.exp (-(α * t)))
      = β * Real.exp ((β - α) * t) := by
  have hexp : Real.exp (β * t) = ∑' n : ℕ, (β * t) ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc (∑' n : ℕ, β ^ (n + 1) * t ^ n / (n.factorial : ℝ) * Real.exp (-(α * t)))
      = ∑' n : ℕ, (β * t) ^ n / (n.factorial : ℝ) * (β * Real.exp (-(α * t))) := by
        refine tsum_congr fun n => ?_
        rw [mul_pow]
        ring
    _ = (∑' n : ℕ, (β * t) ^ n / (n.factorial : ℝ)) * (β * Real.exp (-(α * t))) := tsum_mul_right
    _ = β * Real.exp ((β - α) * t) := by
        rw [← hexp, show (β - α) * t = β * t + -(α * t) by ring, Real.exp_add]
        ring

/-- **`sec:P10a-machine` S2.** The convolution-power series converges absolutely at every `t ≥ 0`,
by comparison with the entire majorant `β·(βt)^n/n!`. -/
theorem summable_norm_convPow (hKm : Measurable K) (hβ : 0 ≤ β)
    (hKb : ∀ t : ℝ, 0 ≤ t → ‖K t‖ ≤ β * Real.exp (-(α * t))) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun n : ℕ => ‖convPow K n t‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => norm_convPow_le hKm hβ hKb n ht) (summable_convBound β α t)

/-! ## The Neumann sum -/

/-- **`eq:P10a-neumann`.** The Neumann series `R(t) = ∑_{n≥1} K^{∗n}(t)`, in this file's
`0`-based indexing (`convPow K n` = `K^{∗(n+1)}`). -/
noncomputable def neumannSum (K : ℝ → ℂ) : ℝ → ℂ := fun t => ∑' n : ℕ, convPow K n t

theorem neumannSum_def (K : ℝ → ℂ) (t : ℝ) : neumannSum K t = ∑' n : ℕ, convPow K n t := rfl

/-- The convolution-power series is summable at **every** real `t`: for `t ≥ 0` by
`summable_norm_convPow`, and for `t ≤ 0` because all but the `n = 0` term vanish
(`convPow_eq_zero_of_nonpos`). Needed at negative `t` only so that the partial sums converge
pointwise on all of `ℝ`, which is what `measurable_neumannSum` consumes. -/
theorem summable_convPow (hKm : Measurable K) (hβ : 0 ≤ β)
    (hKb : ∀ t : ℝ, 0 ≤ t → ‖K t‖ ≤ β * Real.exp (-(α * t))) (t : ℝ) :
    Summable fun n : ℕ => convPow K n t := by
  rcases le_or_gt 0 t with ht | ht
  · exact (summable_norm_convPow hKm hβ hKb ht).of_norm
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    exact convPow_eq_zero_of_nonpos K (by simpa using hn) ht.le

/-- **The measurability clause of `ass:P10a-resolvent`, at the abstract layer.** `neumannSum K` is
the pointwise limit of the measurable partial sums `t ↦ ∑_{n<N} K^{∗(n+1)}(t)`, so
`measurable_of_tendsto_metrizable` applies.

This is what `volterra_solve` consumes as `hRmeas`, and what the source asserts in
`ass:P10a-resolvent`'s preamble ("measurable in `t` for each `k`"). -/
theorem measurable_neumannSum (hKm : Measurable K) (hβ : 0 ≤ β)
    (hKb : ∀ t : ℝ, 0 ≤ t → ‖K t‖ ≤ β * Real.exp (-(α * t))) :
    Measurable (neumannSum K) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N : ℕ => fun t : ℝ => ∑ n ∈ Finset.range N, convPow K n t)
    (fun N => Finset.measurable_sum _ fun n _ => measurable_convPow hKm n) ?_
  rw [tendsto_pi_nhds]
  intro t
  exact ((summable_convPow hKm hβ hKb t).hasSum).tendsto_sum_nat

/-- **`eq:P10a-Rbound-raw`.** Summing `eq:P10a-conv-bound` in closed form,

`‖R(t)‖ ≤ β·e^{(β−α)t}`  for `t ≥ 0`.

**No smallness hypothesis** (`rem:P10a-where-small`): the majorizing series is the Taylor series
of `βe^{βt}`, an entire function, so it converges for every `β, t ≥ 0`. Whether the right-hand
side actually *decays* is the sign question `β < α`, settled downstream by `eq:P10a-star`. -/
theorem norm_neumannSum_le (hKm : Measurable K) (hβ : 0 ≤ β)
    (hKb : ∀ t : ℝ, 0 ≤ t → ‖K t‖ ≤ β * Real.exp (-(α * t))) {t : ℝ} (ht : 0 ≤ t) :
    ‖neumannSum K t‖ ≤ β * Real.exp ((β - α) * t) := by
  rw [neumannSum_def]
  calc ‖∑' n : ℕ, convPow K n t‖
      ≤ ∑' n : ℕ, ‖convPow K n t‖ :=
        norm_tsum_le_tsum_norm (summable_norm_convPow hKm hβ hKb ht)
    _ ≤ ∑' n : ℕ, β ^ (n + 1) * t ^ n / (n.factorial : ℝ) * Real.exp (-(α * t)) :=
        Summable.tsum_le_tsum (fun n => norm_convPow_le hKm hβ hKb n ht)
          (summable_norm_convPow hKm hβ hKb ht) (summable_convBound β α t)
    _ = β * Real.exp ((β - α) * t) := tsum_convBound β α t

/-! ## `thm:P10a-existence` Step 2 — the term-by-term reindexing -/

/-- The `ℝ≥0∞` side condition of `MeasureTheory.integral_tsum`, term by term: the `n`-th slice
integral is bounded by `eq:P10a-conv-bound` at index `n+1`. -/
theorem lintegral_enorm_convPow_mul_le (hKm : Measurable K) (hβ : 0 ≤ β)
    (hKb : ∀ t : ℝ, 0 ≤ t → ‖K t‖ ≤ β * Real.exp (-(α * t))) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ τ in Set.Ioc (0 : ℝ) t, ‖convPow K n (t - τ) * K τ‖ₑ)
      ≤ ENNReal.ofReal
          (β ^ (n + 2) * t ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ) * Real.exp (-(α * t))) := by
  have hfpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hgcont : Continuous fun τ : ℝ =>
      β ^ (n + 2) / (n.factorial : ℝ) * Real.exp (-(α * t)) * (t - τ) ^ n := by fun_prop
  have hgint : IntegrableOn
      (fun τ : ℝ => β ^ (n + 2) / (n.factorial : ℝ) * Real.exp (-(α * t)) * (t - τ) ^ n)
      (Set.Ioc 0 t) := hgcont.integrableOn_Ioc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) t)] fun τ : ℝ =>
      β ^ (n + 2) / (n.factorial : ℝ) * Real.exp (-(α * t)) * (t - τ) ^ n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hstau : (0 : ℝ) ≤ t - τ := by linarith [hτ.2]
    exact mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg hβ _) hfpos.le) (Real.exp_pos _).le)
      (pow_nonneg hstau _)
  calc (∫⁻ τ in Set.Ioc (0 : ℝ) t, ‖convPow K n (t - τ) * K τ‖ₑ)
      ≤ ∫⁻ τ in Set.Ioc (0 : ℝ) t,
          ENNReal.ofReal
            (β ^ (n + 2) / (n.factorial : ℝ) * Real.exp (-(α * t)) * (t - τ) ^ n) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        rw [← ofReal_norm_eq_enorm, norm_mul]
        exact ENNReal.ofReal_le_ofReal
          (norm_mul_le_of_norm_convPow_le hβ hKb
            (norm_convPow_le hKm hβ hKb n (by linarith [hτ.2])) hτ)
    _ = ENNReal.ofReal
          (∫ τ in Set.Ioc (0 : ℝ) t,
            β ^ (n + 2) / (n.factorial : ℝ) * Real.exp (-(α * t)) * (t - τ) ^ n) :=
        (ofReal_integral_eq_lintegral_ofReal hgint hnn).symm
    _ = ENNReal.ofReal
          (β ^ (n + 2) * t ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ) * Real.exp (-(α * t))) := by
        rw [integral_convBoundStep β α n ht]

/-- The term-by-term reindexing of `thm:P10a-existence` Step 2:
`R ∗ K = ∑_{n≥2} K^{∗n}`, i.e. `(∑_n K^{∗(n+1)}) ∗ K = ∑_n K^{∗(n+2)}`.

The `tsum` is pulled out of the causal integral by `MeasureTheory.integral_tsum`, whose side
condition `∑' n ∫⁻ ‖·‖ₑ ≠ ∞` is `eq:P10a-conv-bound` integrated
(`lintegral_enorm_convPow_mul_le`) and then summed — this is the Lean content of the source's
"licensed by the uniform convergence just established". -/
theorem causalConv_neumannSum_eq (hKm : Measurable K) (hβ : 0 ≤ β)
    (hKb : ∀ t : ℝ, 0 ≤ t → ‖K t‖ ≤ β * Real.exp (-(α * t))) {t : ℝ} (ht : 0 ≤ t) :
    causalConv (neumannSum K) K t = ∑' n : ℕ, convPow K (n + 1) t := by
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun τ : ℝ => convPow K n (t - τ) * K τ)
      (volume.restrict (Set.Ioc (0 : ℝ) t)) := fun n =>
    (((measurable_convPow hKm n).comp (measurable_const.sub measurable_id)).mul
      hKm).aestronglyMeasurable
  have hsummable : Summable fun n : ℕ =>
      β ^ (n + 1 + 1) * t ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ) * Real.exp (-(α * t)) :=
    (summable_nat_add_iff 1).mpr (summable_convBound β α t)
  have hnonneg : ∀ n : ℕ,
      0 ≤ β ^ (n + 1 + 1) * t ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ) * Real.exp (-(α * t)) := by
    intro n
    have hf : (0 : ℝ) < (((n + 1).factorial : ℕ) : ℝ) := by exact_mod_cast (n + 1).factorial_pos
    exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg hβ _) (pow_nonneg ht _)) hf.le)
      (Real.exp_pos _).le
  have hfin : (∑' n : ℕ, ∫⁻ τ in Set.Ioc (0 : ℝ) t, ‖convPow K n (t - τ) * K τ‖ₑ) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt
      (ENNReal.tsum_le_tsum fun n => lintegral_enorm_convPow_mul_le hKm hβ hKb n ht) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsummable]
    exact ENNReal.ofReal_lt_top
  have hpt : ∀ τ : ℝ, neumannSum K (t - τ) * K τ = ∑' n : ℕ, convPow K n (t - τ) * K τ := by
    intro τ
    rw [neumannSum_def, tsum_mul_right]
  rw [causalConv_def]
  simp_rw [hpt]
  rw [integral_tsum hmeas hfin]
  exact tsum_congr fun n => by rw [convPow_succ, causalConv_def]

/-- **`thm:P10a-existence`, Steps 1–2.** The Neumann sum solves the resolvent equation

`R(t) = K(t) + (R ∗ K)(t)`.

`Summable.tsum_eq_zero_add` splits off the `n = 0` term (`convPow K 0 = K`) and
`causalConv_neumannSum_eq` identifies the tail.

**Stronger than the source**, which asserts the identity only for a.e. `t ≥ 0`: this holds at
*every* `t ≥ 0`. **Uses no smallness hypothesis** (`rem:P10a-where-small`); `eq:P10a-star` is
spent only on the sign of the decay rate, downstream. -/
theorem neumannSum_ident (hKm : Measurable K) (hβ : 0 ≤ β)
    (hKb : ∀ t : ℝ, 0 ≤ t → ‖K t‖ ≤ β * Real.exp (-(α * t))) {t : ℝ} (ht : 0 ≤ t) :
    neumannSum K t = K t + causalConv (neumannSum K) K t := by
  rw [causalConv_neumannSum_eq hKm hβ hKb ht, neumannSum_def,
    (summable_convPow hKm hβ hKb t).tsum_eq_zero_add]
  rfl

end Volterra.Resolvent
