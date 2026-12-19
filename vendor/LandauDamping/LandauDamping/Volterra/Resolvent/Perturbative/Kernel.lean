import LandauDamping.Volterra.Resolvent.Perturbative.Neumann
import LandauDamping.Volterra.Resolvent.Reduction

/-!
# The P10 kernel, its exponential majorant, and `ass:P10a-resolvent` discharged (P10a Layers 2–3)

`def:P10a-Kern` (= `eq:P10-Kern`), `lem:P10a-majorant` at a general split `λ₀ = μ + ν`
(`rem:P10a-sharp-remark`), and both clauses of `ass:P10a-resolvent` proved at that kernel by the
abstract Neumann series of `Perturbative/Neumann.lean`.

* `kernP10 W f0hat t k = -t|k|²Ŵ(k)f̂⁰(kt)` — the source's kernel, with `η = kt` in the landed
  spelling `t • latticeToEuclidean k`.
* `norm_kernP10_le_split` (`lem:P10a-majorant` + `rem:P10a-sharp-remark`) —
  `‖K(t,k)‖ ≤ (C_WC_{f⁰}/(eμ))·|k|^{-1}e^{-ν|k|t}` for any split `μ + ν = λ₀`, `μ,ν > 0`;
  `norm_kernP10_le` is the `μ = ν = λ₀/2` corollary `eq:P10a-majorant`.
* `perturbativeRes` — the Neumann series mode by mode, and `resIdent_perturbativeRes` /
  `resDecay_perturbativeRes` — the two clauses `it:P10a-Rident` and `it:P10a-Rdecay`.
* `thm_P10a_existence` — `thm:P10a-existence` in `ass:P10a-resolvent`'s own shape.
* `volterra_solve_perturbative` — `cor:P10a-closes-entry`: `prop:P10-volterra` with its three
  resolvent hypotheses discharged.

## The one false justification line of the source, not transcribed

`lem:P10a-majorant`'s proof writes "`γ_W ≥ 1 ⇒ |k|^{1−γ_W} ≤ |k|^{-1}`". That implication needs
`γ_W ≥ 2`; at `γ_W ∈ [1,2)` it is **false**. The lemma's conclusion is nevertheless correct,
because the next step of the source throws away a factor `|k|^{-1} ≤ 1` anyway. The chain below is
the honest one: `|k|^{1−γ_W} ≤ 1` from `1 ≤ |k|` and `1 − γ_W ≤ 0`
(`Real.rpow_le_one_of_one_le_of_nonpos`), with the single surviving `|k|^{-1}` coming from the sup
bound `t e^{-μ|k|t} ≤ (eμ|k|)^{-1}` — never from `Ŵ`.

## Parameter hygiene

`λ₀` and `C_{f⁰}` are properties of the **fixed background** `f⁰` and are unrelated to the
bootstrap's time-dependent Gevrey radius `λ(t)` of `ass:P01-params` (`rem:P10a-not-new`). Nothing
in this file takes an `LDParameters d` argument; that is the mechanical guarantee against the
conflation.

## No bridge to the Gaussian tree

Nothing here **uses** `Volterra.ModelKernelBound`, `Volterra.eps0`, `rhoNeumann` or
`volterraSolution_unique` (`rem:P10a-no-bridge`), and nothing imports
`Volterra/GaussianKernel.lean`, `Volterra/GaussianMain.lean` or `Volterra/Uniqueness.lean`, even
transitively.

The guarantee is deliberately stated at the **use site** rather than as an import-graph claim,
because the latter would be false: `ModelKernelBound` and `eps0` are declared in
`Volterra/DensityDecayTransfer/Basic.lean`, which `Resolvent/Weights.lean` imports and which this
file therefore reaches through `Resolvent/Reduction` — the import `volterra_solve_perturbative`
cannot do without. What rules out a quiet bridge is that the two kernel hypotheses are provably
incompatible: `ModelKernelBound` forces `K 0 k = 0`, which `def:P10a-Kern` satisfies but
`ass:P10a-resolvent`'s resolvent must not.
-/

open MeasureTheory CylinderFourier PeriodicBox

namespace Volterra.Resolvent

variable {d : ℕ}

/-! ## `def:P10a-Kern` / `eq:P10-Kern` -/

/-- **`def:P10a-Kern` / `eq:P10-Kern`.** The linear Volterra kernel

`K(t,k) = -t·|k|²·Ŵ(k)·f̂⁰(kt)`.

The velocity frequency `η = kt` is written in the landed spelling `t • latticeToEuclidean k`,
the same one `FieldTrace.densityTrace` uses. `|k|²` is a natural power (`npow`) deliberately;
the potential bound `ass:P00-potential` carries a real power (`rpow`), and the two meet exactly
once, in `norm_kernP10_le_split`. -/
noncomputable def kernP10 (W : LatticeVec d → ℂ) (f0hat : EuclideanSpace ℝ (Fin d) → ℂ)
    (t : ℝ) (k : LatticeVec d) : ℂ :=
  -(t : ℂ) * ((latticeNorm k : ℝ) : ℂ) ^ 2 * W k * f0hat (t • latticeToEuclidean k)

theorem kernP10_def (W : LatticeVec d → ℂ) (f0hat : EuclideanSpace ℝ (Fin d) → ℂ)
    (t : ℝ) (k : LatticeVec d) :
    kernP10 W f0hat t k
      = -(t : ℂ) * ((latticeNorm k : ℝ) : ℂ) ^ 2 * W k * f0hat (t • latticeToEuclidean k) := rfl

/-- The kernel's modulus, for `t ≥ 0`: `|K(t,k)| = t|k|²‖Ŵ(k)‖‖f̂⁰(kt)‖`. -/
theorem norm_kernP10 (W : LatticeVec d → ℂ) (f0hat : EuclideanSpace ℝ (Fin d) → ℂ)
    {t : ℝ} (ht : 0 ≤ t) (k : LatticeVec d) :
    ‖kernP10 W f0hat t k‖
      = t * latticeNorm k ^ 2 * ‖W k‖ * ‖f0hat (t • latticeToEuclidean k)‖ := by
  rw [kernP10_def, norm_mul, norm_mul, norm_mul, norm_neg, norm_pow]
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht, abs_of_nonneg (latticeNorm_nonneg k)]

/-- The kernel vanishes identically at the zero mode: `|0|² = 0`. Needed only so that the
measurability clause of `ass:P10a-resolvent` — which `prop:P10-volterra` consumes at **every**
`k` — can be stated without a `k ≠ 0` side condition. -/
theorem kernP10_zero_mode (W : LatticeVec d → ℂ) (f0hat : EuclideanSpace ℝ (Fin d) → ℂ)
    (t : ℝ) : kernP10 W f0hat t (0 : LatticeVec d) = 0 := by
  rw [kernP10_def, latticeNorm_zero]
  simp

/-- **The measurability of each mode slice of the kernel.** `t ↦ t • latticeToEuclidean k` is
continuous, so the composition with `f̂⁰` is measurable as soon as `f̂⁰` is.

Faithfulness: the source leaves measurability of `f̂⁰` implicit — in writing its convolution
integrals, and in `ass:P10a-resolvent`'s own "measurable in `t` for each `k`" clause. -/
theorem measurable_kernP10 (W : LatticeVec d → ℂ) {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf0m : Measurable f0hat) (k : LatticeVec d) :
    Measurable fun t : ℝ => kernP10 W f0hat t k := by
  have h1 : Measurable fun t : ℝ => -(t : ℂ) * ((latticeNorm k : ℝ) : ℂ) ^ 2 * W k :=
    ((Complex.measurable_ofReal.neg).mul measurable_const).mul measurable_const
  have h2 : Measurable fun t : ℝ => f0hat (t • latticeToEuclidean k) :=
    hf0m.comp ((continuous_id.smul continuous_const).measurable)
  exact h1.mul h2

/-! ## `lem:P10a-majorant` at a general split (`rem:P10a-sharp-remark`) -/

/-- **The majorant constant at a general split** `λ₀ = μ + ν`:
`κ(μ) = C_WC_{f⁰}/(eμ)` (`rem:P10a-sharp-remark`). At `μ = λ₀/2` this is `kappa0`. -/
noncomputable def kappaSplit (C_W C_f0 mu : ℝ) : ℝ := C_W * C_f0 / (Real.exp 1 * mu)

theorem kappaSplit_def (C_W C_f0 mu : ℝ) :
    kappaSplit C_W C_f0 mu = C_W * C_f0 / (Real.exp 1 * mu) := rfl

theorem kappaSplit_nonneg {C_W C_f0 mu : ℝ} (hC_W : 0 ≤ C_W) (hC_f0 : 0 ≤ C_f0)
    (hmu : 0 < mu) : 0 ≤ kappaSplit C_W C_f0 mu := by
  rw [kappaSplit_def]
  have hden : (0 : ℝ) < Real.exp 1 * mu := mul_pos (Real.exp_pos 1) hmu
  exact div_nonneg (mul_nonneg hC_W hC_f0) hden.le

/-- **`lem:P10a-majorant` at the general split `λ₀ = μ + ν` of `rem:P10a-sharp-remark`.**
Under `ass:P00-potential` (`hW`) and `ass:P10a-analytic` (`hf0`), for every `k ≠ 0` and `t ≥ 0`,

`‖K(t,k)‖ ≤ (C_WC_{f⁰}/(eμ))·|k|^{-1}·e^{-ν|k|t}`.

Route (the source's, with its one false justification line repaired — see the module docstring):
`‖η‖ = ‖t • k‖ = t|k|`; then `|k|²·|k|^{-(1+γ_W)} = |k|^{1−γ_W} ≤ 1` because `1 ≤ |k|` and
`1 − γ_W ≤ 0`; then `t e^{-λ₀|k|t} = (t e^{-μ|k|t})e^{-ν|k|t} ≤ (eμ|k|)^{-1}e^{-ν|k|t}` by
`GevreyScalarInequalities.mul_exp_neg_le` at `c = μ|k| > 0`, which is where the single surviving
`|k|^{-1}` comes from.

Regime: `γ_W ≥ 1`, `μ > 0` with `μ + ν = λ₀`, `k ≠ 0`, `t ≥ 0`. No smallness hypothesis, and —
**stronger than `rem:P10a-sharp-remark`, which states the split with `μ, ν > 0`** — no sign
hypothesis on `ν`: the inequality itself never uses one. `ν > 0` is what makes the right-hand side
*decay*, and it is consumed only downstream, in `resDecay_perturbativeRes`. -/
theorem norm_kernP10_le_split {W : LatticeVec d → ℂ} {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    {C_W gammaW lam0 C_f0 mu nu : ℝ} (hC_W : 0 ≤ C_W) (hgammaW : 1 ≤ gammaW) (hC_f0 : 0 ≤ C_f0)
    (hmu : 0 < mu) (hsplit : mu + nu = lam0)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gammaW)))
    (hf0 : ∀ η : EuclideanSpace ℝ (Fin d), ‖f0hat η‖ ≤ C_f0 * Real.exp (-(lam0 * ‖η‖)))
    {k : LatticeVec d} (hk : k ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖kernP10 W f0hat t k‖
      ≤ kappaSplit C_W C_f0 mu * (latticeNorm k)⁻¹ * Real.exp (-(nu * latticeNorm k * t)) := by
  have hkap1 : (1 : ℝ) ≤ latticeNorm k := one_le_latticeNorm hk
  have hkap0 : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le zero_lt_one hkap1
  have heta : ‖t • latticeToEuclidean k‖ = t * latticeNorm k := by
    rw [norm_smul_latticeToEuclidean, abs_of_nonneg ht]
  have hA : (0 : ℝ) ≤ t * latticeNorm k ^ 2 := mul_nonneg ht (pow_two_nonneg _)
  have hWk : ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gammaW)) := hW k hk
  have hf0k : ‖f0hat (t • latticeToEuclidean k)‖
      ≤ C_f0 * Real.exp (-(lam0 * (t * latticeNorm k))) := by
    have h := hf0 (t • latticeToEuclidean k)
    rwa [heta] at h
  -- `|k|² · |k|^{-(1+γ_W)} = |k|^{1−γ_W}`, the single crossing of the `npow`/`rpow` seam
  have hrpow : latticeNorm k ^ 2 * latticeNorm k ^ (-(1 + gammaW))
      = latticeNorm k ^ (1 - gammaW) := by
    rw [show (latticeNorm k ^ 2 : ℝ) = latticeNorm k ^ (2 : ℝ) by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    rw [← Real.rpow_add hkap0]
    ring_nf
  have hrpow_le : latticeNorm k ^ (1 - gammaW) ≤ (1 : ℝ) :=
    Real.rpow_le_one_of_one_le_of_nonpos hkap1 (by linarith)
  have hrpow_nn : (0 : ℝ) ≤ latticeNorm k ^ (1 - gammaW) := Real.rpow_nonneg hkap0.le _
  -- the sup bound `t e^{-μ|k|t} ≤ (eμ|k|)^{-1}`
  have hmukap : (0 : ℝ) < mu * latticeNorm k := mul_pos hmu hkap0
  have hsup : t * Real.exp (-(mu * latticeNorm k * t))
      ≤ (Real.exp 1 * (mu * latticeNorm k))⁻¹ :=
    GevreyScalarInequalities.mul_exp_neg_le hmukap ht
  have hexpsplit : Real.exp (-(lam0 * (t * latticeNorm k)))
      = Real.exp (-(mu * latticeNorm k * t)) * Real.exp (-(nu * latticeNorm k * t)) := by
    rw [← Real.exp_add]; congr 1; rw [← hsplit]; ring
  have hCC : (0 : ℝ) ≤ C_W * C_f0 := mul_nonneg hC_W hC_f0
  calc ‖kernP10 W f0hat t k‖
      = t * latticeNorm k ^ 2 * ‖W k‖ * ‖f0hat (t • latticeToEuclidean k)‖ :=
        norm_kernP10 W f0hat ht k
    _ ≤ t * latticeNorm k ^ 2 * (C_W * latticeNorm k ^ (-(1 + gammaW)))
        * (C_f0 * Real.exp (-(lam0 * (t * latticeNorm k)))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hWk hA) hf0k (norm_nonneg _) ?_
          exact mul_nonneg hA (mul_nonneg hC_W (Real.rpow_nonneg hkap0.le _))
    _ = C_W * C_f0 * (latticeNorm k ^ 2 * latticeNorm k ^ (-(1 + gammaW)))
        * (t * (Real.exp (-(mu * latticeNorm k * t))
            * Real.exp (-(nu * latticeNorm k * t)))) := by
          rw [hexpsplit]; ring
    _ = C_W * C_f0 * latticeNorm k ^ (1 - gammaW)
        * ((t * Real.exp (-(mu * latticeNorm k * t)))
            * Real.exp (-(nu * latticeNorm k * t))) := by
          rw [hrpow]; ring
    _ ≤ C_W * C_f0 * 1 * ((Real.exp 1 * (mu * latticeNorm k))⁻¹
        * Real.exp (-(nu * latticeNorm k * t))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le hCC)
            (mul_le_mul_of_nonneg_right hsup (Real.exp_pos _).le)
            (mul_nonneg (mul_nonneg ht (Real.exp_pos _).le) (Real.exp_pos _).le) ?_
          simpa using hCC
    _ = kappaSplit C_W C_f0 mu * (latticeNorm k)⁻¹
        * Real.exp (-(nu * latticeNorm k * t)) := by
          rw [kappaSplit_def]
          have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          field_simp

/-! ## `eq:P10a-majorant` — the `μ = ν = λ₀/2` corollary -/

/-- **`eq:P10a-majorant`'s constant** `κ₀ = 2C_WC_{f⁰}/(eλ₀)`, i.e. `kappaSplit` at `μ = λ₀/2`. -/
noncomputable def kappa0 (C_W C_f0 lam0 : ℝ) : ℝ := 2 * C_W * C_f0 / (Real.exp 1 * lam0)

theorem kappa0_def (C_W C_f0 lam0 : ℝ) :
    kappa0 C_W C_f0 lam0 = 2 * C_W * C_f0 / (Real.exp 1 * lam0) := rfl

theorem kappa0_nonneg {C_W C_f0 lam0 : ℝ} (hC_W : 0 ≤ C_W) (hC_f0 : 0 ≤ C_f0)
    (hlam0 : 0 < lam0) : 0 ≤ kappa0 C_W C_f0 lam0 := by
  rw [kappa0_def]
  have hden : (0 : ℝ) < Real.exp 1 * lam0 := mul_pos (Real.exp_pos 1) hlam0
  exact div_nonneg (by nlinarith) hden.le

/-- `κ(λ₀/2) = κ₀`: the general split specializes to the source's own constant. -/
theorem kappaSplit_half (C_W C_f0 : ℝ) {lam0 : ℝ} (hlam0 : 0 < lam0) :
    kappaSplit C_W C_f0 (lam0 / 2) = kappa0 C_W C_f0 lam0 := by
  rw [kappaSplit_def, kappa0_def]
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  field_simp

/-- **`lem:P10a-majorant` / `eq:P10a-majorant`**, the source's own statement: at the equal split
`μ = ν = λ₀/2`,

`‖K(t,k)‖ ≤ κ₀·|k|^{-1}·e^{-(λ₀/2)|k|t)`,  `κ₀ = 2C_WC_{f⁰}/(eλ₀)`.

The `μ = λ₀/2` instance of `norm_kernP10_le_split`, via `kappaSplit_half`. -/
theorem norm_kernP10_le {W : LatticeVec d → ℂ} {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    {C_W gammaW lam0 C_f0 : ℝ} (hC_W : 0 ≤ C_W) (hgammaW : 1 ≤ gammaW) (hC_f0 : 0 ≤ C_f0)
    (hlam0 : 0 < lam0)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gammaW)))
    (hf0 : ∀ η : EuclideanSpace ℝ (Fin d), ‖f0hat η‖ ≤ C_f0 * Real.exp (-(lam0 * ‖η‖)))
    {k : LatticeVec d} (hk : k ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖kernP10 W f0hat t k‖
      ≤ kappa0 C_W C_f0 lam0 * (latticeNorm k)⁻¹
        * Real.exp (-(lam0 / 2 * latticeNorm k * t)) := by
  have h := norm_kernP10_le_split (mu := lam0 / 2) (nu := lam0 / 2) hC_W hgammaW hC_f0
    (by linarith) (by ring) hW hf0 hk ht
  rwa [kappaSplit_half C_W C_f0 hlam0] at h

/-! ## `rem:P10a-sharp-remark` — the split `μ = λ₀/2` maximizes the threshold -/

/-- **`rem:P10a-sharp-remark`, the bare scalar half.**
`μ(λ₀−μ) ≤ λ₀²/4` for every real `μ` — the completed square `μ(λ₀−μ) = λ₀²/4 − (μ−λ₀/2)²`
(sympy residual `0`, `sec:P10a-machine` S4). The equality case at `μ = λ₀/2` is visible in this
proof but is not a separate conjunct of the statement.

**This is not `eq:P10a-general-threshold`.** The remark's actual quantitative content is that
`C_WC_{f⁰} < eμν = eμ(λ₀−μ)` is the threshold a *general-split* existence theorem would need, and
that `μ = λ₀/2` maximizes it — but no such general-split existence theorem is proved here:
`norm_kernP10_le_split` is unconditional and carries no threshold, and the only `ResDecay`
theorem, `resDecay_perturbativeRes`, is proved at `μ = ν = λ₀/2` only. So the connection between
this inequality and `eq:P10a-star` is mathematical commentary, not something the Lean states;
`split_le_quarter` formalizes only the scalar AM–GM fact itself (found at the P10a audit). -/
theorem split_le_quarter {lam0 mu : ℝ} : mu * (lam0 - mu) ≤ lam0 ^ 2 / 4 := by
  nlinarith [sq_nonneg (mu - lam0 / 2)]

/-! ## Layer 3 — the two clauses of `ass:P10a-resolvent`, at the P10 kernel -/

/-- **`eq:P10a-neumann` at the P10 kernel.** The perturbative resolvent: the Neumann series of
`Perturbative/Neumann.lean`, run mode by mode against `kernP10`. -/
noncomputable def perturbativeRes (W : LatticeVec d → ℂ)
    (f0hat : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ → LatticeVec d → ℂ :=
  fun t k => neumannSum (fun s => kernP10 W f0hat s k) t

theorem perturbativeRes_def (W : LatticeVec d → ℂ) (f0hat : EuclideanSpace ℝ (Fin d) → ℂ)
    (t : ℝ) (k : LatticeVec d) :
    perturbativeRes W f0hat t k = neumannSum (fun s => kernP10 W f0hat s k) t := rfl

/-- Every mode slice of the perturbative resolvent is measurable — including the zero mode, where
the kernel vanishes identically (`kernP10_zero_mode`) and the majorant may be taken to be `0`.

This is the measurability clause of `ass:P10a-resolvent`, and it is what `volterra_solve`
consumes as `hRmeas` (at **every** `k`, hence the zero-mode case). -/
theorem measurable_perturbativeRes {W : LatticeVec d → ℂ}
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} {C_W gammaW lam0 C_f0 : ℝ}
    (hC_W : 0 ≤ C_W) (hgammaW : 1 ≤ gammaW) (hC_f0 : 0 ≤ C_f0) (hlam0 : 0 < lam0)
    (hf0m : Measurable f0hat)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gammaW)))
    (hf0 : ∀ η : EuclideanSpace ℝ (Fin d), ‖f0hat η‖ ≤ C_f0 * Real.exp (-(lam0 * ‖η‖)))
    (k : LatticeVec d) : Measurable fun t : ℝ => perturbativeRes W f0hat t k := by
  by_cases hk : k = 0
  · subst hk
    refine measurable_neumannSum (β := 0) (α := 0) (measurable_kernP10 W hf0m 0) le_rfl ?_
    intro t _
    rw [kernP10_zero_mode]
    simp
  · have hkap0 : (0 : ℝ) < latticeNorm k := latticeNorm_pos hk
    refine measurable_neumannSum
      (β := kappa0 C_W C_f0 lam0 * (latticeNorm k)⁻¹) (α := lam0 / 2 * latticeNorm k)
      (measurable_kernP10 W hf0m k)
      (mul_nonneg (kappa0_nonneg hC_W hC_f0 hlam0) (inv_nonneg.mpr hkap0.le)) ?_
    intro t ht
    exact norm_kernP10_le hC_W hgammaW hC_f0 hlam0 hW hf0 hk ht

/-- **`it:P10a-Rident` = `ass:P10a-resolvent`(ii) / `eq:P10a-resolvent-identity`**, i.e.
`thm:P10a-existence` Steps 1–2 at the P10 kernel:

`R(t,k) = K(t,k) + ∫_0^t R(t−τ,k)K(τ,k) dτ`.

**Uses no smallness hypothesis** (`rem:P10a-where-small`) — only the majorant. The abstract
identity `neumannSum_ident` holds at *every* `t ≥ 0`, which is strictly stronger than the a.e.
form `ResIdent` asks for; the a.e. statement is recovered by `ae_restrict_iff'`. -/
theorem resIdent_perturbativeRes {W : LatticeVec d → ℂ}
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} {C_W gammaW lam0 C_f0 mu nu : ℝ}
    (hC_W : 0 ≤ C_W) (hgammaW : 1 ≤ gammaW) (hC_f0 : 0 ≤ C_f0) (hmu : 0 < mu)
    (hsplit : mu + nu = lam0) (hf0m : Measurable f0hat)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gammaW)))
    (hf0 : ∀ η : EuclideanSpace ℝ (Fin d), ‖f0hat η‖ ≤ C_f0 * Real.exp (-(lam0 * ‖η‖))) :
    ResIdent (kernP10 W f0hat) (perturbativeRes W f0hat) := by
  intro k hk
  have hkap0 : (0 : ℝ) < latticeNorm k := latticeNorm_pos hk
  have hbeta : (0 : ℝ) ≤ kappaSplit C_W C_f0 mu * (latticeNorm k)⁻¹ :=
    mul_nonneg (kappaSplit_nonneg hC_W hC_f0 hmu) (inv_nonneg.mpr hkap0.le)
  have hKb : ∀ t : ℝ, 0 ≤ t → ‖kernP10 W f0hat t k‖
      ≤ kappaSplit C_W C_f0 mu * (latticeNorm k)⁻¹
        * Real.exp (-(nu * latticeNorm k * t)) :=
    fun t ht => norm_kernP10_le_split hC_W hgammaW hC_f0 hmu hsplit hW hf0 hk ht
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
  exact neumannSum_ident (measurable_kernP10 W hf0m k) hbeta hKb (le_of_lt ht)

/-! ## `eq:P10a-CRgamma` / `eq:P10a-star` -/

/-- **`eq:P10a-CRgamma`.** The resolvent's decay rate `γ = μ − κ₀ = λ₀/2 − 2C_WC_{f⁰}/(eλ₀)`. -/
noncomputable def gammaRes (C_W C_f0 lam0 : ℝ) : ℝ :=
  lam0 / 2 - 2 * C_W * C_f0 / (Real.exp 1 * lam0)

theorem gammaRes_def (C_W C_f0 lam0 : ℝ) :
    gammaRes C_W C_f0 lam0 = lam0 / 2 - 2 * C_W * C_f0 / (Real.exp 1 * lam0) := rfl

theorem gammaRes_eq_sub (C_W C_f0 lam0 : ℝ) :
    gammaRes C_W C_f0 lam0 = lam0 / 2 - kappa0 C_W C_f0 lam0 := rfl

/-- **`eq:P10a-star` ⇒ `γ > 0`.** Under the smallness threshold `C_WC_{f⁰} < eλ₀²/4`, the decay
rate `eq:P10a-CRgamma` is strictly positive — the identity `4eλ₀γ = 2(eλ₀² − 4C_WC_{f⁰})`
(sympy residual `0`, `sec:P10a-machine` S3). -/
theorem gammaRes_pos {C_W C_f0 lam0 : ℝ} (hlam0 : 0 < lam0)
    (hstar : C_W * C_f0 < Real.exp 1 * lam0 ^ 2 / 4) : 0 < gammaRes C_W C_f0 lam0 := by
  rw [gammaRes_def]
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [sub_pos, div_lt_iff₀ (mul_pos he hlam0)]
  nlinarith [hstar, hlam0, he]

/-- **`it:P10a-Rdecay` = `ass:P10a-resolvent`(i) / `thm:P10a-existence` Step 3.**

`‖R(t,k)‖ ≤ κ₀|k|^{-1}e^{-γ|k|t}` for every `t ≥ 0` and every `k ≠ 0`, with `C_R = κ₀` and
`γ = gammaRes` — **uniformly in `k`**, since neither constant depends on `k`
(`ass:P10a-resolvent`'s own "uniformly, since `γ` does not depend on `k`"; the constants are bound
outside the `∀ k` of `ResDecay`).

Route: `norm_neumannSum_le` gives `‖R‖ ≤ βe^{(β−α)t}` at `β = κ₀|k|^{-1}`, `α = (λ₀/2)|k|`; then
`α − β = (λ₀/2)|k| − κ₀|k|^{-1} ≥ (λ₀/2 − κ₀)|k| = γ|k|` using `|k|^{-1} ≤ |k|` for `1 ≤ |k|`.

Note the **absence of `eq:P10a-star`**: the inequality above is valid for any sign of `γ`.
Smallness is what makes `γ` positive, i.e. what makes this a *decay* statement, and that is
`gammaRes_pos`, stated separately. -/
theorem resDecay_perturbativeRes {W : LatticeVec d → ℂ}
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} {C_W gammaW lam0 C_f0 : ℝ}
    (hC_W : 0 ≤ C_W) (hgammaW : 1 ≤ gammaW) (hC_f0 : 0 ≤ C_f0) (hlam0 : 0 < lam0)
    (hf0m : Measurable f0hat)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gammaW)))
    (hf0 : ∀ η : EuclideanSpace ℝ (Fin d), ‖f0hat η‖ ≤ C_f0 * Real.exp (-(lam0 * ‖η‖))) :
    ResDecay (perturbativeRes W f0hat) (kappa0 C_W C_f0 lam0) (gammaRes C_W C_f0 lam0) := by
  intro k hk t ht
  have hkap1 : (1 : ℝ) ≤ latticeNorm k := one_le_latticeNorm hk
  have hkap0 : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le zero_lt_one hkap1
  have hk0nn : (0 : ℝ) ≤ kappa0 C_W C_f0 lam0 := kappa0_nonneg hC_W hC_f0 hlam0
  have hbeta : (0 : ℝ) ≤ kappa0 C_W C_f0 lam0 * (latticeNorm k)⁻¹ :=
    mul_nonneg hk0nn (inv_nonneg.mpr hkap0.le)
  have hKb : ∀ s : ℝ, 0 ≤ s → ‖kernP10 W f0hat s k‖
      ≤ kappa0 C_W C_f0 lam0 * (latticeNorm k)⁻¹
        * Real.exp (-(lam0 / 2 * latticeNorm k * s)) :=
    fun s hs => norm_kernP10_le hC_W hgammaW hC_f0 hlam0 hW hf0 hk hs
  have hraw := norm_neumannSum_le (measurable_kernP10 W hf0m k) hbeta hKb ht
  -- `α − β ≥ γ|k|`, i.e. `|k|^{-1} ≤ |k|`
  have hinv1 : (latticeNorm k)⁻¹ ≤ 1 := by
    have h := one_div_le_one_div_of_le zero_lt_one hkap1
    simpa using h
  have hinv : (latticeNorm k)⁻¹ ≤ latticeNorm k := hinv1.trans hkap1
  have hstep : kappa0 C_W C_f0 lam0 * (latticeNorm k)⁻¹ - lam0 / 2 * latticeNorm k
      ≤ -(gammaRes C_W C_f0 lam0 * latticeNorm k) := by
    have h1 : kappa0 C_W C_f0 lam0 * (latticeNorm k)⁻¹
        ≤ kappa0 C_W C_f0 lam0 * latticeNorm k :=
      mul_le_mul_of_nonneg_left hinv hk0nn
    rw [gammaRes_eq_sub]
    nlinarith [h1]
  refine hraw.trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hbeta
  nlinarith [mul_le_mul_of_nonneg_right hstep ht]

/-! ## `thm:P10a-existence` — the capstone -/

/-- **`thm:P10a-existence`.** Under `ass:P00-potential` (`hW`), `ass:P10a-analytic` (`hf0`) and
the smallness threshold `eq:P10a-star`, **`ass:P10a-resolvent` holds** — with the explicit
constants `eq:P10a-CRgamma`, `C_R = κ₀ = 2C_WC_{f⁰}/(eλ₀)` and
`γ = λ₀/2 − 2C_WC_{f⁰}/(eλ₀) > 0`.

Constants uniform-by-type: `C_R` and `γ` are bound **before** the `∀ k` inside `ResDecay`, exactly
as `ass:P10a-resolvent` requires ("uniformly, since `γ` does not depend on `k`").

Faithfulness: this adds the measurability hypothesis `Measurable f̂⁰`, which the source leaves
implicit in writing its convolution integrals. The positivity conjunct `0 < γ` is stated here
rather than left to `gammaRes_pos`, so that the conclusion is literally the source's
"there are `C_R ∈ (0,∞)`, `γ ∈ (0,∞)` and a function `R` …". -/
theorem thm_P10a_existence {W : LatticeVec d → ℂ} {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    {C_W gammaW lam0 C_f0 : ℝ} (hC_W : 0 ≤ C_W) (hgammaW : 1 ≤ gammaW) (hC_f0 : 0 ≤ C_f0)
    (hlam0 : 0 < lam0) (hf0m : Measurable f0hat)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gammaW)))
    (hf0 : ∀ η : EuclideanSpace ℝ (Fin d), ‖f0hat η‖ ≤ C_f0 * Real.exp (-(lam0 * ‖η‖)))
    (hstar : C_W * C_f0 < Real.exp 1 * lam0 ^ 2 / 4) :
    ∃ Res : ℝ → LatticeVec d → ℂ,
      (∀ k : LatticeVec d, Measurable fun t => Res t k)
        ∧ 0 < gammaRes C_W C_f0 lam0
        ∧ ResDecay Res (kappa0 C_W C_f0 lam0) (gammaRes C_W C_f0 lam0)
        ∧ ResIdent (kernP10 W f0hat) Res :=
  ⟨perturbativeRes W f0hat,
    measurable_perturbativeRes hC_W hgammaW hC_f0 hlam0 hf0m hW hf0,
    gammaRes_pos hlam0 hstar,
    resDecay_perturbativeRes hC_W hgammaW hC_f0 hlam0 hf0m hW hf0,
    resIdent_perturbativeRes (mu := lam0 / 2) (nu := lam0 / 2) hC_W hgammaW hC_f0
      (by linarith) (by ring) hf0m hW hf0⟩

/-! ## `cor:P10a-closes-entry` — the consumer -/

/-- **`cor:P10a-closes-entry`.** `prop:P10-volterra` (`Reduction.volterra_solve`) with its three
resolvent hypotheses **discharged**: no `ass:P10-resolvent` remains, only `ass:P00-potential`,
`ass:P10a-analytic`, measurability of `f̂⁰` and the threshold `eq:P10a-star`.

Faithfulness: only `prop:P10-volterra` is restated unconditionally here. Every other landed
P10–P15 theorem that takes `ResDecay`/`ResIdent` as a hypothesis still carries it; those are not
rewired in this packet (`_formalization/deferrals.yaml#MATH-P10a-downstream-unconditional`). -/
theorem volterra_solve_perturbative (T : ℝ) (hT : 0 < T) {W : LatticeVec d → ℂ}
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} {C_W gammaW lam0 C_f0 : ℝ}
    (hC_W : 0 ≤ C_W) (hgammaW : 1 ≤ gammaW) (hC_f0 : 0 ≤ C_f0) (hlam0 : 0 < lam0)
    (hf0m : Measurable f0hat)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gammaW)))
    (hf0 : ∀ η : EuclideanSpace ℝ (Fin d), ‖f0hat η‖ ≤ C_f0 * Real.exp (-(lam0 * ‖η‖)))
    {rho H : ℝ → LatticeVec d → ℂ}
    (hK : ∀ k : LatticeVec d, k ≠ 0 →
      IntegrableOn (fun t => kernP10 W f0hat t k) (Set.Ioc 0 T))
    (hrho : ∀ k : LatticeVec d, k ≠ 0 → IntegrableOn (fun t => rho t k) (Set.Ioc 0 T))
    (hHint : ∀ k : LatticeVec d, k ≠ 0 → IntegrableOn (fun t => H t k) (Set.Ioc 0 T))
    (hvolt : ∀ k : LatticeVec d, k ≠ 0 → ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      rho t k = H t k + ∫ τ in Set.Ioc (0 : ℝ) t, kernP10 W f0hat (t - τ) k * rho τ k) :
    ∀ k : LatticeVec d, k ≠ 0 → ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      rho t k = H t k + resConv (perturbativeRes W f0hat) H t k :=
  volterra_solve T hT
    (resDecay_perturbativeRes hC_W hgammaW hC_f0 hlam0 hf0m hW hf0)
    (measurable_perturbativeRes hC_W hgammaW hC_f0 hlam0 hf0m hW hf0)
    (resIdent_perturbativeRes (mu := lam0 / 2) (nu := lam0 / 2) hC_W hgammaW hC_f0
      (by linarith) (by ring) hf0m hW hf0)
    hK hrho hHint hvolt

end Volterra.Resolvent
