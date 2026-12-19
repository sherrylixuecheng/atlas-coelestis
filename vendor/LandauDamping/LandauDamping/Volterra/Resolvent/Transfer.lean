import LandauDamping.Volterra.Resolvent.Scalars
import LandauDamping.Volterra.Resolvent.Weights

/-!
# The resolvent hypothesis and the kernel majorization (P10 Layer B.3)

`ass:P10-resolvent`(i), `def:P10-M`, `eq:P10-C0`, `lem:P10-kernel-major`.

* `ResDecay Res C_R gamma` — the decay half of `ass:P10-resolvent`:
  `‖R(t,k)‖ ≤ C_R|k|^{-1}e^{-γ|k|t}` for `t ≥ 0` and **`k ≠ 0`**.
* `C0 P C_R gamma` — `eq:P10-C0`, `C₀ = C_R·e^{Λ_*}·C₁·C₂` with `Λ_* = Λ(λ̄,γ/2,s)`
  (`eq:P10-Lstar`), `C₁ = P(σ,γ/4)`, `C₂ = P(b,γ/8)` (`eq:P10-C1C2`).
* `transportedKernel P Res t τ k` — `eq:P10-M`, the weight-transported kernel
  `⟨t⟩^b𝒜(t,k,kt) / (⟨τ⟩^b𝒜(τ,k,kτ)) · ‖R(t−τ,k)‖`.
* `transportedKernel_le` — `eq:P10-major`:
  `𝓜(t,τ,k) ≤ C₀|k|^{-1}e^{-(γ/8)|k|(t−τ)}`, i.e. the transported kernel is dominated by a
  **pure convolution kernel** — a function of `t − τ` alone.

## Where each hypothesis is spent (`rem:P10-ledger`)

`s < 1`: once, inside `GevreyScalarInequalities.gevrey_poly_budget_le`'s Gevrey step, and sharply
(`rem:P10-s-sharp`: at `s = 1` the bound is conditional on `λ̄ ≤ γ/2` and otherwise false uniformly
in `T`). `k ≠ 0`: through `CylinderFourier.one_le_latticeNorm`, to get `t−τ ≤ |k|(t−τ)`; the
statement is **false** on `ℝ^d` (`rem:P10-Rd`, flag F4: the row supremum of `eq:P10-major` is
`≳ |k|^{-2}`, unbounded as `|k| → 0`). `λ` nonincreasing: only inside
`streamSymbolA_ratio_le`. `σ ≥ 0`, `b ≥ 0`, `γ > 0`: the budget split.

## The constant's dependence

`C0 P C_R gamma` depends only on `(C_R, γ, s, σ, b, λ(0))`: **not** on `k`, `t`, `τ`, `T`, `ε` or
`d`, and not on `λ` beyond the single number `λ̄ = λ(0)`. That is read off the definition, and it is
the property `rem:P10-Tfree` says the bootstrap consumes.

`0 ≤ C_R` is **not** a hypothesis: it follows from `ResDecay` itself at `t = 0` and any `k ≠ 0`
(`ResDecay.const_nonneg`), since a norm is nonnegative and `|k|^{-1} > 0`.

## Why this cannot be routed through the landed Gaussian-kernel chain

`Volterra.K0maj_control` has the same *shape* for the `ModelKernelBound` kernel, but
`ModelKernelBound K C* a* δ` forces `K 0 k = 0` while `ass:P10-resolvent`(i) permits and the witness
`eq:P10-witness` requires `R(0,k) = |k|^{-1} ≠ 0`; and the two decays are incomparable in `t`
(Gaussian wins at large `t`, exponential at small `t`). See `Solve.lean`'s docstring and the
blueprint's finding F-Kernel.
-/

open MeasureTheory CylinderFourier PeriodicBox

namespace Volterra.Resolvent

open LandauDamping GevreyScalarInequalities

variable {d : ℕ}

/-! ## `ass:P10-resolvent`(i) -/

/-- **`ass:P10-resolvent`(i) / `eq:P10-Rbound-verbatim`.** The resolvent decay hypothesis:
`‖R(t,k)‖ ≤ C_R·|k|^{-1}·e^{-γ|k|t}` for every `t ≥ 0` and every **nonzero** mode `k`.

The zero mode is excluded, exactly as in the source (`ass:P10-resolvent` is stated over `kstar`).

*This docstring used to continue: "Under the ALL-MODES convention this repository uses for
`LandauDamping.Rho_eps`, the `k = 0` mode of the Volterra equation is handled separately by the
hypothesis `R(·,0) = 0`."* **That convention is gone (2026-08-15, P14 repair R2):** `Rho_eps` is
indexed by `kstar` too, so no separate treatment of `k = 0` is needed anywhere downstream. The
reason it was harmless remains on the record — `def:P10-Kern`'s
`K(t,0) = -t·|0|²·Ŵ(0)·f̂⁰(0) = 0` and `FieldTrace.fieldCoeff` vanishes at the zero mode, so that
mode reads `ρ̂(t,0) = H(t,0)` and passes through with constant `1` — and it is part of the
evidence that the punctured index set is the right one. -/
def ResDecay (Res : ℝ → LatticeVec d → ℂ) (C_R gamma : ℝ) : Prop :=
  ∀ k : LatticeVec d, k ≠ 0 → ∀ t : ℝ, 0 ≤ t →
    ‖Res t k‖ ≤ C_R * (latticeNorm k)⁻¹ * Real.exp (-(gamma * latticeNorm k * t))

/-- `ResDecay` forces `0 ≤ C_R`, so the source's `C_R ∈ (0,∞)` never has to be carried as a
hypothesis. Evaluate the bound at `t = 0` (where the exponential is `1`) and multiply by
`|k| > 0`. -/
theorem ResDecay.const_nonneg {Res : ℝ → LatticeVec d → ℂ} {C_R gamma : ℝ}
    (hRd : ResDecay Res C_R gamma) {k : LatticeVec d} (hk : k ≠ 0) : 0 ≤ C_R := by
  have hκ1 : (1 : ℝ) ≤ latticeNorm k := one_le_latticeNorm hk
  have hκpos : (0 : ℝ) < latticeNorm k := by linarith
  have h := hRd k hk 0 le_rfl
  have h0 : (0 : ℝ) ≤ C_R * (latticeNorm k)⁻¹ * Real.exp (-(gamma * latticeNorm k * 0)) :=
    le_trans (norm_nonneg _) h
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at h0
  have h1 := mul_le_mul_of_nonneg_right h0 hκpos.le
  rwa [zero_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt hκpos), mul_one] at h1

/-! ## `eq:P10-C0` -/

/-- **`eq:P10-C0`.** `C₀ = C_R·e^{Λ_*}·C₁·C₂` with `Λ_* = Λ(λ̄,γ/2,s)` (`eq:P10-Lstar`),
`C₁ = P(σ,γ/4)` and `C₂ = P(b,γ/8)` (`eq:P10-C1C2`).

Depends only on `(C_R, γ, s, σ, b, λ(0))`; in particular on `λ` only through `λ(0)`, which is why
P10 is unaffected by a later change of Gevrey radius (flag F5,
`_formalization/deferrals.yaml#DEC-10`). `C₁` and `C₂` are explicit **upper bounds** for the
corresponding suprema, not sharp constants (`rem:P10-P-not-sup`). -/
noncomputable def C0 (P : LDParameters d) (C_R gamma : ℝ) : ℝ :=
  C_R * Real.exp (supGevrey (lam P 0) (gamma / 2) P.s)
    * polyExpSupConst P.sigma (gamma / 4) * polyExpSupConst P.b (gamma / 8)

theorem C0_def (P : LDParameters d) (C_R gamma : ℝ) :
    C0 P C_R gamma = C_R * Real.exp (supGevrey (lam P 0) (gamma / 2) P.s)
      * polyExpSupConst P.sigma (gamma / 4) * polyExpSupConst P.b (gamma / 8) := rfl

/-- `0 ≤ C₀` whenever `0 ≤ C_R`: the remaining three factors are an exponential and two `max`s
with `1`. -/
theorem C0_nonneg (P : LDParameters d) {C_R gamma : ℝ} (hCR : 0 ≤ C_R) :
    0 ≤ C0 P C_R gamma := by
  rw [C0_def]
  have h1 := one_le_polyExpSupConst P.sigma (gamma / 4)
  have h2 := one_le_polyExpSupConst P.b (gamma / 8)
  have h3 := (Real.exp_pos (supGevrey (lam P 0) (gamma / 2) P.s)).le
  have h4 : 0 ≤ C_R * Real.exp (supGevrey (lam P 0) (gamma / 2) P.s) := mul_nonneg hCR h3
  have h5 : 0 ≤ C_R * Real.exp (supGevrey (lam P 0) (gamma / 2) P.s)
      * polyExpSupConst P.sigma (gamma / 4) := mul_nonneg h4 (by linarith)
  exact mul_nonneg h5 (by linarith)

/-! ## `def:P10-M` and `lem:P10-kernel-major` -/

/-- **`def:P10-M` / `eq:P10-M`.** The transported kernel
`𝓜(t,τ,k) = ⟨t⟩^b𝒜(t,k,kt)/(⟨τ⟩^b𝒜(τ,k,kτ))·‖R(t−τ,k)‖ ≥ 0`.

Regime: defined for all real `t, τ, k`; the majorization `transportedKernel_le` needs
`0 ≤ τ ≤ t` and `k ≠ 0`. The denominator is never zero (`jbr_rpow_mul_streamSymbolA_pos`). -/
noncomputable def transportedKernel (P : LDParameters d) (Res : ℝ → LatticeVec d → ℂ)
    (t τ : ℝ) (k : LatticeVec d) : ℝ :=
  (jbr t ^ P.b * streamSymbolA P t k) / (jbr τ ^ P.b * streamSymbolA P τ k) * ‖Res (t - τ) k‖

theorem transportedKernel_def (P : LDParameters d) (Res : ℝ → LatticeVec d → ℂ)
    (t τ : ℝ) (k : LatticeVec d) :
    transportedKernel P Res t τ k
      = (jbr t ^ P.b * streamSymbolA P t k) / (jbr τ ^ P.b * streamSymbolA P τ k)
        * ‖Res (t - τ) k‖ := rfl

/-- `0 ≤ 𝓜(t,τ,k)`: the ratio of two positive weights times a norm. -/
theorem transportedKernel_nonneg (P : LDParameters d) (Res : ℝ → LatticeVec d → ℂ)
    (t τ : ℝ) (k : LatticeVec d) : 0 ≤ transportedKernel P Res t τ k :=
  mul_nonneg
    (div_nonneg (jbr_rpow_mul_streamSymbolA_pos P t k).le
      (jbr_rpow_mul_streamSymbolA_pos P τ k).le)
    (norm_nonneg _)

/-- **`lem:P10-kernel-major` / `eq:P10-major`.** For `γ > 0`, a resolvent satisfying `ResDecay`,
`k ≠ 0` and `0 ≤ τ ≤ t`,

`𝓜(t,τ,k) ≤ C₀·|k|^{-1}·e^{-(γ/8)|k|(t−τ)}`,

with `C₀` of `eq:P10-C0`. The right-hand side is a function of `t − τ` alone (times a `k`-constant),
which is what turns the weighted resolvent operator into an unweighted causal convolution in
`thm:P10-resolvent-bound`.

Route: split `𝓜` into its three factors, bound them by `jbr_ratio_le` (`lem:P10-ratio-t`),
`streamSymbolA_ratio_le` (`lem:P10-ratio-A`) and `ResDecay`, then spend the exponential budget with
`GevreyScalarInequalities.gevrey_poly_budget_le` at `u = t−τ`, `x = |k|(t−τ)` — the two being
ordered `u ≤ x` exactly because `|k| ≥ 1`. -/
theorem transportedKernel_le (P : LDParameters d) {Res : ℝ → LatticeVec d → ℂ} {C_R gamma : ℝ}
    (hg : 0 < gamma) (hRd : ResDecay Res C_R gamma) {k : LatticeVec d} (hk : k ≠ 0)
    {t τ : ℝ} (hτ : 0 ≤ τ) (hτt : τ ≤ t) :
    transportedKernel P Res t τ k
      ≤ C0 P C_R gamma * (latticeNorm k)⁻¹
        * Real.exp (-(gamma / 8 * latticeNorm k * (t - τ))) := by
  have hCR : (0 : ℝ) ≤ C_R := hRd.const_nonneg hk
  have hκ1 : (1 : ℝ) ≤ latticeNorm k := one_le_latticeNorm hk
  have hκpos : (0 : ℝ) < latticeNorm k := by linarith
  have hb : (0 : ℝ) ≤ P.b := by linarith [P.hb]
  have hu0 : (0 : ℝ) ≤ t - τ := by linarith
  have hux : t - τ ≤ latticeNorm k * (t - τ) := by nlinarith
  -- the three factor bounds
  have hT : jbr t ^ P.b / jbr τ ^ P.b ≤ (1 + (t - τ)) ^ P.b := jbr_ratio_le hb hτ hτt
  have hA : streamSymbolA P t k / streamSymbolA P τ k
      ≤ Real.exp (lam P 0 * (latticeNorm k * (t - τ)) ^ P.s)
        * (1 + latticeNorm k * (t - τ)) ^ P.sigma := streamSymbolA_ratio_le P hτ hτt k
  have hRes : ‖Res (t - τ) k‖
      ≤ C_R * (latticeNorm k)⁻¹ * Real.exp (-(gamma * (latticeNorm k * (t - τ)))) := by
    have h := hRd k hk (t - τ) hu0
    rwa [show gamma * (latticeNorm k * (t - τ)) = gamma * latticeNorm k * (t - τ) by ring]
  -- nonnegativity of the intermediate factors
  have hnnT : (0 : ℝ) ≤ jbr t ^ P.b / jbr τ ^ P.b :=
    div_nonneg (Real.rpow_nonneg (jbr_pos t).le _) (Real.rpow_nonneg (jbr_pos τ).le _)
  have hnnA : (0 : ℝ) ≤ streamSymbolA P t k / streamSymbolA P τ k :=
    div_nonneg (streamSymbolA_pos P t k).le (streamSymbolA_pos P τ k).le
  have hnnT' : (0 : ℝ) ≤ (1 + (t - τ)) ^ P.b := Real.rpow_nonneg (by linarith) _
  have hnnA' : (0 : ℝ) ≤ Real.exp (lam P 0 * (latticeNorm k * (t - τ)) ^ P.s)
      * (1 + latticeNorm k * (t - τ)) ^ P.sigma :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by nlinarith) _)
  have hnnR' : (0 : ℝ) ≤ C_R * (latticeNorm k)⁻¹
      * Real.exp (-(gamma * (latticeNorm k * (t - τ)))) :=
    mul_nonneg (mul_nonneg hCR (inv_nonneg.mpr hκpos.le)) (Real.exp_pos _).le
  have hsplit : transportedKernel P Res t τ k
      = jbr t ^ P.b / jbr τ ^ P.b * (streamSymbolA P t k / streamSymbolA P τ k)
        * ‖Res (t - τ) k‖ := by
    rw [transportedKernel_def, div_mul_div_comm]
  -- the exponent identity that lets the retained factor be read in the source's spelling
  have hexpeq : Real.exp (-(gamma / 8 * (latticeNorm k * (t - τ))))
      = Real.exp (-(gamma / 8 * latticeNorm k * (t - τ))) := by
    rw [show gamma / 8 * (latticeNorm k * (t - τ)) = gamma / 8 * latticeNorm k * (t - τ) by ring]
  rw [hsplit, ← hexpeq, C0_def]
  calc jbr t ^ P.b / jbr τ ^ P.b * (streamSymbolA P t k / streamSymbolA P τ k)
        * ‖Res (t - τ) k‖
      ≤ (1 + (t - τ)) ^ P.b
          * (Real.exp (lam P 0 * (latticeNorm k * (t - τ)) ^ P.s)
              * (1 + latticeNorm k * (t - τ)) ^ P.sigma)
          * (C_R * (latticeNorm k)⁻¹
              * Real.exp (-(gamma * (latticeNorm k * (t - τ))))) :=
        mul_le_mul (mul_le_mul hT hA hnnA hnnT') hRes (norm_nonneg _)
          (mul_nonneg hnnT' hnnA')
    _ = C_R * (latticeNorm k)⁻¹
          * ((1 + (t - τ)) ^ P.b
              * (Real.exp (lam P 0 * (latticeNorm k * (t - τ)) ^ P.s)
                  * (1 + latticeNorm k * (t - τ)) ^ P.sigma)
              * Real.exp (-(gamma * (latticeNorm k * (t - τ))))) := by ring
    _ ≤ C_R * (latticeNorm k)⁻¹
          * (Real.exp (supGevrey (lam P 0) (gamma / 2) P.s)
              * polyExpSupConst P.sigma (gamma / 4) * polyExpSupConst P.b (gamma / 8)
              * Real.exp (-(gamma / 8 * (latticeNorm k * (t - τ))))) :=
        mul_le_mul_of_nonneg_left
          (gevrey_poly_budget_le (lam_pos P 0).le hg (s_pos P) (P.hs.trans_le P.hsstar)
            (sigma_nonneg P) hb hu0 hux)
          (mul_nonneg hCR (inv_nonneg.mpr hκpos.le))
    _ = C_R * Real.exp (supGevrey (lam P 0) (gamma / 2) P.s)
          * polyExpSupConst P.sigma (gamma / 4) * polyExpSupConst P.b (gamma / 8)
          * (latticeNorm k)⁻¹ * Real.exp (-(gamma / 8 * (latticeNorm k * (t - τ)))) := by ring

end Volterra.Resolvent
