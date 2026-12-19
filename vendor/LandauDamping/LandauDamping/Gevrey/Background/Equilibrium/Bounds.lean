import Mathlib
import LandauDamping.Gevrey.Background.Equilibrium

/-!
# P07 slice 4 — `Θ_α ≤ (√d+m)Θ⁰`, and a checkable sufficient condition for `Θ⁰ < ∞`

Items 14 and 15 of `_formalization/p07_linear_background.blueprint.md`:
`lem:P07-Phi`'s second display `eq:P07-Theta-alpha` together with Step 3's uniformity
`eq:P07-theta-unif`, and `lem:P07-sufficient` (`eq:P07-pointwise`, `eq:P07-Theta0-bound`) of
`IntakeTex/P07_energy_linear_background_pedantic.tex`.

## The `ℝ≥0∞` layer carries the content

`ThetaAlpha`/`ThetaZero` are `Real.sqrt (…).toReal`, hence **junk `0` at `⊤`**. An inequality
`Θ_α ≤ (√d+m)Θ⁰` stated only on the real layer is therefore satisfied vacuously whenever the left
integral diverges, and its consumers would be unsound. The primary statement of item 14 is
`thetaAlphaSq_le`, on `ℝ≥0∞`; `ThetaAlpha_le` is its real corollary and inherits the finiteness
established there. `ass:P07-f0`(F0b) — `Θ⁰ < ∞` — enters as the hypothesis `hfin`, one
`thetaZeroSq … ≠ ⊤` per `|β| ≤ m`; it cannot be dropped, since without it `ThetaZero` can be `0`
while `thetaAlphaSq` is positive.

## Route: `eLpNorm _ 2 volume`

The tex applies "the triangle inequality in `L²(e^{2λ₁⟨ξ⟩^s}dξ)`" to the pointwise bound
`eq:P07-Phi-bound` (already proved as `norm_phi_le`). Here the weight is absorbed into the
integrand instead, so the relevant object is the plain `MeasureTheory.eLpNorm _ 2 volume` of the
**Gevrey–Sobolev amplitude** `ξ ↦ e^{λ⟨ξ⟩^s}⟨ξ⟩^a‖h(ξ)‖`, for which Minkowski holds with constant
`1` (`eLpNorm_add_le`, `eLpNorm_sum_le`). The two bridges
`thetaAlphaSq_eq_eLpNorm_sq` / `thetaZeroSq_eq_eLpNorm_sq` identify the squares of those
`eLpNorm`s with the definitions in `Equilibrium.lean`. The step `λ(t) ≤ λ₁` of
`eq:P07-theta-unif` is the hypothesis `hlam_le` and is used exactly once, to raise
`e^{λ⟨ξ⟩^s}` to `e^{λ₁⟨ξ⟩^s}` pointwise.

## Non-vacuity of (F0b)

`ThetaZero_le_of_pointwise_gevrey` (item 15) is the witness the source supplies: the *checkable*
pointwise hypothesis `eq:P07-pointwise`, `|∂^β f̂⁰(ξ)| ≤ C₀e^{-λ₀⟨ξ⟩}` for `|β| ≤ m`, yields a
finite `Θ⁰` with the explicit constant `C₀e^{C_ep/2}(∫e^{-λ₀⟨ξ⟩}dξ)^{1/2}` of
`eq:P07-Theta0-bound`. Its integrability input, `∫_{ℝ^d}e^{-λ₀⟨ξ⟩}dξ < ∞`, is proved here
(`integrable_exp_neg_mul_jbr`) by comparison with Mathlib's Japanese-bracket integral
`integrable_rpow_neg_one_add_norm_sq` at exponent `d+1`, the comparison constant coming from
`natLog_le_half_mul_rpow_add_logConst` — the same "exponential beats polynomial" input the tex
uses, rather than the tex's polar-coordinate computation.
-/

namespace LandauDamping.Background

open CylinderFourier MeasureTheory MultiIndex
open scoped ENNReal

variable {d : ℕ}

/-! ## Continuity and measurability of the Gevrey–Sobolev amplitude -/

/-- `ξ ↦ ⟨ξ⟩` is continuous on a velocity-frequency space. Regime: every `d`, every `ξ`.
(The `ℝ`-variable version `LandauDamping.Echo.continuous_jbr` is the same statement for time.) -/
theorem continuous_jbr_euclidean :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => jbr ξ) := by
  simp only [jbr]
  exact (continuous_const.add (continuous_norm.pow 2)).sqrt

/-- `ξ ↦ e^{λ⟨ξ⟩^s}⟨ξ⟩^a` is continuous. Regime: **all real** `a, λ, s` — no sign condition is
needed because `⟨ξ⟩ ≥ 1 > 0`, so the `rpow`s never hit the branch at `0`. -/
theorem continuous_gevreySobolevFactor (a lam s : ℝ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => Real.exp (lam * jbr ξ ^ s) * jbr ξ ^ a) := by
  have hj : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => jbr ξ) := continuous_jbr_euclidean
  have hs : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => jbr ξ ^ s) :=
    hj.rpow_const fun ξ => Or.inl (jbr_pos ξ).ne'
  have ha : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => jbr ξ ^ a) :=
    hj.rpow_const fun ξ => Or.inl (jbr_pos ξ).ne'
  exact (Real.continuous_exp.comp (continuous_const.mul hs)).mul ha

/-- The **Gevrey–Sobolev amplitude** `ξ ↦ e^{λ⟨ξ⟩^s}⟨ξ⟩^a‖h(ξ)‖` is a.e.-strongly measurable as
soon as `h` is. Regime: all real `a, λ, s`; any normed target for `h`. -/
theorem aestronglyMeasurable_gevreySobolevAmp {F : Type*} [NormedAddCommGroup F] (a lam s : ℝ)
    {h : EuclideanSpace ℝ (Fin d) → F} (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) => Real.exp (lam * jbr ξ ^ s) * jbr ξ ^ a * ‖h ξ‖)
      volume :=
  ((continuous_gevreySobolevFactor a lam s).aestronglyMeasurable).mul hh.norm

/-- The Gevrey–Sobolev amplitude is nonnegative. Regime: all real `a, λ, s`, every `ξ`. -/
theorem gevreySobolevAmp_nonneg {F : Type*} [NormedAddCommGroup F] (a lam s : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → F) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ Real.exp (lam * jbr ξ ^ s) * jbr ξ ^ a * ‖h ξ‖ :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (jbr_pos ξ).le _)) (norm_nonneg _)

/-! ## The `L²` bridge -/

/-- `∫⁻ f² = ‖f‖_{L²}²` for a nonnegative a.e.-strongly measurable real `f`, with both sides in
`ℝ≥0∞`. -/
theorem lintegral_ofReal_sq_eq_eLpNorm_two_sq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ ξ, 0 ≤ f ξ) (hmeas : AEStronglyMeasurable f volume) :
    ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (f ξ ^ 2) = eLpNorm f 2 volume ^ 2 := by
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (f ξ ^ 2) = ‖f ξ‖ₑ ^ (2 : ℝ) := by
    intro ξ
    rw [Real.enorm_eq_ofReal (hf ξ), ENNReal.ofReal_pow (hf ξ),
      ← ENNReal.rpow_natCast (ENNReal.ofReal (f ξ)) 2]
    norm_num
  rw [lintegral_congr hpt, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
  rw [← ENNReal.rpow_natCast (_ ^ (1 / (2 : ℝ≥0∞).toReal)) 2, ← ENNReal.rpow_mul]
  norm_num

/-- **`eq:P07-Theta0` as an `L²` norm.** `Θ⁰`'s summand is the square of the `L²(ℝ^d)` norm of the
Gevrey–Sobolev amplitude at exponent `σ+2`:
`∫e^{2λ₁⟨ξ⟩^s}⟨ξ⟩^{2σ+4}|h|²dξ = ‖e^{λ₁⟨ξ⟩^s}⟨ξ⟩^{σ+2}|h|‖_{L²}²`.
Regime: every `σ, λ₁, s` and a.e.-strongly measurable `h`; both sides may be `⊤`. -/
theorem thetaZeroSq_eq_eLpNorm_sq (σ lam1 s : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℂ)
    (hmeas : AEStronglyMeasurable h volume) :
    thetaZeroSq σ lam1 s h
      = eLpNorm (fun ξ => Real.exp (lam1 * jbr ξ ^ s) * jbr ξ ^ (σ + 2) * ‖h ξ‖) 2 volume ^ 2 := by
  rw [thetaZeroSq, ← lintegral_ofReal_sq_eq_eLpNorm_two_sq
    (f := fun ξ => Real.exp (lam1 * jbr ξ ^ s) * jbr ξ ^ (σ + 2) * ‖h ξ‖)
    (fun ξ => gevreySobolevAmp_nonneg (σ + 2) lam1 s h ξ)
    (aestronglyMeasurable_gevreySobolevAmp (σ + 2) lam1 s hmeas)]
  refine lintegral_congr fun ξ => ?_
  congr 1
  have hexp : Real.exp (lam1 * jbr ξ ^ s) ^ 2 = Real.exp (2 * lam1 * jbr ξ ^ s) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hpow : (jbr ξ ^ (σ + 2)) ^ 2 = jbr ξ ^ (2 * σ + 4) := by
    rw [← Real.rpow_natCast (jbr ξ ^ (σ + 2)) 2, ← Real.rpow_mul (jbr_pos ξ).le]
    congr 1
    push_cast
    ring
  have hkey : (Real.exp (lam1 * jbr ξ ^ s) * jbr ξ ^ (σ + 2) * ‖h ξ‖) ^ 2
      = Real.exp (2 * lam1 * jbr ξ ^ s) * jbr ξ ^ (2 * σ + 4) * ‖h ξ‖ ^ 2 := by
    rw [mul_pow, mul_pow, hexp, hpow]
  rw [hkey]

/-- **`eq:P07-Theta-alpha` as an `L²` norm.** `Θ_α²` is the square of the `L²(ℝ^d)` norm of the
Gevrey–Sobolev amplitude at exponent `σ+1`:
`∫e^{2λ⟨ξ⟩^s}⟨ξ⟩^{2σ+2}‖Φ‖²dξ = ‖e^{λ⟨ξ⟩^s}⟨ξ⟩^{σ+1}‖Φ‖‖_{L²}²`.
Regime: every `σ, λ, s` and a.e.-strongly measurable `Φ`; both sides may be `⊤`.
Uses `sobolevGevreyWeight_zero_sq` to strip the
residual weight of `eq:P07-split` down to the source's `e^{λ⟨ξ⟩^s}⟨ξ⟩^{σ+1}`. -/
theorem thetaAlphaSq_eq_eLpNorm_sq (σ lam s : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (hmeas : AEStronglyMeasurable Φ volume) :
    thetaAlphaSq σ lam s Φ
      = eLpNorm (fun ξ => Real.exp (lam * jbr ξ ^ s) * jbr ξ ^ (σ + 1) * ‖Φ ξ‖) 2 volume ^ 2 := by
  rw [thetaAlphaSq, ← lintegral_ofReal_sq_eq_eLpNorm_two_sq
    (f := fun ξ => Real.exp (lam * jbr ξ ^ s) * jbr ξ ^ (σ + 1) * ‖Φ ξ‖)
    (fun ξ => gevreySobolevAmp_nonneg (σ + 1) lam s Φ ξ)
    (aestronglyMeasurable_gevreySobolevAmp (σ + 1) lam s hmeas)]
  refine lintegral_congr fun ξ => ?_
  congr 1
  have hexp : Real.exp (lam * jbr ξ ^ s) ^ 2 = Real.exp (2 * lam * jbr ξ ^ s) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hpow : (jbr ξ ^ (σ + 1)) ^ 2 = jbr ξ ^ (2 * σ + 2) := by
    rw [← Real.rpow_natCast (jbr ξ ^ (σ + 1)) 2, ← Real.rpow_mul (jbr_pos ξ).le]
    congr 1
    push_cast
    ring
  have hkey : (Real.exp (lam * jbr ξ ^ s) * jbr ξ ^ (σ + 1) * ‖Φ ξ‖) ^ 2
      = Real.exp (2 * lam * jbr ξ ^ s) * jbr ξ ^ (2 * σ + 2) * ‖Φ ξ‖ ^ 2 := by
    rw [mul_pow, mul_pow, hexp, hpow]
  rw [sobolevGevreyWeight_zero_sq, hkey]

/-- Each `|β| ≤ m` amplitude has `L²` norm at most `Θ⁰`, **given `ass:P07-f0`(F0b)** for that `β`.
Regime: `β ∈ multiIndexLeDeg d m` and `thetaZeroSq σ λ₁ s (g β) ≠ ⊤`; the finiteness is what makes
the passage through `Real.sqrt (…).toReal` lossless. -/
theorem eLpNorm_gevreySobolevAmp_le_ThetaZero {m : ℕ} (σ lam1 s : ℝ)
    (g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ) {β : Fin d → ℕ}
    (hβ : β ∈ multiIndexLeDeg d m) (hfin : thetaZeroSq σ lam1 s (g β) ≠ ⊤)
    (hmeas : AEStronglyMeasurable (g β) volume) :
    eLpNorm (fun ξ => Real.exp (lam1 * jbr ξ ^ s) * jbr ξ ^ (σ + 2) * ‖g β ξ‖) 2 volume
      ≤ ENNReal.ofReal (ThetaZero m σ lam1 s g) := by
  set A : ℝ≥0∞ :=
    eLpNorm (fun ξ => Real.exp (lam1 * jbr ξ ^ s) * jbr ξ ^ (σ + 2) * ‖g β ξ‖) 2 volume with hA
  have hsq : A ^ 2 = thetaZeroSq σ lam1 s (g β) :=
    (thetaZeroSq_eq_eLpNorm_sq σ lam1 s (g β) hmeas).symm
  have hAne : A ≠ ⊤ := by
    intro htop
    rw [htop] at hsq
    exact hfin (by simpa using hsq.symm)
  have htoReal : A.toReal ^ 2 = (thetaZeroSq σ lam1 s (g β)).toReal := by
    rw [← hsq, ENNReal.toReal_pow]
  have hsqrt : A.toReal = Real.sqrt (thetaZeroSq σ lam1 s (g β)).toReal := by
    rw [← htoReal, Real.sqrt_sq ENNReal.toReal_nonneg]
  calc A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hAne).symm
    _ = ENNReal.ofReal (Real.sqrt (thetaZeroSq σ lam1 s (g β)).toReal) := by rw [hsqrt]
    _ ≤ ENNReal.ofReal (ThetaZero m σ lam1 s g) :=
        ENNReal.ofReal_le_ofReal (sqrt_thetaZeroSq_le_ThetaZero σ lam1 s g hβ)

/-! ## Item 14 — `lem:P07-Phi` (`eq:P07-Theta-alpha`) and `eq:P07-theta-unif` -/

/-- `|α - e_j| ≤ |α|`, so a multi-index of degree `≤ m` keeps that bound after removing one unit.
Truncated `ℕ` subtraction, so no hypothesis `α_j ≥ 1` is needed — this is the "legitimate since
`|α| ≤ m` and `|α − e_j| ≤ m`" of `lem:P07-Phi`'s proof. -/
theorem sub_single_mem_multiIndexLeDeg {m : ℕ} {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d m) (j : Fin d) :
    α - Pi.single j 1 ∈ multiIndexLeDeg d m := by
  rw [mem_multiIndexLeDeg] at hα ⊢
  exact le_trans (Finset.sum_le_sum fun i _ => Nat.sub_le _ _) hα

/-- **`eq:P07-Phi-bound` weighted, with `eq:P07-theta-unif`'s `λ ≤ λ₁` already applied.**
Pointwise on `ℝ^d`,

`e^{λ⟨ξ⟩^s}⟨ξ⟩^{σ+1}‖Φ_α(ξ)‖ ≤ √d·A_α(ξ) + ∑_j α_j·A_{α-e_j}(ξ)`,

where `A_β(ξ) = e^{λ₁⟨ξ⟩^s}⟨ξ⟩^{σ+2}‖g β ξ‖` is the Gevrey–Sobolev amplitude at radius `λ₁`.
Regime: `0 ≤ σ` (`ass:P07-params`), `λ ≤ λ₁`; every `α, g, ξ`. Multiplies `norm_phi_le` by
`e^{λ⟨ξ⟩^s} > 0` and then raises `λ` to `λ₁` — the only place `hlam_le` is used. -/
theorem gevreySobolevAmp_phi_le {σ lam lam1 s : ℝ} (hσ : 0 ≤ σ) (hlam_le : lam ≤ lam1)
    (g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ) (α : Fin d → ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Real.exp (lam * jbr ξ ^ s) * jbr ξ ^ (σ + 1) * ‖phiOf g α ξ‖
      ≤ Real.sqrt d * (Real.exp (lam1 * jbr ξ ^ s) * jbr ξ ^ (σ + 2) * ‖g α ξ‖)
        + ∑ j, (α j : ℝ) *
            (Real.exp (lam1 * jbr ξ ^ s) * jbr ξ ^ (σ + 2) * ‖g (α - Pi.single j 1) ξ‖) := by
  have hexp : Real.exp (lam * jbr ξ ^ s) ≤ Real.exp (lam1 * jbr ξ ^ s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlam_le (Real.rpow_nonneg (jbr_pos ξ).le s))
  have hnp := norm_phi_le hσ g α ξ
  have hnonneg : 0 ≤ jbr ξ ^ (σ + 1) * ‖phiOf g α ξ‖ :=
    mul_nonneg (Real.rpow_nonneg (jbr_pos ξ).le _) (norm_nonneg _)
  calc Real.exp (lam * jbr ξ ^ s) * jbr ξ ^ (σ + 1) * ‖phiOf g α ξ‖
      = Real.exp (lam * jbr ξ ^ s) * (jbr ξ ^ (σ + 1) * ‖phiOf g α ξ‖) := by ring
    _ ≤ Real.exp (lam1 * jbr ξ ^ s) * (Real.sqrt d * jbr ξ ^ (σ + 2) * ‖g α ξ‖
          + ∑ j, (α j : ℝ) * jbr ξ ^ (σ + 2) * ‖g (α - Pi.single j 1) ξ‖) :=
        mul_le_mul hexp hnp hnonneg (Real.exp_pos _).le
    _ = Real.sqrt d * (Real.exp (lam1 * jbr ξ ^ s) * jbr ξ ^ (σ + 2) * ‖g α ξ‖)
          + ∑ j, (α j : ℝ) * (Real.exp (lam1 * jbr ξ ^ s) * jbr ξ ^ (σ + 2)
              * ‖g (α - Pi.single j 1) ξ‖) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ => by ring

/-- **`lem:P07-Phi` (`eq:P07-Theta-alpha`) together with `eq:P07-theta-unif`, on the `ℝ≥0∞`
layer.** For `|α| ≤ m` and `λ ≤ λ₁`,

`Θ_α(λ)² ≤ ((√d + m)Θ⁰)²`,

which is the source's `Θ_α ≤ (√d + |α|)Θ⁰ ≤ (√d + m)Θ⁰` squared. This is the honest form: the
left-hand side is the lower Lebesgue integral itself, so the statement is not vacuous when that
integral is large, and it delivers `Θ_α² < ∞` — the `< ∞` of `eq:P07-Theta-alpha`.

Regime: `0 ≤ σ` (`ass:P07-params`), `λ ≤ λ₁` (this **is** `eq:P07-theta-unif`, Step 3's
`λ(t) ≤ λ(0) < λ₁`), `α ∈ multiIndexLeDeg d m`, `g` a.e.-strongly measurable in each index, and
`ass:P07-f0`(F0b) as `hfin`. Every `s`, and every `λ, λ₁` with `λ ≤ λ₁`.

Proof, as in the tex: `gevreySobolevAmp_phi_le` (= `eq:P07-Phi-bound`, weighted) dominates the
`σ+1` amplitude of `Φ_α` by `√d` times the `σ+2` amplitude of `g α` plus `∑_j α_j` times those of
`g (α - e_j)`; Minkowski in `L²` (`eLpNorm_add_le`, `eLpNorm_sum_le`, both with constant `1` since
`1 ≤ 2`) splits the norm, each piece is `≤ Θ⁰` by `eLpNorm_gevreySobolevAmp_le_ThetaZero`, and
`∑_j α_j = |α| ≤ m`. -/
theorem thetaAlphaSq_le {m : ℕ} {σ lam lam1 s : ℝ}
    {g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ} {α : Fin d → ℕ}
    (hσ : 0 ≤ σ) (hlam_le : lam ≤ lam1) (hα : α ∈ multiIndexLeDeg d m)
    (hmeas : ∀ β, AEStronglyMeasurable (g β) volume)
    (hfin : ∀ β ∈ multiIndexLeDeg d m, thetaZeroSq σ lam1 s (g β) ≠ ⊤) :
    thetaAlphaSq σ lam s (phiOf g α)
      ≤ ENNReal.ofReal (((Real.sqrt d + m) * ThetaZero m σ lam1 s g) ^ 2) := by
  have hPhiMeas : AEStronglyMeasurable (phiOf g α) volume := by
    unfold phiOf
    apply AEMeasurable.aestronglyMeasurable
    refine (WithLp.measurable_toLp 2 (Fin d → ℂ)).comp_aemeasurable (AEMeasurable.of_eval ?_)
    intro j
    have hcoord := (Complex.continuous_ofReal.comp
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).measurable.aemeasurable (μ := volume)
    exact ((hcoord.mul (hmeas α).aemeasurable).add
      ((hmeas (α - Pi.single j 1)).aemeasurable.const_mul (α j : ℂ))).const_mul Complex.I
  rw [thetaAlphaSq_eq_eLpNorm_sq σ lam s (phiOf g α) hPhiMeas]
  set T : ℝ := ThetaZero m σ lam1 s g with hT
  have hT0 : 0 ≤ T := ThetaZero_nonneg m σ lam1 s g
  set G : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun β ξ => Real.exp (lam1 * jbr ξ ^ s) * jbr ξ ^ (σ + 2) * ‖g β ξ‖ with hG
  set F : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ξ => Real.exp (lam * jbr ξ ^ s) * jbr ξ ^ (σ + 1) * ‖phiOf g α ξ‖ with hF
  have hFnonneg : ∀ ξ, 0 ≤ F ξ := fun ξ => by
    simp only [hF]
    exact gevreySobolevAmp_nonneg (σ + 1) lam s (phiOf g α) ξ
  have hFmeas : AEStronglyMeasurable F volume :=
    aestronglyMeasurable_gevreySobolevAmp (σ + 1) lam s hPhiMeas
  have hGle : ∀ β ∈ multiIndexLeDeg d m, eLpNorm (G β) 2 volume ≤ ENNReal.ofReal T :=
    fun β hβ => by
      simp only [hG, hT]
      exact eLpNorm_gevreySobolevAmp_le_ThetaZero σ lam1 s g hβ (hfin β hβ) (hmeas β)
  -- pointwise domination, `eq:P07-Phi-bound` with `λ ≤ λ₁`
  have hmono : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖F ξ‖ ≤ (Real.sqrt d • G α + ∑ j, ((α j : ℝ) • G (α - Pi.single j 1))) ξ := by
    intro ξ
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg (hFnonneg ξ)]
    simp only [hF, hG]
    exact gevreySobolevAmp_phi_le hσ hlam_le g α ξ
  -- Minkowski on the `∑_j` part
  have hsumle : eLpNorm (∑ j, ((α j : ℝ) • G (α - Pi.single j 1))) 2 volume
      ≤ ∑ j : Fin d, ENNReal.ofReal ((α j : ℝ) * T) := by
    refine (eLpNorm_sum_le one_le_two).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    refine le_trans eLpNorm_const_smul_le ?_
    rw [Real.enorm_eq_ofReal (Nat.cast_nonneg (α j)),
      ENNReal.ofReal_mul (Nat.cast_nonneg (α j))]
    exact mul_le_mul_right (hGle _ (sub_single_mem_multiIndexLeDeg hα j)) _
  -- Minkowski on the two-term split, then `∑_j α_j = |α| ≤ m`
  have hFle : eLpNorm F 2 volume ≤ ENNReal.ofReal ((Real.sqrt d + m) * T) := by
    refine (eLpNorm_mono_real hFmeas hmono).trans ?_
    refine (eLpNorm_add_le one_le_two).trans ?_
    have h2 : eLpNorm (Real.sqrt d • G α) 2 volume ≤ ENNReal.ofReal (Real.sqrt d * T) := by
      refine le_trans eLpNorm_const_smul_le ?_
      rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _),
        ENNReal.ofReal_mul (Real.sqrt_nonneg (d : ℝ))]
      exact mul_le_mul_right (hGle α hα) _
    have hreal : Real.sqrt d * T + ∑ j : Fin d, (α j : ℝ) * T ≤ (Real.sqrt d + m) * T := by
      have hcast : ∑ j : Fin d, (α j : ℝ) * T = ((∑ j, α j : ℕ) : ℝ) * T := by
        rw [← Finset.sum_mul]
        push_cast
        ring
      have hle : ((∑ j, α j : ℕ) : ℝ) ≤ (m : ℝ) :=
        Nat.cast_le.mpr (mem_multiIndexLeDeg.mp hα)
      have hexp : (Real.sqrt d + m) * T = Real.sqrt d * T + (m : ℝ) * T := by ring
      rw [hcast, hexp]
      linarith [mul_le_mul_of_nonneg_right hle hT0]
    calc eLpNorm (Real.sqrt d • G α) 2 volume
          + eLpNorm (∑ j, ((α j : ℝ) • G (α - Pi.single j 1))) 2 volume
        ≤ ENNReal.ofReal (Real.sqrt d * T) + ∑ j : Fin d, ENNReal.ofReal ((α j : ℝ) * T) :=
          add_le_add h2 hsumle
      _ = ENNReal.ofReal (Real.sqrt d * T + ∑ j : Fin d, (α j : ℝ) * T) := by
          rw [← ENNReal.ofReal_sum_of_nonneg
              (fun j _ => mul_nonneg (Nat.cast_nonneg (α j)) hT0),
            ← ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hT0)
              (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg (α j)) hT0)]
      _ ≤ ENNReal.ofReal ((Real.sqrt d + m) * T) := ENNReal.ofReal_le_ofReal hreal
  calc eLpNorm F 2 volume ^ 2 ≤ ENNReal.ofReal ((Real.sqrt d + m) * T) ^ 2 :=
        pow_le_pow_left' hFle 2
    _ = ENNReal.ofReal (((Real.sqrt d + m) * T) ^ 2) :=
        (ENNReal.ofReal_pow
          (mul_nonneg (by positivity) hT0) 2).symm

/-- **`lem:P07-Phi`, `eq:P07-Theta-alpha`, on the real layer.** `Θ_α ≤ (√d + m)Θ⁰`.
Same regime as `thetaAlphaSq_le`, from which it follows by taking `toReal` and square roots; the
finiteness needed for that passage is supplied by `thetaAlphaSq_le` itself, not assumed. -/
theorem ThetaAlpha_le {m : ℕ} {σ lam lam1 s : ℝ}
    {g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ} {α : Fin d → ℕ}
    (hσ : 0 ≤ σ) (hlam_le : lam ≤ lam1) (hα : α ∈ multiIndexLeDeg d m)
    (hmeas : ∀ β, AEStronglyMeasurable (g β) volume)
    (hfin : ∀ β ∈ multiIndexLeDeg d m, thetaZeroSq σ lam1 s (g β) ≠ ⊤) :
    ThetaAlpha σ lam s (phiOf g α) ≤ (Real.sqrt d + m) * ThetaZero m σ lam1 s g := by
  have hle := thetaAlphaSq_le hσ hlam_le hα hmeas hfin
  have hK : 0 ≤ (Real.sqrt d + m) * ThetaZero m σ lam1 s g :=
    mul_nonneg (by positivity) (ThetaZero_nonneg m σ lam1 s g)
  have h1 : (thetaAlphaSq σ lam s (phiOf g α)).toReal
      ≤ ((Real.sqrt d + m) * ThetaZero m σ lam1 s g) ^ 2 := by
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at h2
  rw [ThetaAlpha]
  calc Real.sqrt (thetaAlphaSq σ lam s (phiOf g α)).toReal
      ≤ Real.sqrt (((Real.sqrt d + m) * ThetaZero m σ lam1 s g) ^ 2) := Real.sqrt_le_sqrt h1
    _ = (Real.sqrt d + m) * ThetaZero m σ lam1 s g := Real.sqrt_sq hK

/-! ## Item 15 — `lem:P07-sufficient` (`eq:P07-pointwise`, `eq:P07-Theta0-bound`) -/

/-- `e^{-λ₀⟨ξ⟩} ≤ C⟨ξ⟩^{-r}`, with `C` chosen **before** `ξ` (uniform-by-type).
Regime: `0 < λ₀`, `0 ≤ r`; every `ξ`. This is "exponential beats polynomial" once more, and the
witness is `exp` of the closed-form constant `natLog_le_half_mul_rpow_add_logConst` produces at
`q = 1`, `N = r`, `μ = λ₀`. -/
theorem exists_const_exp_neg_mul_jbr_le_jbr_rpow {lam0 r : ℝ} (hlam0 : 0 < lam0) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
      Real.exp (-lam0 * jbr ξ) ≤ C * jbr ξ ^ (-r) := by
  refine ⟨Real.exp (max 0 (r / 1 * Real.log (2 * r / (lam0 * 1)) - r / 1)), Real.exp_pos _,
    fun ξ => ?_⟩
  have hRpos : 0 < jbr ξ := jbr_pos ξ
  have hlog := natLog_le_half_mul_rpow_add_logConst (q := 1) (N := r) (μ := lam0)
    one_pos hr hlam0 (one_le_jbr ξ)
  rw [Real.rpow_one] at hlog
  have hpow : jbr ξ ^ (-r) = Real.exp (-(r * Real.log (jbr ξ))) := by
    rw [Real.rpow_def_of_pos hRpos]
    congr 1
    ring
  have h0 : 0 ≤ lam0 * jbr ξ := mul_nonneg hlam0.le hRpos.le
  rw [hpow, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **`∫_{ℝ^d}e^{-λ₀⟨ξ⟩}dξ < ∞`**, the integrability input of `eq:P07-Theta0-bound`.
Regime: `0 < λ₀`, every `d` (including `d = 0`). The tex argues by `⟨ξ⟩ ≥ |ξ|` and polar
coordinates; here `e^{-λ₀⟨ξ⟩}` is dominated by `C⟨ξ⟩^{-(d+1)} = C(1+|ξ|²)^{-(d+1)/2}` and
Mathlib's Japanese-bracket integrability supplies the conclusion. -/
theorem integrable_exp_neg_mul_jbr {lam0 : ℝ} (hlam0 : 0 < lam0) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => Real.exp (-lam0 * jbr ξ)) volume := by
  obtain ⟨C, hC, hCle⟩ :=
    exists_const_exp_neg_mul_jbr_le_jbr_rpow (d := d) (r := (d : ℝ) + 1) hlam0 (by positivity)
  have hnr : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)) < (d : ℝ) + 1 := by
    rw [finrank_euclideanSpace_fin]
    linarith
  have hdom : Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => C * ((1 : ℝ) + ‖ξ‖ ^ 2) ^ (-((d : ℝ) + 1) / 2))
      volume := (integrable_rpow_neg_one_add_norm_sq hnr).const_mul C
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_jbr_euclidean)).aestronglyMeasurable
  · have hjr : jbr ξ ^ (-((d : ℝ) + 1)) = ((1 : ℝ) + ‖ξ‖ ^ 2) ^ (-((d : ℝ) + 1) / 2) := by
      rw [jbr, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← hjr]
    exact hCle ξ

/-- **`lem:P07-sufficient`, the finiteness half**, one multi-index at a time: the pointwise Gevrey
decay `eq:P07-pointwise` bounds the weighted integral of `eq:P07-Theta0` by an explicit **finite**
quantity,

`∫ e^{2λ₁⟨ξ⟩^s}⟨ξ⟩^{2σ+4}|g β(ξ)|²dξ ≤ C₀²e^{C_ep}∫_{ℝ^d}e^{-λ₀⟨ξ⟩}dξ < ∞`,

with `C_ep = expPolyConst s 1 (2λ₁) (2σ+4) λ₀` the constant of `lem:P07-exp-poly` at the source's
parameters `p = s`, `q = 1`, `A = 2λ₁`, `N = 2σ+4`, `μ = λ₀`.

Regime: `0 < s < 1` (the `s < 1` is essential — it is what leaves room for `q = 1`), `0 ≤ σ`,
`0 < λ₁`, `0 < λ₀`, `eq:P07-pointwise` for every `|β| ≤ m`, and `β` among those. No sign hypothesis
on `C₀` is needed: only `C₀²` enters.

**This is the half `ass:P07-f0`(F0b) actually is**, and it is stated on the `ℝ≥0∞` layer so that
finiteness survives: the real `ThetaZero` is `Real.sqrt (…).toReal` and hence `0` at `⊤`, so a bound
on it alone carries no information about divergence. `thetaZeroSq_ne_top_of_pointwise_gevrey` is the
`≠ ⊤` form that discharges `thetaAlphaSq_le`'s `hfin`, and `ThetaZero_le_of_pointwise_gevrey` is the
quantitative form `eq:P07-Theta0-bound`; both read off this one. -/
theorem thetaZeroSq_le_of_pointwise_gevrey {m : ℕ} {σ s lam1 lam0 C0 : ℝ}
    {g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hs0 : 0 < s) (hs1 : s < 1) (hσ : 0 ≤ σ) (hlam1 : 0 < lam1) (hlam0 : 0 < lam0)
    (hg : ∀ β ∈ multiIndexLeDeg d m, ∀ ξ, ‖g β ξ‖ ≤ C0 * Real.exp (-lam0 * jbr ξ))
    {β : Fin d → ℕ} (hβ : β ∈ multiIndexLeDeg d m) :
    thetaZeroSq σ lam1 s (g β)
      ≤ ENNReal.ofReal (C0 ^ 2 * Real.exp (expPolyConst s 1 (2 * lam1) (2 * σ + 4) lam0)
          * ∫ ξ : EuclideanSpace ℝ (Fin d), Real.exp (-lam0 * jbr ξ)) := by
  have hInonneg : (0 : ℝ) ≤ ∫ ξ : EuclideanSpace ℝ (Fin d), Real.exp (-lam0 * jbr ξ) :=
    integral_nonneg fun ξ => (Real.exp_pos _).le
  have hlint : ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-lam0 * jbr ξ))
      = ENNReal.ofReal (∫ ξ : EuclideanSpace ℝ (Fin d), Real.exp (-lam0 * jbr ξ)) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_jbr hlam0)
      (Filter.Eventually.of_forall fun ξ => (Real.exp_pos _).le)).symm
  set Cep : ℝ := expPolyConst s 1 (2 * lam1) (2 * σ + 4) lam0 with hCep
  set I : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin d), Real.exp (-lam0 * jbr ξ) with hI
  -- `eq:P07-pointwise` + `eq:P07-exp-poly` bound the integrand by `C₀²e^{C_ep}e^{-λ₀⟨ξ⟩}`
  have hptw : ∀ ξ : EuclideanSpace ℝ (Fin d),
      Real.exp (2 * lam1 * jbr ξ ^ s) * jbr ξ ^ (2 * σ + 4) * ‖g β ξ‖ ^ 2
        ≤ C0 ^ 2 * Real.exp Cep * Real.exp (-lam0 * jbr ξ) := by
    intro ξ
    have hRpos : 0 < jbr ξ := jbr_pos ξ
    have hkey := rpow_add_natLog_le_rpow_add_expPolyConst (p := s) (q := 1) (A := 2 * lam1)
      (N := 2 * σ + 4) (μ := lam0) hs0 hs1 (by linarith) (by linarith) hlam0 (one_le_jbr ξ)
    rw [Real.rpow_one, ← hCep] at hkey
    have hpow : jbr ξ ^ (2 * σ + 4) = Real.exp ((2 * σ + 4) * Real.log (jbr ξ)) := by
      rw [Real.rpow_def_of_pos hRpos, mul_comm]
    have hstep1 : Real.exp (2 * lam1 * jbr ξ ^ s) * jbr ξ ^ (2 * σ + 4)
        ≤ Real.exp (lam0 * jbr ξ + Cep) := by
      rw [hpow, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hgsq : ‖g β ξ‖ ^ 2 ≤ C0 ^ 2 * Real.exp (-lam0 * jbr ξ) ^ 2 := by
      have hb := hg β hβ ξ
      have h0 := norm_nonneg (g β ξ)
      have h1 : ‖g β ξ‖ ^ 2 ≤ (C0 * Real.exp (-lam0 * jbr ξ)) ^ 2 := by nlinarith
      rwa [mul_pow] at h1
    have hfac : Real.exp (lam0 * jbr ξ + Cep) * Real.exp (-lam0 * jbr ξ) ^ 2
        = Real.exp Cep * Real.exp (-lam0 * jbr ξ) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc Real.exp (2 * lam1 * jbr ξ ^ s) * jbr ξ ^ (2 * σ + 4) * ‖g β ξ‖ ^ 2
        ≤ Real.exp (lam0 * jbr ξ + Cep) * (C0 ^ 2 * Real.exp (-lam0 * jbr ξ) ^ 2) :=
          mul_le_mul hstep1 hgsq (sq_nonneg _) (Real.exp_pos _).le
      _ = C0 ^ 2 * (Real.exp (lam0 * jbr ξ + Cep) * Real.exp (-lam0 * jbr ξ) ^ 2) := by ring
      _ = C0 ^ 2 * (Real.exp Cep * Real.exp (-lam0 * jbr ξ)) := by rw [hfac]
      _ = C0 ^ 2 * Real.exp Cep * Real.exp (-lam0 * jbr ξ) := by ring
  rw [thetaZeroSq]
  calc ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (Real.exp (2 * lam1 * jbr ξ ^ s) * jbr ξ ^ (2 * σ + 4) * ‖g β ξ‖ ^ 2)
      ≤ ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (C0 ^ 2 * Real.exp Cep)
            * ENNReal.ofReal (Real.exp (-lam0 * jbr ξ)) := by
        refine lintegral_mono fun ξ => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hptw ξ)
    _ = ENNReal.ofReal (C0 ^ 2 * Real.exp Cep)
          * ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-lam0 * jbr ξ)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (C0 ^ 2 * Real.exp Cep) * ENNReal.ofReal I := by rw [hlint]
    _ = ENNReal.ofReal (C0 ^ 2 * Real.exp Cep * I) :=
        (ENNReal.ofReal_mul (by positivity)).symm

/-- **`lem:P07-sufficient`'s first conclusion: `ass:P07-f0`(F0b) holds.**

`eq:P07-pointwise` ⟹ `Θ⁰ < ∞`, in the form that is *usable*: `thetaZeroSq … (g β) ≠ ⊤` for every
`|β| ≤ m`, which is literally the hypothesis `hfin` of `thetaAlphaSq_le` and `ThetaAlpha_le`, so it
can be passed to them verbatim.

Regime: that of `thetaZeroSq_le_of_pointwise_gevrey`.

**Why this is a separate declaration.** `eq:P07-Theta0-bound` alone does *not* express (F0b):
`ThetaZero` is `Real.sqrt (…).toReal`, so it is `0` when every integral diverges and the
quantitative bound then reads `0 ≤ nonnegative`, which is true and empty. The source states two
conclusions — "then (F0b) holds, with `Θ⁰ ≤ … < ∞`" — and this is the first of them. Without it
nothing in the P07 surface could discharge `hfin`, and the chain from checkable pointwise data to
the `hΘ` of `weightedCoeffSq_background_le` would have a hole a consumer had to fill by hand. -/
theorem thetaZeroSq_ne_top_of_pointwise_gevrey {m : ℕ} {σ s lam1 lam0 C0 : ℝ}
    {g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hs0 : 0 < s) (hs1 : s < 1) (hσ : 0 ≤ σ) (hlam1 : 0 < lam1) (hlam0 : 0 < lam0)
    (hg : ∀ β ∈ multiIndexLeDeg d m, ∀ ξ, ‖g β ξ‖ ≤ C0 * Real.exp (-lam0 * jbr ξ)) :
    ∀ β ∈ multiIndexLeDeg d m, thetaZeroSq σ lam1 s (g β) ≠ ⊤ := fun _ hβ =>
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (thetaZeroSq_le_of_pointwise_gevrey hs0 hs1 hσ hlam1 hlam0 hg hβ)

/-- **`lem:P07-sufficient` / `eq:P07-Theta0-bound`, the quantitative half.** The pointwise Gevrey
decay `eq:P07-pointwise` bounds `Θ⁰` explicitly:

`Θ⁰ ≤ C₀e^{C_ep/2}(∫_{ℝ^d}e^{-λ₀⟨ξ⟩}dξ)^{1/2}`,

with `C_ep = expPolyConst s 1 (2λ₁) (2σ+4) λ₀` exactly the constant of `lem:P07-exp-poly` at the
source's parameters `p = s`, `q = 1`, `A = 2λ₁`, `N = 2σ+4`, `μ = λ₀`.

Regime: `0 < s < 1` (the `s < 1` is essential — it is what leaves room for `q = 1`), `0 ≤ σ`,
`0 < λ₁`, `0 < λ₀`, `0 ≤ C₀`, and `eq:P07-pointwise` for every `|β| ≤ m`.

⚠ **This is only the source's second conclusion.** `lem:P07-sufficient` concludes two things —
"then (F0b) holds, with `Θ⁰ ≤ … < ∞`" — and the displayed inequality is *not* the finiteness: since
`ThetaZero` is `Real.sqrt (…).toReal`, it is `0` when every integral diverges, and the bound then
reads `0 ≤ nonnegative`. The finiteness is `thetaZeroSq_ne_top_of_pointwise_gevrey`, and **that** is
the non-vacuity witness for (F0b) and the thing that discharges `thetaAlphaSq_le`'s `hfin`. Take
both halves together, or take that one. -/
theorem ThetaZero_le_of_pointwise_gevrey {m : ℕ} {σ s lam1 lam0 C0 : ℝ}
    {g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hs0 : 0 < s) (hs1 : s < 1) (hσ : 0 ≤ σ) (hlam1 : 0 < lam1) (hlam0 : 0 < lam0)
    (hC0 : 0 ≤ C0)
    (hg : ∀ β ∈ multiIndexLeDeg d m, ∀ ξ, ‖g β ξ‖ ≤ C0 * Real.exp (-lam0 * jbr ξ)) :
    ThetaZero m σ lam1 s g
      ≤ C0 * Real.exp (expPolyConst s 1 (2 * lam1) (2 * σ + 4) lam0 / 2)
          * Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d), Real.exp (-lam0 * jbr ξ)) := by
  have hInonneg : (0 : ℝ) ≤ ∫ ξ : EuclideanSpace ℝ (Fin d), Real.exp (-lam0 * jbr ξ) :=
    integral_nonneg fun ξ => (Real.exp_pos _).le
  set Cep : ℝ := expPolyConst s 1 (2 * lam1) (2 * σ + 4) lam0 with hCep
  set I : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin d), Real.exp (-lam0 * jbr ξ) with hI
  have hexpsq : Real.exp (Cep / 2) ^ 2 = Real.exp Cep := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [ThetaZero]
  refine Finset.sup'_le _ _ fun β hβ => ?_
  have hle := thetaZeroSq_le_of_pointwise_gevrey hs0 hs1 hσ hlam1 hlam0 hg hβ
  rw [← hCep, ← hI] at hle
  have h1 : (thetaZeroSq σ lam1 s (g β)).toReal ≤ C0 ^ 2 * Real.exp Cep * I := by
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hInonneg)] at h2
  have hsplit : C0 ^ 2 * Real.exp Cep * I = (C0 * Real.exp (Cep / 2)) ^ 2 * I := by
    rw [mul_pow, hexpsq]
  calc Real.sqrt (thetaZeroSq σ lam1 s (g β)).toReal
      ≤ Real.sqrt (C0 ^ 2 * Real.exp Cep * I) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt ((C0 * Real.exp (Cep / 2)) ^ 2 * I) := by rw [hsplit]
    _ = C0 * Real.exp (Cep / 2) * Real.sqrt I := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hC0 (Real.exp_pos _).le)]

end LandauDamping.Background
