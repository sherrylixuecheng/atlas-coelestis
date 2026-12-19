import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Weight
import LandauDamping.Base.MultiIndex
import LandauDamping.Gevrey.Background.Scalar

/-!
# P07 slice 4 — the `f⁰` side: `Φ_α`, `Θ_α`, `Θ⁰`

`ass:P07-f0`, `eq:P07-Theta0`, `eq:P07-Theta-alpha` and `lem:P07-Phi` of
`IntakeTex/P07_energy_linear_background_pedantic.tex`.

## The derivative family `g` (gate G2-a)

`ass:P07-f0`(F0b) is a hypothesis about `∂^β_ξ\widehat{f^0}` for `|β| ≤ m`. It is carried here as an
**abstract derivative family**

    g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ,   `g β` standing for `∂^β_ξ\widehat{f^0}`,

exactly as `Ener_eps`/`Rho_eps` take their coefficient families abstractly. `Φ_α` is then *built*
from `g` by the two-term Leibniz formula `eq:P07-leibniz` (`phiOf` below); the theorem that this
formula is `∂^α_ξ(iξ\widehat{f^0})` when `g β = ∂^β_ξ(g 0)` is `eq:P07-leibniz` itself, proved
separately in `LandauDamping.Base.CoordSobolev.Leibniz` — it is `coordDerivX` calculus with no
Landau-damping content. This decoupling is what keeps this slice independent of the Fourier
convention question (flag (iii) of the blueprint) and of the `L¹`-versus-Schwartz hypothesis of
`lem:P07-calculus`(ii).

**`ass:P07-f0`(F0b) must be assumed, not derived.** P00 states the equilibrium bound with the
velocity weight *inside* the Gevrey multiplier; P07 consumes `Θ⁰ < ∞`, a Gevrey norm of `v^βf^0`
with the weight *outside*, and no lemma in either repo commutes the two. Register entry
`MATH-P07-F2`. `ThetaZero_le_of_pointwise_gevrey` (in `Equilibrium/Bounds.lean`) is the checkable
sufficient condition the source supplies instead, and it is the non-vacuity witness for (F0b).

## `ℝ≥0∞` first, then `√ ∘ toReal`

`Θ_α` and `Θ⁰` are square roots of Lebesgue integrals that the source asserts to be finite. A
`Real.sqrt (…).toReal` is **junk (`0`) at `⊤`**, so an inequality `Θ_α ≤ (√d+m)Θ⁰` stated on the
real-valued versions alone is *satisfied vacuously* whenever the left integral diverges, and every
consumer of it would be unsound. Both quantities therefore come in two layers: the honest
`ℝ≥0∞`-valued square `thetaAlphaSq` / `thetaZeroSq`, and the real `ThetaAlpha` / `ThetaZero`
obtained from it. **Downstream hypotheses are stated on the `…Sq` layer**, where finiteness is
carried rather than silently assumed.
-/

namespace LandauDamping.Background

open CylinderFourier MeasureTheory MultiIndex
open scoped ENNReal

variable {d : ℕ}

/-! ## The Japanese bracket as a mixed bracket at zero lattice frequency -/

/-- `⟨ξ⟩ = ⟨0, ξ⟩`: the repo's Japanese bracket on a velocity frequency **is** the base's mixed
bracket at zero lattice frequency. Regime: every `ξ`. This is the bridge that makes the residual
factor of `eq:P07-split` — `sobolevGevreyWeight … (0 : Fin d → ℤ) ξ` — literally the source's
`e^{λ⟨ξ⟩^s}⟨ξ⟩^{σ+1}`. -/
theorem mixedBracket_zero_eq_jbr (ξ : EuclideanSpace ℝ (Fin d)) :
    mixedBracket (0 : Fin d → ℤ) ξ = jbr ξ := by
  rw [mixedBracket, latticeNorm_zero, jbr]
  norm_num

/-- The square of the residual weight of `eq:P07-split`, in the source's spelling:
`W_{σ+1,λ,s}(0, ξ)² = e^{2λ⟨ξ⟩^s}⟨ξ⟩^{2σ+2}`. Regime: every `σ, λ, s, ξ`. -/
theorem sobolevGevreyWeight_zero_sq (σ lam s : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (σ + 1) lam s (0 : Fin d → ℤ) ξ ^ 2
      = Real.exp (2 * lam * jbr ξ ^ s) * jbr ξ ^ (2 * σ + 2) := by
  rw [sobolevGevreyWeight, mixedBracket_zero_eq_jbr, mul_pow, ← Real.exp_nat_mul]
  rw [show (2 * σ + 2 : ℝ) = (σ + 1) * 2 by ring, ← Real.rpow_natCast (jbr ξ ^ (σ + 1)) 2,
    ← Real.rpow_mul (jbr_pos ξ).le]
  push_cast
  rw [mul_comm]
  congr 2
  ring

/-! ## Item 12 — `eq:P07-leibniz`-built `Φ_α`, and the two Gevrey quantities -/

/-- **`Φ_α = ∂^α_ξ(iξ\widehat{f^0})`, built by `eq:P07-leibniz`.** Componentwise

`Φ_{α,j}(ξ) = i (ξ_j · g α ξ + α_j · g (α − e_j) ξ)`,

which is `∂^α_ξ(i ξ_j \widehat{f^0})` once `g β = ∂^β_ξ\widehat{f^0}` — the Leibniz rule has only
these two terms because `∂^γ_ξ ξ_j = 0` for `|γ| ≥ 2`.

Regime: every `g`, `α`, `ξ`. The second term is **automatically absent when `α_j = 0`**, since its
coefficient is the cast `(α j : ℂ)`; `α - Pi.single j 1` uses truncated `ℕ` subtraction and is
never evaluated with a negative index. -/
noncomputable def phiOf (g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ) (α : Fin d → ℕ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d) :=
  fun ξ => WithLp.toLp 2 fun j : Fin d =>
    Complex.I * ((ξ j : ℂ) * g α ξ + (α j : ℂ) * g (α - Pi.single j 1) ξ)

theorem phiOf_apply (g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ) (α : Fin d → ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    phiOf g α ξ j
      = Complex.I * ((ξ j : ℂ) * g α ξ + (α j : ℂ) * g (α - Pi.single j 1) ξ) := rfl

/-- **`eq:P07-Theta-alpha`, the `ℝ≥0∞` layer.** `Θ_α²` as an honest Lebesgue integral:

`Θ_α(λ)² = ∫ e^{2λ⟨ξ⟩^s}⟨ξ⟩^{2σ+2}‖Φ(ξ)‖² dξ`,

written with the residual weight of `eq:P07-split` so that it is literally what
`weightedCoeffSq_background_le`'s velocity integral produces
(`sobolevGevreyWeight_zero_sq` is the display identity).

Regime: every `σ, λ, s, Φ`. **May be `⊤`**; finiteness is `eq:P07-Theta-alpha`'s content and is
carried as a hypothesis wherever it is needed. -/
noncomputable def thetaAlphaSq (σ lam s : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s (0 : Fin d → ℤ) ξ ^ 2 * ‖Φ ξ‖ ^ 2)

/-- **`eq:P07-Theta-alpha`.** `Θ_α = (∫ e^{2λ⟨ξ⟩^s}⟨ξ⟩^{2σ+2}‖Φ(ξ)‖²dξ)^{1/2}`.
Regime: every `σ, λ, s, Φ`. **Junk (`0`) when `thetaAlphaSq = ⊤`** — see the module docstring. -/
noncomputable def ThetaAlpha (σ lam s : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) : ℝ :=
  Real.sqrt (thetaAlphaSq σ lam s Φ).toReal

theorem ThetaAlpha_nonneg (σ lam s : ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) : 0 ≤ ThetaAlpha σ lam s Φ :=
  Real.sqrt_nonneg _

/-- **`eq:P07-Theta0`, the `ℝ≥0∞` layer**, one multi-index at a time:
`∫ e^{2λ₁⟨ξ⟩^s}⟨ξ⟩^{2σ+4}|h(ξ)|²dξ`. Note the exponent `2σ+4 = 2(σ+2)`, one power *more* than
`Θ_α`'s `2σ+2`: correction (C3) of the source, and consistent with `eq:P07-Phi-bound`, where
`⟨ξ⟩^{σ+1}‖Φ_α‖` is bounded by `⟨ξ⟩^{σ+2}` times derivatives of `f̂⁰`.
Regime: every `σ, λ₁, s, h`. **May be `⊤`.** -/
noncomputable def thetaZeroSq (σ lam1 s : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (Real.exp (2 * lam1 * jbr ξ ^ s) * jbr ξ ^ (2 * σ + 4) * ‖h ξ‖ ^ 2)

/-- **`eq:P07-Theta0`.**
`Θ⁰ = max_{|β| ≤ m}(∫ e^{2λ₁⟨ξ⟩^s}⟨ξ⟩^{2σ+4}|∂^β_ξ f̂⁰(ξ)|² dξ)^{1/2}`,
the maximum being over the finite index set `MultiIndex.multiIndexLeDeg d m` (nonempty: it contains
the zero multi-index, which is what makes `Finset.sup'` available).

Regime: every `m, σ, λ₁, s, g`. **Junk (`0`) on the summands whose `thetaZeroSq` is `⊤`** — which
is why `ThetaAlpha_le` carries the finiteness of `thetaZeroSq`, i.e. `ass:P07-f0`(F0b) itself. -/
noncomputable def ThetaZero (m : ℕ) (σ lam1 s : ℝ)
    (g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  (multiIndexLeDeg d m).sup'
    ⟨fun _ => 0, by simp [mem_multiIndexLeDeg]⟩
    fun β => Real.sqrt (thetaZeroSq σ lam1 s (g β)).toReal

theorem ThetaZero_nonneg (m : ℕ) (σ lam1 s : ℝ)
    (g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ) : 0 ≤ ThetaZero m σ lam1 s g := by
  rw [ThetaZero]
  refine Finset.le_sup'_of_le _ (b := fun _ => 0) ?_ (Real.sqrt_nonneg _)
  simp [mem_multiIndexLeDeg]

/-- Each `|β| ≤ m` summand of `Θ⁰` is `≤ Θ⁰`. Regime: `β ∈ multiIndexLeDeg d m`. -/
theorem sqrt_thetaZeroSq_le_ThetaZero {m : ℕ} (σ lam1 s : ℝ)
    (g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ) {β : Fin d → ℕ}
    (hβ : β ∈ multiIndexLeDeg d m) :
    Real.sqrt (thetaZeroSq σ lam1 s (g β)).toReal ≤ ThetaZero m σ lam1 s g := by
  rw [ThetaZero]
  exact Finset.le_sup' (fun β => Real.sqrt (thetaZeroSq σ lam1 s (g β)).toReal) hβ

/-! ## Two elementary `ℝ^d` inequalities used by `lem:P07-Phi` -/

/-- `‖x‖ ≤ ∑_j ‖x_j‖` on `EuclideanSpace`: the `ℓ²` norm is below the `ℓ¹` norm.
Regime: every finite dimension and every `x`. -/
theorem norm_euclidean_le_sum_norm {𝕜 : Type*} [RCLike 𝕜] (x : EuclideanSpace 𝕜 (Fin d)) :
    ‖x‖ ≤ ∑ j, ‖x j‖ := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ∑ j, ‖x j‖ ^ 2 ≤ (∑ j, ‖x j‖) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  calc Real.sqrt (∑ j, ‖x j‖ ^ 2) ≤ Real.sqrt ((∑ j, ‖x j‖) ^ 2) := Real.sqrt_le_sqrt h1
    _ = ∑ j, ‖x j‖ := Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- `∑_j |ξ_j| ≤ √d |ξ|`, the Cauchy–Schwarz step of `lem:P07-Phi`'s proof.
Regime: every `ξ ∈ ℝ^d`. -/
theorem sum_abs_le_sqrt_dim_mul_norm (ξ : EuclideanSpace ℝ (Fin d)) :
    ∑ j, |ξ j| ≤ Real.sqrt d * ‖ξ‖ := by
  have hnormsq : ‖ξ‖ ^ 2 = ∑ j, |ξ j| ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs]
  have hcheb : (∑ j, |ξ j|) ^ 2 ≤ (d : ℝ) * ∑ j, |ξ j| ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun j => |ξ j|)
    simpa using h
  have hsum_nonneg : 0 ≤ ∑ j, |ξ j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hrhs : (Real.sqrt d * ‖ξ‖) ^ 2 = (d : ℝ) * ∑ j, |ξ j| ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), hnormsq]
  have hrhs_nonneg : 0 ≤ Real.sqrt d * ‖ξ‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [hcheb, hrhs, hsum_nonneg, hrhs_nonneg]

/-! ## Item 13 — `lem:P07-Phi` (`eq:P07-Phi-bound`) -/

set_option linter.unusedVariables false in
/-- **`lem:P07-Phi` / `eq:P07-Phi-bound`.** The pointwise bound on `Φ_α`:

`⟨ξ⟩^{σ+1}‖Φ_α(ξ)‖ ≤ √d ⟨ξ⟩^{σ+2}|∂^α f̂⁰(ξ)|`
`  + ∑_j α_j ⟨ξ⟩^{σ+2}|∂^{α-e_j} f̂⁰(ξ)|`.

Regime: `0 ≤ σ`; every `α`, `g`, `ξ`. **The sum runs over all `j : Fin d`, which is the source's
`∑_{j : α_j ≥ 1}` on the nose**: the omitted terms carry the factor `α_j = 0`, so both sums are the
same real number.

Proof, as in the tex: `‖Φ_α‖ ≤ ∑_j‖Φ_{α,j}‖` (`norm_euclidean_le_sum_norm`), then
`∑_j|ξ_j| ≤ √d|ξ| ≤ √d⟨ξ⟩` (`sum_abs_le_sqrt_dim_mul_norm`, `|ξ| ≤ ⟨ξ⟩`), then multiply by
`⟨ξ⟩^{σ+1}` and use `1 ≤ ⟨ξ⟩` to raise `⟨ξ⟩^{σ+1}` to `⟨ξ⟩^{σ+2}` on the second group.

`hσ` is carried because `ass:P07-params` states `σ ≥ 0`; the proof consumes only `1 ≤ ⟨ξ⟩` and
`σ+1 ≤ σ+2`, hence the linter suppression. -/
theorem norm_phi_le {σ : ℝ} (hσ : 0 ≤ σ) (g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    jbr ξ ^ (σ + 1) * ‖phiOf g α ξ‖
      ≤ Real.sqrt d * jbr ξ ^ (σ + 2) * ‖g α ξ‖
        + ∑ j, (α j : ℝ) * jbr ξ ^ (σ + 2) * ‖g (α - Pi.single j 1) ξ‖ := by
  have hjbr1 : (1 : ℝ) ≤ jbr ξ := one_le_jbr ξ
  have hjbrpos : 0 < jbr ξ := jbr_pos ξ
  have hnormle : ‖ξ‖ ≤ jbr ξ := by
    rw [jbr]
    calc ‖ξ‖ = Real.sqrt (‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
      _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
  -- componentwise bound
  have hcomp : ∀ j : Fin d, ‖phiOf g α ξ j‖
      ≤ |ξ j| * ‖g α ξ‖ + (α j : ℝ) * ‖g (α - Pi.single j 1) ξ‖ := by
    intro j
    rw [phiOf_apply, norm_mul, Complex.norm_I, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
  -- `‖Φ_α‖ ≤ ∑_j |ξ_j| ‖g α ξ‖ + ∑_j α_j ‖g (α−e_j) ξ‖`
  have hsplit : ‖phiOf g α ξ‖
      ≤ (∑ j, |ξ j|) * ‖g α ξ‖ + ∑ j, (α j : ℝ) * ‖g (α - Pi.single j 1) ξ‖ := by
    refine (norm_euclidean_le_sum_norm (phiOf g α ξ)).trans ?_
    calc ∑ j, ‖phiOf g α ξ j‖
        ≤ ∑ j, (|ξ j| * ‖g α ξ‖ + (α j : ℝ) * ‖g (α - Pi.single j 1) ξ‖) :=
          Finset.sum_le_sum fun j _ => hcomp j
      _ = (∑ j, |ξ j|) * ‖g α ξ‖ + ∑ j, (α j : ℝ) * ‖g (α - Pi.single j 1) ξ‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
  -- `∑_j |ξ_j| ≤ √d ⟨ξ⟩`
  have hcs : ∑ j, |ξ j| ≤ Real.sqrt d * jbr ξ :=
    (sum_abs_le_sqrt_dim_mul_norm ξ).trans
      (mul_le_mul_of_nonneg_left hnormle (Real.sqrt_nonneg _))
  -- `⟨ξ⟩^{σ+1} · ⟨ξ⟩ = ⟨ξ⟩^{σ+2}` and `⟨ξ⟩^{σ+1} ≤ ⟨ξ⟩^{σ+2}`
  set P : ℝ := jbr ξ ^ (σ + 1) with hPdef
  set Q : ℝ := jbr ξ ^ (σ + 2) with hQdef
  have hPQ : P * jbr ξ = Q := by
    rw [hPdef, hQdef, show (σ + 2 : ℝ) = (σ + 1) + 1 by ring,
      Real.rpow_add hjbrpos (σ + 1) 1, Real.rpow_one]
  have hPle : P ≤ Q := by
    rw [hPdef, hQdef]
    exact Real.rpow_le_rpow_of_exponent_le hjbr1 (by linarith)
  have hPnonneg : 0 ≤ P := by
    rw [hPdef]
    exact (Real.rpow_pos_of_pos hjbrpos _).le
  set S : ℝ := ∑ j, (α j : ℝ) * ‖g (α - Pi.single j 1) ξ‖ with hSdef
  have hSnonneg : 0 ≤ S := by
    rw [hSdef]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  -- assemble
  have hstep1 : P * ‖phiOf g α ξ‖ ≤ P * ((Real.sqrt d * jbr ξ) * ‖g α ξ‖ + S) := by
    refine mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add ?_ le_rfl)) hPnonneg
    exact mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
  have hstep2 : P * ((Real.sqrt d * jbr ξ) * ‖g α ξ‖ + S)
      = Real.sqrt d * Q * ‖g α ξ‖ + P * S := by
    rw [← hPQ]
    ring
  have hstep3 : P * S ≤ ∑ j, (α j : ℝ) * Q * ‖g (α - Pi.single j 1) ξ‖ := by
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hterm : 0 ≤ (α j : ℝ) * ‖g (α - Pi.single j 1) ξ‖ :=
      mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    calc P * ((α j : ℝ) * ‖g (α - Pi.single j 1) ξ‖)
        ≤ Q * ((α j : ℝ) * ‖g (α - Pi.single j 1) ξ‖) :=
          mul_le_mul_of_nonneg_right hPle hterm
      _ = (α j : ℝ) * Q * ‖g (α - Pi.single j 1) ξ‖ := by ring
  calc P * ‖phiOf g α ξ‖ ≤ Real.sqrt d * Q * ‖g α ξ‖ + P * S := hstep2 ▸ hstep1
    _ ≤ Real.sqrt d * Q * ‖g α ξ‖
          + ∑ j, (α j : ℝ) * Q * ‖g (α - Pi.single j 1) ξ‖ := add_le_add le_rfl hstep3

end LandauDamping.Background
