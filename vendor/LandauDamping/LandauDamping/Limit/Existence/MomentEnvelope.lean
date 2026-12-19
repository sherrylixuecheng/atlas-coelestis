import LandauDamping.Limit.Existence.Interchange
import LandauDamping.Gevrey.Nonlinear.SymbolPays

/-!
# P20 Layer E, part 3 — the per-order envelope hierarchy on the truncated `α`-range

GATE **P20-B** branch **(B-γ)**, second half. `Limit.RegProfileSolution` now quantifies its moment
fields over the finite `MultiIndex.multiIndexLeDeg d ⌊P.m⌋`, so the iterate class can carry an
envelope **per multi-index of that finite range** rather than one envelope at order zero. This
module is the calculus those per-order envelopes need: the pointwise-envelope counterpart of
`Limit/Smoothing/MomentSum.lean`'s `L²` estimates.

## The two mechanisms, and where each is spent

The moment operators are Leibniz sums, and the whole content is which factor pays for the bracket
order that `𝒟ₜ` spends:

* **`S_ε`'s derivatives are bounded outright.** `Nonlinear.sepsDerivSymbol ε γ` — the `γ`-th
  `η`-derivative of the Gaussian symbol — satisfies `|π_γ| ≤ Σ^{(|γ|)}`
  (`GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one`), with **no** bracket weight. So
  `Limit.sepsMoment` costs only the Leibniz combinatorics `Limit.sepsMomentEnv`.
* **The streaming bracket is paid twice over, differently at `γ = 0` and `γ ≠ 0`.** At `γ ≠ 0` the
  symbol itself pays: `|π_γ|·‖η − t·k‖ ≤ Σ^{(|γ|)}·⟨t⟩`
  (`Nonlinear.abs_euclidCoordDerivFamily_sepsSymbol_mul_norm_sub_smul_le`), which is
  `eq:P08-symbol-pays`. At `γ = 0` there is no derivative to pay with, and the Gaussian gain
  `⟨k,η⟩·σ_ε ≤ ε⁻¹` (`Limit.bracket_mul_sepsSymbol_le`) does it instead, at the price `ε⁻¹`.
  **That single summand is where the whole `ε`-dependence of the hierarchy sits**, exactly as
  `MATH-P18-sepsMoment-gain-N` records for the `L²` side.

Neither mechanism exists at `ε = 0`. `Limit.abs_dtSymbol_mul_abs_sepsDerivSymbol_le` is the single
lemma that collects both cases under one constant, and it is the mathematical content of the module.

## Constants

Crude on purpose: `Limit.sepsMomentEnv` is the honest Leibniz sum, and `Limit.dtSepsMomentEnv` adds
the two coefficients rather than taking their maximum and bounds the remainder's `β_j` by `|β|`.
Nothing downstream needs sharpness — the hierarchy's only job is to be finite at each order — and a
sharp constant here would inherit `MATH-P18-xlow-cardinality`'s counterexample anyway.

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every `|t| ≤ T`, every multi-index.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `lem:P00-Smap` (the regularizer bounds) in
the pointwise envelope on the coefficient carrier; `eq:P08-symbol-pays` for the `γ ≠ 0` half.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## The Japanese bracket is monotone in `|t|` -/

/-- `⟨t⟩ ≤ ⟨T⟩` whenever `|t| ≤ T`. Needed so that one horizon constant serves the whole
two-sided interval. -/
theorem jbr_le_jbr_of_abs_le {t T : ℝ} (htT : |t| ≤ T) : jbr t ≤ jbr T := by
  rw [jbr, jbr]
  refine Real.sqrt_le_sqrt ?_
  have h1 : ‖t‖ = |t| := Real.norm_eq_abs t
  have h2 : ‖T‖ = |T| := Real.norm_eq_abs T
  have hT : |t| ≤ |T| := le_trans htT (le_abs_self T)
  rw [h1, h2]
  nlinarith [abs_nonneg t, abs_nonneg T]

/-! ## The mathematical content: the streaming bracket is paid by the symbol -/

/-- **The streaming symbol against a Gaussian-symbol derivative, bounded with no bracket left
over.**

    ‖i(η − t·k)_j‖ · |π_γ(k,η)| ≤ ((1+T)·ε⁻¹ + ⟨T⟩) · Σ^{(|γ|)}   for `|t| ≤ T`.

Two cases, and they are paid by different mechanisms:

* `γ = 0`: `π_0 = σ_ε`, there is no derivative to pay with, and the **Gaussian gain**
  `⟨k,η⟩·σ_ε ≤ ε⁻¹` does it. This is the only `ε`-dependent summand of the whole hierarchy.
* `γ ≠ 0`: **`eq:P08-symbol-pays`** — the symbol's own derivative absorbs `‖η − t·k‖` outright,
  at the `ε`-free price `Σ^{(|γ|)}·⟨t⟩`.

Collecting them under the single constant `(1+T)ε⁻¹ + ⟨T⟩` costs `Σ^{(0)} = 1` at `γ = 0` and
nothing at `γ ≠ 0`. -/
theorem abs_dtSymbol_mul_abs_sepsDerivSymbol_le {ε t T : ℝ} (hε : 0 < ε) (htT : |t| ≤ T)
    (γ : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ‖Nonlinear.dtSymbol t k η j‖ * |Nonlinear.sepsDerivSymbol ε γ k η|
      ≤ ((1 + T) * ε⁻¹ + jbr T) * GaussianSymbol.SigmaConst d (∑ i, γ i) := by
  classical
  have hT0 : (0 : ℝ) ≤ T := le_trans (abs_nonneg t) htT
  have hεinv : (0 : ℝ) ≤ ε⁻¹ := by positivity
  have hT1 : (0 : ℝ) ≤ 1 + T := by linarith
  have hjbr : (0 : ℝ) ≤ jbr T := le_of_lt (jbr_pos T)
  by_cases hγ : γ = 0
  · subst hγ
    have hz : Nonlinear.sepsDerivSymbol ε (0 : Fin d → ℕ) k η = sepsSymbol ε k η :=
      Nonlinear.sepsDerivSymbol_zero ε k η
    have hsum : (∑ i, (0 : Fin d → ℕ) i) = 0 := by simp
    have hσ0 : (0 : ℝ) ≤ sepsSymbol ε k η := sepsSymbol_nonneg ε k η
    have hsym : ‖Nonlinear.dtSymbol t k η j‖ ≤ (1 + T) * mixedBracket k η := by
      refine le_trans (norm_dtSymbol_le t k η j) ?_
      exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self t]) (mixedBracket_nonneg k η)
    rw [hz, hsum, GaussianSymbol.SigmaConst_zero, mul_one, abs_of_nonneg hσ0]
    calc ‖Nonlinear.dtSymbol t k η j‖ * sepsSymbol ε k η
        ≤ ((1 + T) * mixedBracket k η) * sepsSymbol ε k η :=
          mul_le_mul_of_nonneg_right hsym hσ0
      _ = (1 + T) * (mixedBracket k η * sepsSymbol ε k η) := by ring
      _ ≤ (1 + T) * ε⁻¹ :=
          mul_le_mul_of_nonneg_left (bracket_mul_sepsSymbol_le hε k η) hT1
      _ ≤ (1 + T) * ε⁻¹ + jbr T := by linarith
  · have hcoord : ‖Nonlinear.dtSymbol t k η j‖ ≤ ‖η - t • latticeToEuclidean k‖ := by
      rw [Nonlinear.dtSymbol_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have h := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin d => ℝ)
        (η - t • latticeToEuclidean k) j
      rwa [Real.norm_eq_abs] at h
    have hpays : |Nonlinear.sepsDerivSymbol ε γ k η| * ‖η - t • latticeToEuclidean k‖
        ≤ GaussianSymbol.SigmaConst d (∑ i, γ i) * jbr t := by
      rw [Nonlinear.sepsDerivSymbol_apply]
      exact Nonlinear.abs_euclidCoordDerivFamily_sepsSymbol_mul_norm_sub_smul_le γ hγ hε t k η
    have hSig : (0 : ℝ) ≤ GaussianSymbol.SigmaConst d (∑ i, γ i) :=
      GaussianSymbol.SigmaConst_nonneg _ _
    calc ‖Nonlinear.dtSymbol t k η j‖ * |Nonlinear.sepsDerivSymbol ε γ k η|
        ≤ ‖η - t • latticeToEuclidean k‖ * |Nonlinear.sepsDerivSymbol ε γ k η| :=
          mul_le_mul_of_nonneg_right hcoord (abs_nonneg _)
      _ = |Nonlinear.sepsDerivSymbol ε γ k η| * ‖η - t • latticeToEuclidean k‖ := by ring
      _ ≤ GaussianSymbol.SigmaConst d (∑ i, γ i) * jbr t := hpays
      _ ≤ GaussianSymbol.SigmaConst d (∑ i, γ i) * jbr T :=
          mul_le_mul_of_nonneg_left (jbr_le_jbr_of_abs_le htT) hSig
      _ ≤ ((1 + T) * ε⁻¹ + jbr T) * GaussianSymbol.SigmaConst d (∑ i, γ i) := by
          have h1 : (0 : ℝ) ≤ (1 + T) * ε⁻¹ := mul_nonneg hT1 hεinv
          nlinarith [hSig, hjbr, h1]

/-! ## The `S_ε`-moment envelope constant -/

/-- **The Leibniz constant of `Limit.sepsMoment` in the envelope:**

    Λ(α, S) = Σ_{γ ≤ α} C(α,γ) · Σ^{(|γ|)} · S(α − γ) .

`S` is the envelope budget indexed by multi-index. Finite because `Finset.Iic α` is. -/
def sepsMomentEnv (d : ℕ) (α : Fin d → ℕ) (S : (Fin d → ℕ) → ℝ) : ℝ :=
  ∑ γ ∈ Finset.Iic α,
    ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ j, γ j) * S (α - γ)

theorem sepsMomentEnv_nonneg (d : ℕ) (α : Fin d → ℕ) {S : (Fin d → ℕ) → ℝ}
    (hS : ∀ β, 0 ≤ S β) : 0 ≤ sepsMomentEnv d α S := by
  refine Finset.sum_nonneg fun γ _ => ?_
  have h1 : (0 : ℝ) ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ GaussianSymbol.SigmaConst d (∑ j, γ j) := GaussianSymbol.SigmaConst_nonneg _ _
  have h3 := hS (α - γ)
  positivity

/-! ## `S_ε`'s moment family in the envelope -/

/-- **One Leibniz term of `Limit.sepsMoment`, in the envelope.** `|π_γ| ≤ Σ^{(|γ|)}` with **no
bracket weight**, so the whole cost is the combinatorial coefficient. -/
theorem envBound_sepsMomentTerm {ε q0 S : ℝ} (hε : 0 < ε) (α γ : Fin d → ℕ)
    {c : MixedCoeffField d d} (h : EnvBound q0 S c) :
    EnvBound q0 (((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ j, γ j) * S)
      (sepsMomentTerm ε α γ c) := by
  intro k η
  have hS0 : (0 : ℝ) ≤ S := h.nonneg
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hM : (0 : ℝ) ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsym : |Nonlinear.sepsDerivSymbol ε γ k η| ≤ GaussianSymbol.SigmaConst d (∑ j, γ j) := by
    rw [Nonlinear.sepsDerivSymbol_apply]
    exact GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one γ hε k η
  have hnorm : ‖sepsMomentTerm ε α γ c k η‖
      = ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
          * |Nonlinear.sepsDerivSymbol ε γ k η| * ‖c k η‖ := by
    simp only [sepsMomentTerm, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  calc mixedBracket k η ^ q0
        * (((Nonlinear.multiChoose α γ : ℕ) : ℝ)
            * |Nonlinear.sepsDerivSymbol ε γ k η| * ‖c k η‖)
      = ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * |Nonlinear.sepsDerivSymbol ε γ k η|
          * (mixedBracket k η ^ q0 * ‖c k η‖) := by ring
    _ ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * |Nonlinear.sepsDerivSymbol ε γ k η| * S := by
        refine mul_le_mul_of_nonneg_left (h k η) ?_
        exact mul_nonneg hM (abs_nonneg _)
    _ ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ j, γ j) * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsym hM) hS0

/-- **`S_ε`'s moment family is envelope-bounded at every order**, with the Leibniz constant. -/
theorem envBound_sepsMoment {ε q0 : ℝ} (hε : 0 < ε) {S : (Fin d → ℕ) → ℝ}
    {b : (Fin d → ℕ) → MixedCoeffField d d} (hb : ∀ β, EnvBound q0 (S β) (b β))
    (α : Fin d → ℕ) :
    EnvBound q0 (sepsMomentEnv d α S) (sepsMoment ε b α) := by
  classical
  intro k η
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have heq : sepsMoment ε b α k η
      = ∑ γ ∈ Finset.Iic α, sepsMomentTerm ε α γ (b (α - γ)) k η := by
    rw [sepsMoment_eq_finsetSum_term]
  rw [heq]
  have hstep : mixedBracket k η ^ q0
        * ‖∑ γ ∈ Finset.Iic α, sepsMomentTerm ε α γ (b (α - γ)) k η‖
      ≤ ∑ γ ∈ Finset.Iic α,
          mixedBracket k η ^ q0 * ‖sepsMomentTerm ε α γ (b (α - γ)) k η‖ := by
    calc mixedBracket k η ^ q0
          * ‖∑ γ ∈ Finset.Iic α, sepsMomentTerm ε α γ (b (α - γ)) k η‖
        ≤ mixedBracket k η ^ q0
            * ∑ γ ∈ Finset.Iic α, ‖sepsMomentTerm ε α γ (b (α - γ)) k η‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw0
      _ = ∑ γ ∈ Finset.Iic α,
            mixedBracket k η ^ q0 * ‖sepsMomentTerm ε α γ (b (α - γ)) k η‖ := by
          rw [Finset.mul_sum]
  refine le_trans hstep ?_
  rw [sepsMomentEnv]
  exact Finset.sum_le_sum fun γ _ => envBound_sepsMomentTerm hε α γ (hb (α - γ)) k η

/-! ## The composite `𝒟ₜ S_ε` at every order -/

/-- **The streaming multiplier against one Leibniz term of `S_ε`'s moment family.** The bracket that
`𝒟ₜ` spends is paid inside the product `‖i(η−t·k)_j‖·|π_γ|`, by
`Limit.abs_dtSymbol_mul_abs_sepsDerivSymbol_le` — so **no order is lost** and the envelope closes at
the same `q0`. -/
theorem envBound_dtSymbol_mul_sepsMomentTerm {ε q0 t T S : ℝ} (hε : 0 < ε) (htT : |t| ≤ T)
    (β γ : Fin d → ℕ) {c : MixedCoeffField d d} (h : EnvBound q0 S c) (j : Fin d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k η ^ q0
        * (‖Nonlinear.dtSymbol t k η j‖ * ‖sepsMomentTerm ε β γ c k η‖)
      ≤ ((1 + T) * ε⁻¹ + jbr T)
          * (((Nonlinear.multiChoose β γ : ℕ) : ℝ)
              * GaussianSymbol.SigmaConst d (∑ i, γ i) * S) := by
  have hS0 : (0 : ℝ) ≤ S := h.nonneg
  have hM : (0 : ℝ) ≤ ((Nonlinear.multiChoose β γ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hkey := abs_dtSymbol_mul_abs_sepsDerivSymbol_le hε htT γ k η j
  have hnorm : ‖sepsMomentTerm ε β γ c k η‖
      = ((Nonlinear.multiChoose β γ : ℕ) : ℝ)
          * |Nonlinear.sepsDerivSymbol ε γ k η| * ‖c k η‖ := by
    simp only [sepsMomentTerm, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  calc mixedBracket k η ^ q0
        * (‖Nonlinear.dtSymbol t k η j‖
            * (((Nonlinear.multiChoose β γ : ℕ) : ℝ)
                * |Nonlinear.sepsDerivSymbol ε γ k η| * ‖c k η‖))
      = ((Nonlinear.multiChoose β γ : ℕ) : ℝ)
          * (‖Nonlinear.dtSymbol t k η j‖ * |Nonlinear.sepsDerivSymbol ε γ k η|)
          * (mixedBracket k η ^ q0 * ‖c k η‖) := by ring
    _ ≤ ((Nonlinear.multiChoose β γ : ℕ) : ℝ)
          * (‖Nonlinear.dtSymbol t k η j‖ * |Nonlinear.sepsDerivSymbol ε γ k η|) * S := by
        refine mul_le_mul_of_nonneg_left (h k η) ?_
        exact mul_nonneg hM (mul_nonneg (norm_nonneg _) (abs_nonneg _))
    _ ≤ ((Nonlinear.multiChoose β γ : ℕ) : ℝ)
          * (((1 + T) * ε⁻¹ + jbr T) * GaussianSymbol.SigmaConst d (∑ i, γ i)) * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkey hM) hS0
    _ = ((1 + T) * ε⁻¹ + jbr T)
          * (((Nonlinear.multiChoose β γ : ℕ) : ℝ)
              * GaussianSymbol.SigmaConst d (∑ i, γ i) * S) := by ring

/-- A two-term envelope combination, stated abstractly so that the elaborator never sees the two
giant coefficient expressions at once. Purely arithmetic, and it is a performance measure: with the
two sides inlined, `linarith` on the assembled goal exceeds the heartbeat budget. -/
theorem envBound_add_aux {w A B K1 K2 : ℝ} (hw : 0 ≤ w) {z1 z2 : ℂ}
    (hA : ‖z1‖ ≤ A) (hB : ‖z2‖ ≤ B) (h1 : w * A ≤ K1) (h2 : w * B ≤ K2) :
    w * ‖z1 + z2‖ ≤ K1 + K2 := by
  have hstep : w * ‖z1 + z2‖ ≤ w * (A + B) := by
    refine mul_le_mul_of_nonneg_left ?_ hw
    exact le_trans (norm_add_le z1 z2) (add_le_add hA hB)
  have hdist : w * (A + B) = w * A + w * B := by ring
  linarith

/-- **The envelope constant of `𝒟ₜ S_ε` at order `β`:**

    ((1+T)·ε⁻¹ + ⟨T⟩)·Λ(β, S) + |β|·R ,

where `R` is any bound for the one-step-lower constants `Λ(β − e_i, S)`. Taking `R` as a parameter
rather than as `Σ_i Λ(β − e_i, S)` is deliberate: the caller has a finite range and can supply a
max, and it keeps `Σ^{(·)}` -- a `Finset.fold max` -- out of the unifier, which otherwise blows the
heartbeat budget. -/
def dtSepsMomentEnv (d : ℕ) (T ε : ℝ) (β : Fin d → ℕ) (S : (Fin d → ℕ) → ℝ) (R : ℝ) : ℝ :=
  ((1 + T) * ε⁻¹ + jbr T) * sepsMomentEnv d β S + ((∑ i, β i : ℕ) : ℝ) * R

/-- **`𝒟ₜ S_ε` is envelope-bounded at every order, at the same `q0`.**

The pointwise-envelope counterpart of the landed `Limit.xlowNorm_dtMoment_sepsMoment_le`, and the
step that makes the hierarchy close: the order that `𝒟ₜ` spends is returned inside each Leibniz
term, by the symbol at `γ ≠ 0` and by the Gaussian gain at `γ = 0`. -/
theorem envBound_dtMoment_sepsMoment {ε q0 t T : ℝ} (hε : 0 < ε) (htT : |t| ≤ T)
    {S : (Fin d → ℕ) → ℝ}
    {b : (Fin d → ℕ) → MixedCoeffField d d} (hb : ∀ β, EnvBound q0 (S β) (b β))
    (β : Fin d → ℕ) (j : Fin d) {R : ℝ}
    (hR : ∀ i : Fin d, sepsMomentEnv d (β - Pi.single i 1) S ≤ R) :
    EnvBound q0 (dtSepsMomentEnv d T ε β S R) (dtMoment t (sepsMoment ε b) β j) := by
  classical
  intro k η
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hT0 : (0 : ℝ) ≤ T := le_trans (abs_nonneg t) htT
  -- the streaming half
  have hAsum : mixedBracket k η ^ q0
        * (‖Nonlinear.dtSymbol t k η j‖ * ‖sepsMoment ε b β k η‖)
      ≤ ((1 + T) * ε⁻¹ + jbr T) * sepsMomentEnv d β S := by
    have hexp : sepsMoment ε b β k η
        = ∑ γ ∈ Finset.Iic β, sepsMomentTerm ε β γ (b (β - γ)) k η := by
      rw [sepsMoment_eq_finsetSum_term]
    have hstep : mixedBracket k η ^ q0
          * (‖Nonlinear.dtSymbol t k η j‖ * ‖sepsMoment ε b β k η‖)
        ≤ ∑ γ ∈ Finset.Iic β, mixedBracket k η ^ q0
            * (‖Nonlinear.dtSymbol t k η j‖ * ‖sepsMomentTerm ε β γ (b (β - γ)) k η‖) := by
      rw [hexp]
      have hn : ‖∑ γ ∈ Finset.Iic β, sepsMomentTerm ε β γ (b (β - γ)) k η‖
          ≤ ∑ γ ∈ Finset.Iic β, ‖sepsMomentTerm ε β γ (b (β - γ)) k η‖ := norm_sum_le _ _
      calc mixedBracket k η ^ q0
            * (‖Nonlinear.dtSymbol t k η j‖
                * ‖∑ γ ∈ Finset.Iic β, sepsMomentTerm ε β γ (b (β - γ)) k η‖)
          ≤ mixedBracket k η ^ q0
              * (‖Nonlinear.dtSymbol t k η j‖
                  * ∑ γ ∈ Finset.Iic β, ‖sepsMomentTerm ε β γ (b (β - γ)) k η‖) := by
            refine mul_le_mul_of_nonneg_left ?_ hw0
            exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
        _ = ∑ γ ∈ Finset.Iic β, mixedBracket k η ^ q0
              * (‖Nonlinear.dtSymbol t k η j‖
                  * ‖sepsMomentTerm ε β γ (b (β - γ)) k η‖) := by
            rw [Finset.mul_sum, Finset.mul_sum]
    refine le_trans hstep ?_
    have hterm := fun γ (_ : γ ∈ Finset.Iic β) =>
      envBound_dtSymbol_mul_sepsMomentTerm hε htT β γ (hb (β - γ)) j k η
    refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
    rw [sepsMomentEnv, Finset.mul_sum]
  -- the remainder half
  have hBsum : mixedBracket k η ^ q0
        * ‖((β j : ℕ) : ℂ) * sepsMoment ε b (β - Pi.single j 1) k η‖
      ≤ ((∑ i, β i : ℕ) : ℝ) * R := by
    have hval : mixedBracket k η ^ q0
          * ‖((β j : ℕ) : ℂ) * sepsMoment ε b (β - Pi.single j 1) k η‖
        = ((β j : ℕ) : ℝ)
            * (mixedBracket k η ^ q0 * ‖sepsMoment ε b (β - Pi.single j 1) k η‖) := by
      rw [norm_mul, Complex.norm_natCast]
      ring
    rw [hval]
    have hj : ((β j : ℕ) : ℝ) ≤ ((∑ i, β i : ℕ) : ℝ) := by
      have h := Finset.single_le_sum (f := fun i : Fin d => β i)
        (fun i _ => Nat.zero_le (β i)) (Finset.mem_univ j)
      exact Nat.cast_le.mpr h
    have hle : mixedBracket k η ^ q0 * ‖sepsMoment ε b (β - Pi.single j 1) k η‖ ≤ R :=
      le_trans (envBound_sepsMoment hε hb (β - Pi.single j 1) k η) (hR j)
    refine mul_le_mul hj hle ?_ (Nat.cast_nonneg _)
    exact mul_nonneg hw0 (norm_nonneg _)
  -- assemble
  have hval : dtMoment t (sepsMoment ε b) β j k η
      = Nonlinear.dtSymbol t k η j * sepsMoment ε b β k η
        + ((β j : ℕ) : ℂ) * sepsMoment ε b (β - Pi.single j 1) k η :=
    dtMoment_apply t (sepsMoment ε b) β j k η
  rw [hval, dtSepsMomentEnv]
  exact envBound_add_aux hw0 (le_of_eq (norm_mul _ _)) le_rfl hAsum hBsum

end

end Limit

end LandauDamping
