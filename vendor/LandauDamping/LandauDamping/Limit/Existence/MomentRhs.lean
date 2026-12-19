import LandauDamping.Limit.Existence.MomentEnvelope

/-!
# P20b Layer I2 — the per-order closure table for `eq:reg-profile`'s vector field

Blueprint items 6–10 of `_formalization/p20b_moment_hierarchy_and_gevrey.blueprint.md`. The landed
`Limit/Existence/Rhs.lean` closes the envelope at the multi-index `α = 0`; this module closes it at
**every** `α`, which is what the graded Picard iteration of Layers I5–I7 iterates.

## Nothing here is a new estimate

Every bound below is a composition of landed general-`α` lemmas — that is the packet's §0.2/§0.9
measurement, and it is why this layer is the cheapest of Part A:

* the shear is already general in the sheared family (`Limit.envBound_shearDot_of_support`);
* `S_ε`'s moment family and `𝒟ₜ S_ε`'s moment family already have general-`α` Leibniz constants
  (`Limit.envBound_sepsMoment`, `Limit.envBound_dtMoment_sepsMoment`);
* the equilibrium's velocity gradient at index `α` is `gradVCoeff`'s own definition read in the
  envelope (item 6).

## One sharpening was necessary, and it is the whole content of the triangularity

⚠ **`Limit.envBound_dtMoment_sepsMoment`'s `hR` hypothesis is over-strong for a *graded* budget,
and this was measured here rather than anticipated by the blueprint.** The landed lemma asks for

    hR : ∀ i, sepsMomentEnv d (β − e_i) S ≤ R ,

but `β − Pi.single i 1` is **truncated** `ℕ` subtraction, so at an `i` with `β i = 0` the index is
`β` itself and the hypothesis demands `R` dominate the budget at the *same* total order. Feeding
that into the recursion of Layer I3 would put an order-dependent factor on the *top*-order
coefficient,
and then no single window radius `r` satisfies `r · Top ≤ 1/2` at every order — i.e. "one horizon
serves every order" (§0.3/§0.4) would be false.

The sharpening is `Limit.envBound_dtMoment_sepsMoment_lower`: `dtMoment`'s remainder carries the
factor `β j`, which **vanishes exactly when the index fails to descend**, so `R` need only dominate
`sepsMomentEnv d (β − e_i) S` at the `i` with `β i ≠ 0`, where the total order is genuinely
`|β| − 1`. `Limit.envBound_dtSymbol_mul_sepsMoment` is the streaming half of the landed proof,
extracted so that the `β j = 0` branch can use it on its own.

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every `t` with `|t| ≤ T` (**absolute** role, §2 of the
blueprint — no base time enters this layer under either branch of GATE P20b-E), every `W` with
`C_W > 0` and `γ ≥ 1`, every multi-index.

Budgets: the equilibrium's `Sf0 : ℕ → ℝ` is indexed by the **total order** (blueprint §2's
convention), while the solution's `S R : (Fin d → ℕ) → ℝ` stay multi-index-indexed because
`Limit.sepsMomentEnv`/`Limit.dtSepsMomentEnv` take multi-index budgets; Layer I3 instantiates
them at `fun γ => Ŝ (∑ j, γ j)` and collapses.

## Divergences from the blueprint's item text, disclosed

* item 9's `rhsMomentEnvConst` carries `Sf0 : ℕ → ℝ` (order-indexed) rather than
  `(Fin d → ℕ) → ℝ`, matching item 6 and blueprint §2's order-index convention;
* item 9's optional `_le_of_le` (monotonicity in the absolute horizon `T`) is **not** provided: the
  re-issue's own measurement is that the landed `Limit.exists_picardSetup` no longer coarsens from
  `T = 1`, so item 25 does not spend it (blueprint §7, "Down").

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile` / `def:P15-eqn`
(`:257–279`), at every velocity moment; `eq:P07-leibniz` for item 6;
`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `lem:P00-Smap` for the regularizer bounds.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Item 6 — the equilibrium's velocity gradient at every order -/

/-- **`eq:P07-leibniz` in the envelope, at every multi-index.**

`gradVCoeff f0 α j (k,η) = i·η_j·f⁰_α(k,η) + α_j·f⁰_{α−e_j}(k,η)`: the first summand spends the
extra order `q0 + 1 → q0` on `|η_j| ≤ ⟨k,η⟩` exactly as the landed
`Limit.envBound_gradVCoeff_zero` does,
and the second is a lower-order moment with the integer coefficient `α_j ≤ |α|`.

Faithfulness: exact — this is the envelope form of `gradVCoeff`'s own definition. -/
theorem envBound_gradVCoeff {q0 : ℝ} {Sf0 : ℕ → ℝ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hmono : Monotone Sf0)
    (hf0 : ∀ α : Fin d → ℕ, EnvBound (q0 + 1) (Sf0 (∑ j, α j)) (f0 α)) (α : Fin d → ℕ)
    (j : Fin d) :
    EnvBound q0 ((1 + ((∑ i, α i : ℕ) : ℝ)) * Sf0 (∑ i, α i)) (gradVCoeff f0 α j) := by
  intro k η
  have hbr0 : (0 : ℝ) ≤ mixedBracket k η := mixedBracket_nonneg k η
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 := Real.rpow_nonneg hbr0 _
  have hsplit : mixedBracket k η ^ (q0 + 1) = mixedBracket k η ^ q0 * mixedBracket k η :=
    Real.rpow_add_one (mixedBracket_pos k η).ne' q0
  have hcoord : ‖((η j : ℝ) : ℂ)‖ ≤ mixedBracket k η := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin d => ℝ) η j
    rw [Real.norm_eq_abs] at h
    exact le_trans h (norm_le_mixedBracket k η)
  -- the first summand: the extra order pays for the coordinate
  have hA : mixedBracket k η ^ q0 * ‖Complex.I * ((η j : ℝ) : ℂ) * f0 α k η‖
      ≤ Sf0 (∑ i, α i) := by
    have hnorm : ‖Complex.I * ((η j : ℝ) : ℂ) * f0 α k η‖
        = ‖((η j : ℝ) : ℂ)‖ * ‖f0 α k η‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    rw [hnorm]
    calc mixedBracket k η ^ q0 * (‖((η j : ℝ) : ℂ)‖ * ‖f0 α k η‖)
        ≤ mixedBracket k η ^ q0 * (mixedBracket k η * ‖f0 α k η‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hw0
          exact mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)
      _ = mixedBracket k η ^ (q0 + 1) * ‖f0 α k η‖ := by rw [hsplit]; ring
      _ ≤ Sf0 (∑ i, α i) := hf0 α k η
  -- the second summand: a strictly lower-order moment with an integer coefficient
  have hlow : ∑ i, (α - Pi.single j 1 : Fin d → ℕ) i ≤ ∑ i, α i :=
    Finset.sum_le_sum fun i _ => Nat.sub_le _ _
  have hB : mixedBracket k η ^ q0 * ‖((α j : ℕ) : ℂ) * f0 (α - Pi.single j 1) k η‖
      ≤ ((∑ i, α i : ℕ) : ℝ) * Sf0 (∑ i, α i) := by
    have hnorm : mixedBracket k η ^ q0 * ‖((α j : ℕ) : ℂ) * f0 (α - Pi.single j 1) k η‖
        = ((α j : ℕ) : ℝ) * (mixedBracket k η ^ q0 * ‖f0 (α - Pi.single j 1) k η‖) := by
      rw [norm_mul, Complex.norm_natCast]
      ring
    have hj : ((α j : ℕ) : ℝ) ≤ ((∑ i, α i : ℕ) : ℝ) := by
      have h := Finset.single_le_sum (f := fun i : Fin d => α i)
        (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ j)
      exact Nat.cast_le.mpr h
    have hle : mixedBracket k η ^ q0 * ‖f0 (α - Pi.single j 1) k η‖ ≤ Sf0 (∑ i, α i) :=
      le_trans ((hf0 (α - Pi.single j 1)).mono_order (by linarith) k η) (hmono hlow)
    rw [hnorm]
    exact mul_le_mul hj hle (mul_nonneg hw0 (norm_nonneg _)) (Nat.cast_nonneg _)
  have hval : gradVCoeff f0 α j k η
      = Complex.I * ((η j : ℝ) : ℂ) * f0 α k η
        + ((α j : ℕ) : ℂ) * f0 (α - Pi.single j 1) k η := gradVCoeff_apply f0 α j k η
  rw [hval]
  calc mixedBracket k η ^ q0 * ‖Complex.I * ((η j : ℝ) : ℂ) * f0 α k η
          + ((α j : ℕ) : ℂ) * f0 (α - Pi.single j 1) k η‖
      ≤ Sf0 (∑ i, α i) + ((∑ i, α i : ℕ) : ℝ) * Sf0 (∑ i, α i) :=
        envBound_add_aux hw0 le_rfl le_rfl hA hB
    _ = (1 + ((∑ i, α i : ℕ) : ℝ)) * Sf0 (∑ i, α i) := by ring

/-! ## The two `𝒟ₜ S_ε` sharpenings -/

/-- **The streaming half of the landed `Limit.envBound_dtMoment_sepsMoment`, extracted.**

    ⟨k,η⟩^{q0}‖i(η − t·k)_j · S_ε-moment_β(k,η)‖ ≤ ((1+T)ε⁻¹ + ⟨T⟩) · Λ(β, S) ,

the bracket that `𝒟ₜ` spends being paid inside each Leibniz term by
`Limit.abs_dtSymbol_mul_abs_sepsDerivSymbol_le`. Extracted as a named lemma because the `β j = 0`
branch of `Limit.envBound_dtMoment_sepsMoment_lower` needs it without the remainder.

Faithfulness: exact (helper). -/
theorem envBound_dtSymbol_mul_sepsMoment {ε q0 t T : ℝ} (hε : 0 < ε) (htT : |t| ≤ T)
    {S : (Fin d → ℕ) → ℝ} {b : (Fin d → ℕ) → MixedCoeffField d d}
    (hb : ∀ β, EnvBound q0 (S β) (b β)) (β : Fin d → ℕ) (j : Fin d) :
    EnvBound q0 (((1 + T) * ε⁻¹ + jbr T) * sepsMomentEnv d β S)
      (fun k η => Nonlinear.dtSymbol t k η j * sepsMoment ε b β k η) := by
  classical
  intro k η
  change mixedBracket k η ^ q0 * ‖Nonlinear.dtSymbol t k η j * sepsMoment ε b β k η‖
      ≤ ((1 + T) * ε⁻¹ + jbr T) * sepsMomentEnv d β S
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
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
  rw [norm_mul]
  refine le_trans hstep ?_
  have hterm := fun γ (_ : γ ∈ Finset.Iic β) =>
    envBound_dtSymbol_mul_sepsMomentTerm hε htT β γ (hb (β - γ)) j k η
  refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
  rw [sepsMomentEnv, Finset.mul_sum]

/-- **The `𝒟ₜ S_ε` envelope with the remainder read at a genuinely lower order.**

The landed `Limit.envBound_dtMoment_sepsMoment` asks `R` to dominate `Λ(β − e_i, S)` for **every**
`i`; because `Fin d → ℕ` subtraction is truncated, at an `i` with `β i = 0` that is a demand at the
*same* total order. Here `R` is asked for only at the `i` with `β i ≠ 0`, where the total order
is genuinely `|β| − 1`.

**This is what makes the hierarchy lower-triangular**: the coefficient of the top order `Ŝ(|β|)` is
`(1+T)ε⁻¹ + ⟨T⟩`, order-independent, and everything order-dependent sits on `Ŝ(|β| − 1)`. See the
module docstring.

Faithfulness: exact (a sharpening of a landed helper; no source label). -/
theorem envBound_dtMoment_sepsMoment_lower {ε q0 t T : ℝ} (hε : 0 < ε) (htT : |t| ≤ T)
    {S : (Fin d → ℕ) → ℝ} {b : (Fin d → ℕ) → MixedCoeffField d d}
    (hb : ∀ β, EnvBound q0 (S β) (b β)) (β : Fin d → ℕ) (j : Fin d) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ i : Fin d, β i ≠ 0 → sepsMomentEnv d (β - Pi.single i 1) S ≤ R) :
    EnvBound q0 (dtSepsMomentEnv d T ε β S R) (dtMoment t (sepsMoment ε b) β j) := by
  classical
  intro k η
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hA := envBound_dtSymbol_mul_sepsMoment hε htT hb β j k η
  have hval : dtMoment t (sepsMoment ε b) β j k η
      = Nonlinear.dtSymbol t k η j * sepsMoment ε b β k η
        + ((β j : ℕ) : ℂ) * sepsMoment ε b (β - Pi.single j 1) k η :=
    dtMoment_apply t (sepsMoment ε b) β j k η
  by_cases hbj : β j = 0
  · -- the remainder's own coefficient kills it: no `R` is spent
    have hzero : dtMoment t (sepsMoment ε b) β j k η
        = Nonlinear.dtSymbol t k η j * sepsMoment ε b β k η := by
      rw [hval, hbj]
      simp
    rw [hzero, dtSepsMomentEnv]
    have hnn : (0 : ℝ) ≤ ((∑ i, β i : ℕ) : ℝ) * R := mul_nonneg (Nat.cast_nonneg _) hR0
    have := hA
    linarith
  · -- the remainder sits at the strictly lower total order `|β| − 1`
    have hB : mixedBracket k η ^ q0
          * ‖((β j : ℕ) : ℂ) * sepsMoment ε b (β - Pi.single j 1) k η‖
        ≤ ((∑ i, β i : ℕ) : ℝ) * R := by
      have hnorm : mixedBracket k η ^ q0
            * ‖((β j : ℕ) : ℂ) * sepsMoment ε b (β - Pi.single j 1) k η‖
          = ((β j : ℕ) : ℝ)
              * (mixedBracket k η ^ q0 * ‖sepsMoment ε b (β - Pi.single j 1) k η‖) := by
        rw [norm_mul, Complex.norm_natCast]
        ring
      have hj : ((β j : ℕ) : ℝ) ≤ ((∑ i, β i : ℕ) : ℝ) := by
        have h := Finset.single_le_sum (f := fun i : Fin d => β i)
          (fun i _ => Nat.zero_le (β i)) (Finset.mem_univ j)
        exact Nat.cast_le.mpr h
      have hle : mixedBracket k η ^ q0 * ‖sepsMoment ε b (β - Pi.single j 1) k η‖ ≤ R :=
        le_trans (envBound_sepsMoment hε hb (β - Pi.single j 1) k η) (hR j hbj)
      rw [hnorm]
      exact mul_le_mul hj hle (mul_nonneg hw0 (norm_nonneg _)) (Nat.cast_nonneg _)
    rw [hval, dtSepsMomentEnv]
    exact envBound_add_aux hw0 le_rfl le_rfl hA hB

/-! ## Item 7 — the quadratic term's per-order envelope constant -/

/-- **The envelope constant of `eq:reg-profile`'s quadratic term at order `α`.**

    Q(α) = Λ(α, β ↦ Σ_ε(q0,T)·C_W·S_0·Δ_ε(β, S, R_β)) ,

the outer `S_ε`'s Leibniz sum applied to the shear constant of the inner `𝒟ₜ S_ε`-moment. The `R`
slot is the one-step-lower parameter `Limit.dtSepsMomentEnv` takes, kept a parameter for the
heartbeat reason its own docstring records.

Faithfulness: exact (a definition). -/
def regQuadMomentEnv (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 T C_W S0 : ℝ)
    (S : (Fin d → ℕ) → ℝ) (R : (Fin d → ℕ) → ℝ) (α : Fin d → ℕ) : ℝ :=
  sepsMomentEnv d α
    (fun β => shearEnvConst d hε q0 T * (C_W * S0 * dtSepsMomentEnv d T ε β S (R β)))

theorem dtSepsMomentEnv_nonneg (d : ℕ) {T ε : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) (β : Fin d → ℕ)
    {S : (Fin d → ℕ) → ℝ} (hS : ∀ γ, 0 ≤ S γ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ dtSepsMomentEnv d T ε β S R := by
  have hεi : (0 : ℝ) ≤ ε⁻¹ := by positivity
  have h1 : (0 : ℝ) ≤ (1 + T) * ε⁻¹ + jbr T :=
    add_nonneg (mul_nonneg (by linarith) hεi) (jbr_pos T).le
  have h2 : (0 : ℝ) ≤ sepsMomentEnv d β S := sepsMomentEnv_nonneg d β hS
  rw [dtSepsMomentEnv]
  exact add_nonneg (mul_nonneg h1 h2) (mul_nonneg (Nat.cast_nonneg _) hR)

theorem regQuadMomentEnv_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 T C_W S0 : ℝ} (hT : 0 ≤ T)
    (hCW : 0 ≤ C_W) (hS0 : 0 ≤ S0) {S R : (Fin d → ℕ) → ℝ} (hS : ∀ γ, 0 ≤ S γ)
    (hR : ∀ γ, 0 ≤ R γ) (α : Fin d → ℕ) : 0 ≤ regQuadMomentEnv d hε q0 T C_W S0 S R α := by
  rw [regQuadMomentEnv]
  refine sepsMomentEnv_nonneg d α fun β => ?_
  exact mul_nonneg (shearEnvConst_nonneg d hε q0 T)
    (mul_nonneg (mul_nonneg hCW hS0) (dtSepsMomentEnv_nonneg d hε hT β hS (hR β)))

/-- The Leibniz constant is additive in the budget — a finite sum, so this is `Finset.sum_add_distrib`
and nothing else. Spent by the difference form of item 10 (`Limit/Existence/MomentRhsLip.lean`),
where the two legs of the bilinear telescope carry two different budgets.

Faithfulness: exact (helper). -/
theorem sepsMomentEnv_add (d : ℕ) (α : Fin d → ℕ) (S S' : (Fin d → ℕ) → ℝ) :
    sepsMomentEnv d α (fun γ => S γ + S' γ)
      = sepsMomentEnv d α S + sepsMomentEnv d α S' := by
  classical
  rw [sepsMomentEnv, sepsMomentEnv, sepsMomentEnv, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun γ _ => by ring

/-! ## Item 8 — the quadratic term is envelope-closed at every order -/

/-- **`eq:reg-profile`'s quadratic term at every velocity moment, in the envelope.**

    ⟨k,η⟩^{q0}‖regQuadMoment ε W t b α (k,η)‖ ≤ Q(α) .

A four-step composition of landed general-`α` lemmas, outside in:
`Limit.envBound_sepsMoment` (the outer `S_ε`), `Limit.envBound_shearDot_of_support` (the shear
against the regularized field, already general in the sheared family), and
`Limit.envBound_dtMoment_sepsMoment_lower` (the inner `𝒟ₜ S_ε` at each Leibniz index).
**No new estimate.**

Faithfulness: exact — the pointwise-envelope counterpart of the landed
`Limit.xlowNorm_regQuadMoment_le`. -/
theorem envBound_regQuadMoment {ε q0 S0 t T C_W gamma : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (htT : |t| ≤ T) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {S : (Fin d → ℕ) → ℝ} {b : (Fin d → ℕ) → MixedCoeffField d d}
    (hb : ∀ β, EnvBound q0 (S β) (b β)) (hb0 : EnvBound q0 S0 (b 0))
    {R : (Fin d → ℕ) → ℝ} (hR0 : ∀ γ, 0 ≤ R γ)
    (hR : ∀ (γ : Fin d → ℕ) (i : Fin d), γ i ≠ 0 → sepsMomentEnv d (γ - Pi.single i 1) S ≤ R γ)
    (α : Fin d → ℕ) :
    EnvBound q0 (regQuadMomentEnv d hε q0 T C_W S0 S R α) (regQuadMoment ε W t b α) := by
  have hS0' : (0 : ℝ) ≤ S0 := hb0.nonneg
  have hSnn : ∀ γ : Fin d → ℕ, 0 ≤ S γ := fun γ => (hb γ).nonneg
  have hT0 : (0 : ℝ) ≤ T := le_trans (abs_nonneg t) htT
  have hM0 : (0 : ℝ) ≤ C_W * S0 := mul_nonneg hCW.le hS0'
  have hfam : ∀ β : Fin d → ℕ,
      EnvBound q0 (shearEnvConst d hε q0 T * (C_W * S0 * dtSepsMomentEnv d T ε β S (R β)))
        (shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε b) β)) := by
    intro β
    refine envBound_shearDot_of_support hε hq0 hM0
      (dtSepsMomentEnv_nonneg d hε hT0 β hSnn (hR0 β)) htT (fieldCoeff ε W (b 0) t)
      (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W (b 0) t hl j)
      (fun l j => norm_fieldCoeff_le_of_envBound hε hq0 hCW hgam W hW hb0 t l j)
      (dtMoment t (sepsMoment ε b) β) fun j => ?_
    exact envBound_dtMoment_sepsMoment_lower hε htT hb β j (hR0 β) (fun i hi => hR β i hi)
  have hres := envBound_sepsMoment hε hfam α
  rw [regQuadMomentEnv, regQuadMoment]
  exact hres

/-! ## Item 9 — the whole vector field's per-order constant -/

/-- **The envelope constant of `eq:reg-profile`'s right-hand side at order `α`**: the background
term's constant (item 6 through `Limit.envBound_regBg`) plus the quadratic term's (item 7).

The `S_0` slot is the **zeroth** moment's envelope — the field factor `𝓕_ε[b_0]` sees the family
only through `b 0`, which is why the constant is linear rather than quadratic in the graded
budget.

Faithfulness: exact (a definition). -/
def rhsMomentEnvConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 T C_W S0 : ℝ) (Sf0 : ℕ → ℝ)
    (S R : (Fin d → ℕ) → ℝ) (α : Fin d → ℕ) : ℝ :=
  shearEnvConst d hε q0 T * (C_W * S0 * ((1 + ((∑ j, α j : ℕ) : ℝ)) * Sf0 (∑ j, α j)))
    + regQuadMomentEnv d hε q0 T C_W S0 S R α

theorem rhsMomentEnvConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 T C_W S0 : ℝ} {Sf0 : ℕ → ℝ}
    (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hS0 : 0 ≤ S0) (hSf0 : ∀ n, 0 ≤ Sf0 n)
    {S R : (Fin d → ℕ) → ℝ} (hS : ∀ γ, 0 ≤ S γ) (hR : ∀ γ, 0 ≤ R γ) (α : Fin d → ℕ) :
    0 ≤ rhsMomentEnvConst d hε q0 T C_W S0 Sf0 S R α := by
  rw [rhsMomentEnvConst]
  refine add_nonneg ?_ (regQuadMomentEnv_nonneg d hε hT hCW hS0 hS hR α)
  refine mul_nonneg (shearEnvConst_nonneg d hε q0 T) (mul_nonneg (mul_nonneg hCW hS0) ?_)
  have h1 : (0 : ℝ) ≤ 1 + ((∑ j, α j : ℕ) : ℝ) := by positivity
  exact mul_nonneg h1 (hSf0 _)

/-! ## Item 10 — the whole right-hand side is envelope-closed at every order -/

/-- **Blueprint item 10: `heqn`'s right-hand side at index `α` is envelope-closed.**

    ⟨k,η⟩^{q0}‖R_ε[f⁰](t, b)_α (k,η)‖ ≤ C_rhs(α) .

The landed `Limit.envBound_regProfileRhsZero`'s proof with `0` replaced by `α`: the triangle
inequality on the two terms, `Limit.envBound_regBg` (already general in the sheared family `g`) at
`g := gradVCoeff f0 α` with item 6, and item 8.

Faithfulness: exact — this *is* `heqn`'s right-hand side at index `α`, term for term. -/
theorem envBound_regProfileRhs {ε q0 S0 t T C_W gamma : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (htT : |t| ≤ T) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {Sf0 : ℕ → ℝ} {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hmono : Monotone Sf0)
    (hf0 : ∀ α : Fin d → ℕ, EnvBound (q0 + 1) (Sf0 (∑ j, α j)) (f0 α))
    {S : (Fin d → ℕ) → ℝ} {b : (Fin d → ℕ) → MixedCoeffField d d}
    (hb : ∀ β, EnvBound q0 (S β) (b β)) (hb0 : EnvBound q0 S0 (b 0))
    {R : (Fin d → ℕ) → ℝ} (hR0 : ∀ γ, 0 ≤ R γ)
    (hR : ∀ (γ : Fin d → ℕ) (i : Fin d), γ i ≠ 0 → sepsMomentEnv d (γ - Pi.single i 1) S ≤ R γ)
    (α : Fin d → ℕ) :
    EnvBound q0 (rhsMomentEnvConst d hε q0 T C_W S0 Sf0 S R α) (regProfileRhs ε W f0 t b α) := by
  have hSg0 : (0 : ℝ) ≤ (1 + ((∑ j, α j : ℕ) : ℝ)) * Sf0 (∑ j, α j) := by
    have h := (hf0 α).nonneg
    have h1 : (0 : ℝ) ≤ 1 + ((∑ j, α j : ℕ) : ℝ) := by positivity
    exact mul_nonneg h1 h
  have hbg := envBound_regBg (t := t) hε hq0 htT hSg0 hCW hgam W hW hb0 (gradVCoeff f0 α)
    (fun j => envBound_gradVCoeff hmono hf0 α j)
  have hqd := envBound_regQuadMoment hε hq0 htT hCW hgam W hW hb hb0 hR0 hR α
  intro k η
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hval : regProfileRhs ε W f0 t b α k η
      = -(regBg ε W t (b 0) (gradVCoeff f0 α) k η) - regQuadMoment ε W t b α k η :=
    regProfileRhs_apply ε W f0 t b α k η
  rw [hval, rhsMomentEnvConst]
  calc mixedBracket k η ^ q0
        * ‖-(regBg ε W t (b 0) (gradVCoeff f0 α) k η) - regQuadMoment ε W t b α k η‖
      ≤ mixedBracket k η ^ q0
          * (‖regBg ε W t (b 0) (gradVCoeff f0 α) k η‖
            + ‖regQuadMoment ε W t b α k η‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hw0
        calc ‖-(regBg ε W t (b 0) (gradVCoeff f0 α) k η) - regQuadMoment ε W t b α k η‖
            ≤ ‖-(regBg ε W t (b 0) (gradVCoeff f0 α) k η)‖
                + ‖regQuadMoment ε W t b α k η‖ := norm_sub_le _ _
          _ = ‖regBg ε W t (b 0) (gradVCoeff f0 α) k η‖
                + ‖regQuadMoment ε W t b α k η‖ := by rw [norm_neg]
    _ = mixedBracket k η ^ q0 * ‖regBg ε W t (b 0) (gradVCoeff f0 α) k η‖
          + mixedBracket k η ^ q0 * ‖regQuadMoment ε W t b α k η‖ := by ring
    _ ≤ shearEnvConst d hε q0 T
            * (C_W * S0 * ((1 + ((∑ j, α j : ℕ) : ℝ)) * Sf0 (∑ j, α j)))
          + regQuadMomentEnv d hε q0 T C_W S0 S R α := add_le_add (hbg k η) (hqd k η)

end

end Limit

end LandauDamping
