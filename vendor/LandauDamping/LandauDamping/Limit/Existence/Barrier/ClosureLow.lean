import LandauDamping.Limit.Existence.Barrier.FieldL2
import LandauDamping.Limit.Existence.Rhs

/-!
# P20 barrier, items 3–4 — the closure table with the field factor spent in the low norm

`_formalization/p20_apriori_barrier.blueprint.md` §6 items 3 and 4.

## The one substitution, and why it is the whole point

`Limit.envBound_regBg` and `Limit.envBound_regQuad` (`Limit/Existence/EnvelopeShear.lean:292/315`)
close the two terms of `eq:reg-profile` in the pointwise envelope, spending the field factor in the
**high** norm: their constants carry `C_W·S` with `S` the datum's own envelope, so the assembled
constant `Limit.rhsEnvConst` is **quadratic** in `S`. The blueprint's math-check measured what that
costs: `Y' = A·Y + D·Y²` blows up in finite time at `t* = A⁻¹log(1 + A/(D·Y₀))`, so **no Grönwall
can extract a barrier from the landed estimate** — which is exactly why this packet exists.

This module re-runs the same closure with the field factor spent in the **low** norm instead:
`C_W·S` is replaced by `C_fld·N` with `N` an upper bound for `‖c‖_{L²}`
(`Limit.norm_fieldCoeff_le_of_mixedL2`, item 2). Nothing else changes, and **no proof is re-run**:
`Limit.envBound_shearDot_of_support` already takes its field bound `M` as a free parameter
(`EnvelopeShear.lean:166`), so both halves are the landed calls at `M := C_fld·N`.

The consequence is the item's headline: `Limit.rhsEnvConstLin` is **affine** in the envelope `S`,

    C_lin(S)  =  Σ_ε(q₀,T)·C_fld·N·S_{f⁰}  +  Σ_ε(q₀,T)·C_fld·N·(1+T)·ε⁻¹ · S ,

a constant term plus a rate times `S` — this repository's form of the source's `eq:P00-Y-ode`
(`:151` of the blueprint), whose two pieces are named here `Limit.rhsLinForcing` and
`Limit.rhsLinRate`. Linear-in-`S` is what makes the eventual Grönwall close on every horizon
instead of blowing up at a finite one, and it is why the barrier is bought at the low norm rather
than reusing the landed high-norm table.

## Where the envelope still enters

The background term needs **no** envelope on `c` at all: its whole dependence on the datum is
through the field factor, which is now bounded in `L²`. The quadratic term still needs one, but
only on its *second* leg — the streaming factor `𝒟ₜ S_ε c`, which `Limit.envBound_dtMul_Seps`
controls at the price `(1+T)·ε⁻¹·S`. That asymmetry is precisely why the resulting constant is
affine rather than quadratic, and it is the mechanism the blueprint's §1 identifies at every
velocity-moment order as well (`Limit.regQuadMomentEnv`'s docstring: the field factor sees the
family only through `b 0`).

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every `t` with `|t| ≤ T`, every `W` with `C_W > 0` and
`γ ≥ 1`, every fibre-measurable `c` in `L²`. The constants are `t`-free and monotone in `T`
through `Limit.shearEnvConst`.

## Source

`eq:P00-Y-ode` of `IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, as the closure statement
feeding it; the two halves are the low-norm analogues of `Limit/Existence/EnvelopeShear.lean`'s
table and carry no source label of their own.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The background term, at the low norm -/

/-- **Blueprint item 3, first half: the background term closes with the field factor in the low
norm:**

    ⟨k,η⟩^{q₀}‖(𝓕_ε[c]·g)(k,η)‖ ≤ Σ_ε(q₀,T)·C_fld·N·S_g ,   for `‖c‖_{L²} ≤ N`.

`Limit.envBound_regBg`'s proof verbatim, with `Limit.norm_fieldCoeff_le_of_envBound` replaced by
`Limit.norm_fieldCoeff_le_of_mixedL2`: `Limit.envBound_shearDot_of_support` takes the field bound
`M` as a free parameter, so this is the same call at `M := C_fld·N`.

**No envelope on `c` is assumed** — the background term's entire dependence on the datum is through
the field factor. That is the low-norm route's structural gain, and it is what makes
`Limit.rhsEnvConstLin`'s constant term free of `S`.

Faithfulness: exact. -/
theorem envBound_regBg_of_mixedL2 {ε q0 Sg N C_W gamma t T : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (htT : |t| ≤ T) (hSg0 : 0 ≤ Sg) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {c : MixedCoeffField d d}
    (hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hc : MixedCoeffL2 c) (hN : mixedL2Norm c ≤ N)
    (g : Fin d → MixedCoeffField d d) (hg : ∀ j : Fin d, EnvBound q0 Sg (g j)) :
    EnvBound q0 (shearEnvConst d hε q0 T * (regFieldL2Const d hε C_W gamma * N * Sg))
      (regBg ε W t c g) := by
  have hC0 : (0 : ℝ) ≤ regFieldL2Const d hε C_W gamma :=
    regFieldL2Const_nonneg d hε hCW.le gamma
  have hN0 : (0 : ℝ) ≤ N := le_trans (mixedL2Norm_nonneg c) hN
  have hM0 : (0 : ℝ) ≤ regFieldL2Const d hε C_W gamma * N := mul_nonneg hC0 hN0
  rw [regBg]
  exact envBound_shearDot_of_support hε hq0 hM0 hSg0 htT (fieldCoeff ε W c t)
    (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j)
    (fun l j => le_trans (norm_fieldCoeff_le_of_mixedL2 hε hCW hgam W hW hmeas hc t l j)
      (mul_le_mul_of_nonneg_left hN hC0))
    g hg

/-! ## The quadratic term, at the low norm -/

/-- **Blueprint item 3, second half: the quadratic term closes with the field factor in the low
norm, and is therefore only *linear* in the envelope:**

    ⟨k,η⟩^{q₀}‖S_ε(𝓕_ε[c]·𝒟ₜS_ε c)(k,η)‖ ≤ Σ_ε(q₀,T)·C_fld·N·(1+T)·ε⁻¹·S .

`Limit.envBound_regQuad`'s proof verbatim at `M := C_fld·N`. Compare its landed sibling, whose
constant is `Σ_ε·C_W·S·(1+T)·ε⁻¹·S` — **quadratic** in `S`. Exactly one of the two legs still
spends the envelope, the streaming leg `𝒟ₜS_ε c` (`Limit.envBound_dtMul_Seps`); the field leg now
spends `‖c‖_{L²}` instead.

Faithfulness: exact. -/
theorem envBound_regQuad_of_mixedL2 {ε q0 S N C_W gamma t T : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (htT : |t| ≤ T) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {c : MixedCoeffField d d} (h : EnvBound q0 S c)
    (hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hc : MixedCoeffL2 c) (hN : mixedL2Norm c ≤ N) :
    EnvBound q0
      (shearEnvConst d hε q0 T * (regFieldL2Const d hε C_W gamma * N * ((1 + T) * ε⁻¹ * S)))
      (regQuad ε W t c) := by
  have hT0 : (0 : ℝ) ≤ T := le_trans (abs_nonneg t) htT
  have hS0 : (0 : ℝ) ≤ S := h.nonneg
  have hC0 : (0 : ℝ) ≤ regFieldL2Const d hε C_W gamma :=
    regFieldL2Const_nonneg d hε hCW.le gamma
  have hN0 : (0 : ℝ) ≤ N := le_trans (mixedL2Norm_nonneg c) hN
  have hM0 : (0 : ℝ) ≤ regFieldL2Const d hε C_W gamma * N := mul_nonneg hC0 hN0
  have hSu0 : (0 : ℝ) ≤ (1 + T) * ε⁻¹ * S := by
    have hεi : (0 : ℝ) ≤ ε⁻¹ := by positivity
    have ht1 : (0 : ℝ) ≤ 1 + T := by linarith
    positivity
  rw [regQuad]
  refine envBound_Seps (ε := ε) ?_
  exact envBound_shearDot_of_support hε hq0 hM0 hSu0 htT (fieldCoeff ε W c t)
    (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j)
    (fun l j => le_trans (norm_fieldCoeff_le_of_mixedL2 hε hCW hgam W hW hmeas hc t l j)
      (mul_le_mul_of_nonneg_left hN hC0))
    (dtMul t (Seps ε c)) (fun j => envBound_dtMul_Seps hε htT h j)

/-! ## The assembled affine constant -/

/-- **The forcing term of `eq:P00-Y-ode`**, `Σ_ε(q₀,T)·C_fld·N·S_{f⁰}`: the part of the vector
field's envelope constant that does **not** see the datum's own envelope. It is the background
term's constant, and it is what the Grönwall step will carry as the inhomogeneity `F(t)`. -/
def rhsLinForcing (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 T C_W gamma Sf0 N : ℝ) : ℝ :=
  shearEnvConst d hε q0 T * (regFieldL2Const d hε C_W gamma * N * Sf0)

/-- **The rate of `eq:P00-Y-ode`**, `b = Σ_ε(q₀,T)·C_fld·N·(1+T)·ε⁻¹`: the coefficient of the
datum's own envelope in the vector field's envelope constant. This is the blueprint's `b(s)`
(§2.1, `:152`) with `N` in place of `mixedL2Norm (w s)`. -/
def rhsLinRate (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 T C_W gamma N : ℝ) : ℝ :=
  shearEnvConst d hε q0 T * (regFieldL2Const d hε C_W gamma * N * ((1 + T) * ε⁻¹))

/-- **The ball constant of the `α = 0` vector field, with the field factor in the low norm:**

    C_lin  =  Σ_ε(q₀,T)·C_fld·N·S_{f⁰}  +  Σ_ε(q₀,T)·C_fld·N·(1+T)·ε⁻¹·S .

**Affine in `S`**, by construction: it is `rhsLinForcing + rhsLinRate · S`, and the two summands
are `S`-free. This is the single difference from the landed `Limit.rhsEnvConst`, which is
**quadratic** in `S` (`Rhs.lean:182`), and it is the whole reason this estimate is built at the low
norm — a quadratic differential inequality `Y' ≤ A·Y + D·Y²` blows up at a finite time, an affine
one does not. -/
def rhsEnvConstLin (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 T C_W gamma Sf0 N S : ℝ) : ℝ :=
  rhsLinForcing d hε q0 T C_W gamma Sf0 N + rhsLinRate d hε q0 T C_W gamma N * S

/-- **The affineness certificate**, stated so that the Grönwall step can `rw` with it rather than
re-deriving the split: the constant is a fixed forcing plus a fixed rate times `S`. -/
theorem rhsEnvConstLin_def (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 T C_W gamma Sf0 N S : ℝ) :
    rhsEnvConstLin d hε q0 T C_W gamma Sf0 N S
      = rhsLinForcing d hε q0 T C_W gamma Sf0 N + rhsLinRate d hε q0 T C_W gamma N * S :=
  rfl

theorem rhsLinForcing_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 T C_W gamma Sf0 N : ℝ}
    (hCW : 0 ≤ C_W) (hSf0 : 0 ≤ Sf0) (hN : 0 ≤ N) :
    0 ≤ rhsLinForcing d hε q0 T C_W gamma Sf0 N := by
  have hSig : (0 : ℝ) ≤ shearEnvConst d hε q0 T := shearEnvConst_nonneg d hε q0 T
  have hC0 : (0 : ℝ) ≤ regFieldL2Const d hε C_W gamma := regFieldL2Const_nonneg d hε hCW gamma
  rw [rhsLinForcing]
  positivity

theorem rhsLinRate_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 T C_W gamma N : ℝ}
    (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hN : 0 ≤ N) :
    0 ≤ rhsLinRate d hε q0 T C_W gamma N := by
  have hSig : (0 : ℝ) ≤ shearEnvConst d hε q0 T := shearEnvConst_nonneg d hε q0 T
  have hC0 : (0 : ℝ) ≤ regFieldL2Const d hε C_W gamma := regFieldL2Const_nonneg d hε hCW gamma
  have hεi : (0 : ℝ) ≤ ε⁻¹ := by positivity
  have ht1 : (0 : ℝ) ≤ 1 + T := by linarith
  rw [rhsLinRate]
  positivity

theorem rhsEnvConstLin_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 T C_W gamma Sf0 N S : ℝ}
    (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hSf0 : 0 ≤ Sf0) (hN : 0 ≤ N) (hS : 0 ≤ S) :
    0 ≤ rhsEnvConstLin d hε q0 T C_W gamma Sf0 N S := by
  have h1 := rhsLinForcing_nonneg d hε (q0 := q0) (T := T) (gamma := gamma) hCW hSf0 hN
  have h2 := rhsLinRate_nonneg d hε (q0 := q0) (gamma := gamma) hT hCW hN
  rw [rhsEnvConstLin]
  nlinarith

/-! ## The whole `α = 0` vector field, at the low norm -/

/-- **Blueprint item 4: the whole right-hand side of `eq:reg-profile` closes at an envelope
constant that is affine in the datum's envelope:**

    ⟨k,η⟩^{q₀}‖R_ε[f⁰](t,c)(k,η)‖ ≤ C_lin(ε, q₀, T, C_W, S_{f⁰}, N, S) ,   for `‖c‖_{L²} ≤ N`.

The triangle inequality on the two terms, exactly as in `Limit.envBound_regProfileRhsZero`, with
`envBound_regBg_of_mixedL2` and `envBound_regQuad_of_mixedL2` in place of the high-norm halves.

Faithfulness: exact. **`Limit.rhsEnvConstLin` is affine in `S`; `Limit.rhsEnvConst` is quadratic.
That single difference is what makes Grönwall close.** -/
theorem envBound_regProfileRhsZero_of_mixedL2 {ε q0 S Sf0 N C_W gamma t T : ℝ} (hε : 0 < ε)
    (hq0 : 0 ≤ q0) (htT : |t| ≤ T) (hSf0 : 0 ≤ Sf0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    {c : MixedCoeffField d d} (h : EnvBound q0 S c)
    (hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hc : MixedCoeffL2 c) (hN : mixedL2Norm c ≤ N) :
    EnvBound q0 (rhsEnvConstLin d hε q0 T C_W gamma Sf0 N S)
      (regProfileRhsZero ε W f0 t c) := by
  have hbg := envBound_regBg_of_mixedL2 (t := t) hε hq0 htT hSf0 hCW hgam W hW hmeas hc hN
    (gradVCoeff f0 0) (fun j => envBound_gradVCoeff_zero hf0 j)
  have hqd := envBound_regQuad_of_mixedL2 hε hq0 htT hCW hgam W hW h hmeas hc hN
  intro k η
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hval : regProfileRhsZero ε W f0 t c k η
      = -(regBg ε W t c (gradVCoeff f0 0) k η) - regQuad ε W t c k η := by
    rw [regProfileRhsZero_apply]
  rw [hval, rhsEnvConstLin, rhsLinForcing, rhsLinRate]
  calc mixedBracket k η ^ q0
        * ‖-(regBg ε W t c (gradVCoeff f0 0) k η) - regQuad ε W t c k η‖
      ≤ mixedBracket k η ^ q0
          * (‖regBg ε W t c (gradVCoeff f0 0) k η‖ + ‖regQuad ε W t c k η‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hw0
        calc ‖-(regBg ε W t c (gradVCoeff f0 0) k η) - regQuad ε W t c k η‖
            ≤ ‖-(regBg ε W t c (gradVCoeff f0 0) k η)‖ + ‖regQuad ε W t c k η‖ :=
              norm_sub_le _ _
          _ = ‖regBg ε W t c (gradVCoeff f0 0) k η‖ + ‖regQuad ε W t c k η‖ := by
              rw [norm_neg]
    _ = mixedBracket k η ^ q0 * ‖regBg ε W t c (gradVCoeff f0 0) k η‖
          + mixedBracket k η ^ q0 * ‖regQuad ε W t c k η‖ := by ring
    _ ≤ shearEnvConst d hε q0 T * (regFieldL2Const d hε C_W gamma * N * Sf0)
          + shearEnvConst d hε q0 T
              * (regFieldL2Const d hε C_W gamma * N * ((1 + T) * ε⁻¹ * S)) :=
        add_le_add (hbg k η) (hqd k η)
    _ = shearEnvConst d hε q0 T * (regFieldL2Const d hε C_W gamma * N * Sf0)
          + shearEnvConst d hε q0 T
              * (regFieldL2Const d hε C_W gamma * N * ((1 + T) * ε⁻¹)) * S := by ring

end

end Limit

end LandauDamping
