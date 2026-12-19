import LandauDamping.Limit.Existence.Barrier.EnergyDeriv
import LandauDamping.Limit.Existence.Barrier.Regularity
import LandauDamping.Limit.CauchyRepair.PairingAlgebra
import Mathlib.Analysis.ODE.Gronwall

/-!
# P20 barrier, item 9 — `eq:P00-L2-growth`, the exponential `L²` bound

`_formalization/p20_apriori_barrier.blueprint.md` §6 item 9, `label:eq:P00-L2-growth`.

    ‖f_ε(t)‖_{L²}  ≤  ‖f_{ε,in}‖_{L²} · exp( κ_ε · |t| ) .

This is the first of the packet's two Grönwalls and the one that carries the whole architecture: it
is **closed** — its rate `κ_ε` does not see the solution's envelope at all — and that is only true
because the quadratic term of `eq:reg-profile` contributes *exactly* nothing to the `L²` energy
(item 7, `lem:P00-L2`). Without that cancellation the differential inequality would be
`Y' ≤ A·Y + D·Y²`, which the blueprint's own `sympy` check measured as blowing up at the finite time
`A⁻¹log(1 + A/(D Y₀))`; with it the `L²` norm obeys a linear inequality and the *envelope*
inequality of item 10 becomes affine.

## The three inputs, and where each is spent

* **item 7** (`Limit.re_coeffPairing_regQuad_eq_zero`) removes the quadratic term from the pairing.
  It is the only place the conjugate symmetry of `Ŵ` and of the solution is used
  (`MATH-P08-Wreal`).
* **item 8** (`Limit.sq_mixedL2Norm_hasDerivAt_of_duhamel`) differentiates `‖·‖²_{L²}` under
  `∑'_k ∫dη`. Its `hderiv` slot is supplied here by
  `Limit.hasDerivAt_of_duhamel_of_envBound` (`Limit/Existence/Barrier/Regularity.lean`), so this
  module asks only for the barrier's own data plus one uniform envelope on the window.
* **items 1 + 3** bound what is left, `Re⟪w, 𝓕_ε[w]·∇_v f⁰⟫`, by Cauchy–Schwarz
  (`Limit.abs_re_coeffPairing_le`) against the background term's own `L²` size — which item 3
  bounds with the field factor in the **low** norm, so that the result is `κ·‖w‖²_{L²}` and not
  `κ·‖w‖_{L²}·‖w‖_{X_*}`.

## The rate, and its one departure from the source's

`Limit.l2GrowthRate` is `√K(d,q₀)·Σ_ε(q₀,T)·C_fld(ε,C_W,γ)·S_{f⁰}`. The source's `κ_ε` is
`C_fld·S_{f⁰}` alone: on its carrier the background term is measured in `L²` directly, whereas here
it is measured through the **envelope** — `Limit.envBound_regBg_of_mixedL2` followed by item 1's
bridge — which costs the shear constant `Σ_ε(q₀,T)` and the bridge mass `√K(d,q₀)`. The rate
therefore depends on the horizon `T`, which the source's does not. This changes no conclusion of the
packet: item 10 evaluates everything at the single horizon `T = σ` it is already graded by
(GATE P20-A branch (A-i)), and a horizon-dependent rate inside a horizon-graded barrier costs
nothing. It is recorded because it is a genuine difference between the two constants.

## Both directions of time

`prop:P00-continuation` runs on `[0, T]`; the barrier's window is the two-sided
`Set.Icc (-σ) σ`, so the Grönwall is run twice — forward on `[0, t]` and, after the reflection
`s ↦ −s`, forward on `[0, −t]`. The reflected curve satisfies the same differential *inequality*
because the estimate that drives it is on `|E'|`, not on `E'`: item 7 makes the derivative of the
energy exactly `−2Re⟪w, 𝓕_ε[w]·∇_v f⁰⟫`, whose modulus is what item 3 bounds, so the two-sided
statement costs one reflection and no new estimate.

## Interval and regime

The **open** window `(−σ, σ)`, with `0 < σ`; nothing is claimed at `t = ±σ`, where item 8's
`HasDerivAt` has no room. (`Limit.envBound_of_envBound_interior` is what carries item 10's
conclusion — an envelope bound, not an `L²` bound — across to the closed window; the `L²` bound
itself is never needed there.) Every `d`, every `0 < ε`, every `q₀` with `(d : ℝ) < q₀`
(`MATH-P20-barrier-q0-threshold`), every `W` with `C_W > 0`, `γ ≥ 1` and `Ŵ` conjugate-symmetric.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `eq:P00-L2-growth`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

open scoped ComplexConjugate

noncomputable section

variable {d : ℕ}

/-! ## `L²`-membership of an envelope-bounded field, in the shape the pairing algebra consumes -/

/-- **An envelope bound above the dimension puts the uncurried field in `L²(count ⊗ volume)`.**

Item 1 (`Limit.envBound_mixedCoeffL2`) delivers `FieldTrace.MixedCoeffL2`, a statement about
`FieldTrace.mixedCoeffSquare`; `Limit/CauchyRepair/PairingAlgebra.lean`'s additivity lemmas consume
`MeasureTheory.MemLp` of the *uncurried* field. The two are the same fact through
`Limit.weightedCoeffSq_sobolevWeight_zero`, and naming the composition once is what keeps the
splitting proof below to three lines.

Regime: every `d`, every `q₀` with `(d : ℝ) < q₀`. -/
theorem memLp_two_of_envBound {q0 S : ℝ} {c : MixedCoeffField d d} (hd : (d : ℝ) < q0)
    (hcont : ∀ k : LatticeVec d, Continuous (c k)) (h : EnvBound q0 S c) :
    MemLp (mixedCoeffUncurry c) 2 (coeffMeasure d d) := by
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  have hmeas : AEStronglyMeasurable (mixedCoeffUncurry c) (coeffMeasure d d) :=
    CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice
      (fun k => (hcont k).aestronglyMeasurable)
  refine memLp_two_of_weightedCoeffSq_zero_ne_top hmeas ?_
  rw [weightedCoeffSq_sobolevWeight_zero]
  exact (envBound_mixedCoeffL2 hq0 hd hcont h).1.ne

/-! ## The energy pairing, after item 7 -/

/-- **`eq:P00-L2-identity`: only the background term drives the `L²` energy.**

    Re ⟪ c , R_ε[f⁰](t, c) ⟫  =  − Re ⟪ c , 𝓕_ε[c]·∇_v f⁰ ⟫ .

Item 7 says the quadratic half of the pairing vanishes; what this adds is the *splitting* of the
pairing along `R_ε[f⁰] = −(𝓕_ε[c]·∇_v f⁰) − S_ε(𝓕_ε[c]·𝒟ₜS_ε c)`, which a `tsum` of Bochner
integrals does not do for free. `Limit.coeffPairing_sub_right` and `Limit.coeffPairing_neg_right`
do it from `L²`-membership of the three fields, and all three memberships come from the same
envelope: the datum's by hypothesis, the two halves' by item 3
(`Limit.envBound_regBg_of_mixedL2`, `Limit.envBound_regQuad_of_mixedL2`) at the low-norm budget
item 1 produces.

⚠ **The conjugate-symmetry hypotheses are item 7's, not new here.** `hWconj` is `MATH-P08-Wreal`
and `hcconj` is its companion on the datum; both are added hypotheses relative to the source, which
asserts the realness of the field in passing. See `Limit/Existence/Barrier/Energy.lean`.

Regime: every `d`, every `0 < ε`, every `q₀` with `(d : ℝ) < q₀`, every real `t` with `|t| ≤ T`,
every `W` with `C_W > 0` and `γ ≥ 1`. Faithfulness: as item 7. -/
theorem re_coeffPairing_regProfileRhsZero_eq_neg_regBg {ε q0 S Sf0 C_W gamma t T : ℝ}
    (hε : 0 < ε) (hd : (d : ℝ) < q0) (htT : |t| ≤ T) (hSf0 : 0 ≤ Sf0) (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m))
    (hWconj : ∀ k : LatticeVec d, W (-k) = conj (W k))
    {c : MixedCoeffField d d}
    (hcconj : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), c (-k) (-η) = conj (c k η))
    (hcont : ∀ k : LatticeVec d, Continuous (c k)) (henv : EnvBound q0 S c) :
    (coeffPairing c (regProfileRhsZero ε W f0 t c)).re
      = -(coeffPairing c (regBg ε W t c (gradVCoeff f0 0))).re := by
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  obtain ⟨hL2, _hN⟩ := envBound_mixedCoeffL2 hq0 hd hcont henv
  have hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c k) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun k => (hcont k).aestronglyMeasurable
  -- the two halves' fibre continuity
  have hgcont : ∀ (j : Fin d) (m : LatticeVec d), Continuous (gradVCoeff f0 0 j m) := by
    intro j m
    have heq : gradVCoeff f0 0 j m
        = fun η : EuclideanSpace ℝ (Fin d) => Complex.I * ((η j : ℝ) : ℂ) * f0 0 m η := by
      funext η
      exact gradVCoeff_zero_apply f0 j m η
    rw [heq]
    exact (continuous_const.mul
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).mul
      (hf0cont m)
  have hbgcont : ∀ k : LatticeVec d, Continuous (regBg ε W t c (gradVCoeff f0 0) k) :=
    fun k => continuous_regBg_fibre hε W t c (gradVCoeff f0 0) hgcont k
  have hqdcont : ∀ k : LatticeVec d, Continuous (regQuad ε W t c k) :=
    fun k => continuous_regQuad_fibre hε W t c hcont k
  -- the two halves' envelopes, at the low-norm budget item 1 produces
  have hbgenv := envBound_regBg_of_mixedL2 (t := t) (T := T) (N := mixedL2Norm c) hε hq0 htT hSf0
    hCW hgam W hW hmeas hL2 le_rfl (gradVCoeff f0 0) (fun j => envBound_gradVCoeff_zero hf0 j)
  have hqdenv := envBound_regQuad_of_mixedL2 (t := t) (T := T) (N := mixedL2Norm c) hε hq0 htT
    hCW hgam W hW henv hmeas hL2 le_rfl
  -- `L²` membership of all three fields
  have hMc := memLp_two_of_envBound hd hcont henv
  have hMbg := memLp_two_of_envBound hd hbgcont hbgenv
  have hMqd := memLp_two_of_envBound hd hqdcont hqdenv
  -- the split, and item 7 on the quadratic half
  have hsplit : regProfileRhsZero ε W f0 t c
      = (-(regBg ε W t c (gradVCoeff f0 0))) - regQuad ε W t c := by
    funext k η
    rw [regProfileRhsZero_apply]
    rfl
  have hzero : (coeffPairing c (regQuad ε W t c)).re = 0 :=
    re_coeffPairing_regQuad_eq_zero hε W t hWconj hcconj hcont (fun k η => henv.norm_le hq0 k η)
  rw [hsplit, coeffPairing_sub_right hMc (memLp_coeff_neg hMbg) hMqd,
    coeffPairing_neg_right hMc hMbg, Complex.sub_re, Complex.neg_re, hzero]
  ring

/-! ## The rate of `eq:P00-L2-growth` -/

/-- **The `L²` growth rate `κ_ε` of `eq:P00-L2-growth`**, on this carrier:

    κ_ε  =  √K(d,q₀) · Σ_ε(q₀,T) · C_fld(ε,C_W,γ) · S_{f⁰} .

The two extra factors relative to the source's `C_fld·S_{f⁰}` are the price of measuring the
background term through the envelope rather than in `L²` directly — see the module docstring. It is
never evaluated; only its nonnegativity is read. -/
def l2GrowthRate (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 T C_W gamma Sf0 : ℝ) : ℝ :=
  Real.sqrt (bracketMass d q0)
    * (shearEnvConst d hε q0 T * (regFieldL2Const d hε C_W gamma * Sf0))

theorem l2GrowthRate_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 T C_W gamma Sf0 : ℝ}
    (hCW : 0 ≤ C_W) (hSf0 : 0 ≤ Sf0) : 0 ≤ l2GrowthRate d hε q0 T C_W gamma Sf0 := by
  have hK : (0 : ℝ) ≤ Real.sqrt (bracketMass d q0) := Real.sqrt_nonneg _
  have hSig : (0 : ℝ) ≤ shearEnvConst d hε q0 T := shearEnvConst_nonneg d hε q0 T
  have hC0 : (0 : ℝ) ≤ regFieldL2Const d hε C_W gamma := regFieldL2Const_nonneg d hε hCW gamma
  rw [l2GrowthRate]
  positivity

/-! ## The closed differential inequality -/

/-- **The `L²` energy of a solution obeys a *closed* linear differential inequality:**

    | d/ds ‖w(s)‖²_{L²} |  ≤  2 κ_ε ‖w(s)‖²_{L²} .

"Closed" is the whole point: the right-hand side sees the solution only through its own `L²` norm,
never through its envelope. That is item 7's cancellation plus item 3's low-norm field bound, and it
is what turns the barrier from a Riccati inequality (blow-up in finite time) into a Grönwall one.

The statement is on the **modulus** of the derivative, which is what makes the backward-in-time half
of item 9 free.

Regime: every `d`, every `0 < ε`, every `q₀` with `(d : ℝ) < q₀`, every `t` with `|t| ≤ T`, every
`W` with `C_W > 0`, `γ ≥ 1`, `Ŵ` conjugate-symmetric, and every conjugate-symmetric, fibrewise
continuous, envelope-bounded `c`. -/
theorem abs_re_coeffPairing_regProfileRhsZero_le {ε q0 S Sf0 C_W gamma t T : ℝ} (hε : 0 < ε)
    (hd : (d : ℝ) < q0) (htT : |t| ≤ T) (hSf0 : 0 ≤ Sf0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m))
    (hWconj : ∀ k : LatticeVec d, W (-k) = conj (W k))
    {c : MixedCoeffField d d}
    (hcconj : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), c (-k) (-η) = conj (c k η))
    (hcont : ∀ k : LatticeVec d, Continuous (c k)) (henv : EnvBound q0 S c) :
    |(coeffPairing c (regProfileRhsZero ε W f0 t c)).re|
      ≤ l2GrowthRate d hε q0 T C_W gamma Sf0 * mixedL2Norm c ^ 2 := by
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  obtain ⟨hL2, _hN⟩ := envBound_mixedCoeffL2 hq0 hd hcont henv
  have hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c k) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun k => (hcont k).aestronglyMeasurable
  have hgcont : ∀ (j : Fin d) (m : LatticeVec d), Continuous (gradVCoeff f0 0 j m) := by
    intro j m
    have heq : gradVCoeff f0 0 j m
        = fun η : EuclideanSpace ℝ (Fin d) => Complex.I * ((η j : ℝ) : ℂ) * f0 0 m η := by
      funext η
      exact gradVCoeff_zero_apply f0 j m η
    rw [heq]
    exact (continuous_const.mul
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).mul
      (hf0cont m)
  have hbgcont : ∀ k : LatticeVec d, Continuous (regBg ε W t c (gradVCoeff f0 0) k) :=
    fun k => continuous_regBg_fibre hε W t c (gradVCoeff f0 0) hgcont k
  have hbgenv := envBound_regBg_of_mixedL2 (t := t) (T := T) (N := mixedL2Norm c) hε hq0 htT hSf0
    hCW hgam W hW hmeas hL2 le_rfl (gradVCoeff f0 0) (fun j => envBound_gradVCoeff_zero hf0 j)
  -- the background term's own `L²` size, through item 1
  obtain ⟨hbgL2, hbgN⟩ := envBound_mixedCoeffL2 hq0 hd hbgcont hbgenv
  -- Cauchy–Schwarz
  have hmcU : AEStronglyMeasurable (mixedCoeffUncurry c) (coeffMeasure d d) :=
    CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice hmeas
  have hmbgU : AEStronglyMeasurable
      (mixedCoeffUncurry (regBg ε W t c (gradVCoeff f0 0))) (coeffMeasure d d) :=
    CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice
      (fun k => (hbgcont k).aestronglyMeasurable)
  have hCS := abs_re_coeffPairing_le c (regBg ε W t c (gradVCoeff f0 0)) hmcU hmbgU
    (by rw [weightedCoeffSq_sobolevWeight_zero]; exact hL2.ne)
    (by rw [weightedCoeffSq_sobolevWeight_zero]; exact hbgL2.ne)
  rw [sobolevNormQ_zero_eq_mixedL2Norm, sobolevNormQ_zero_eq_mixedL2Norm] at hCS
  -- assemble
  rw [re_coeffPairing_regProfileRhsZero_eq_neg_regBg hε hd htT hSf0 hCW hgam W hW hf0 hf0cont
    hWconj hcconj hcont henv, abs_neg]
  have hN0 : (0 : ℝ) ≤ mixedL2Norm c := mixedL2Norm_nonneg c
  have hgoal : mixedL2Norm c * mixedL2Norm (regBg ε W t c (gradVCoeff f0 0))
      ≤ l2GrowthRate d hε q0 T C_W gamma Sf0 * mixedL2Norm c ^ 2 := by
    have hstep := mul_le_mul_of_nonneg_left hbgN hN0
    rw [l2GrowthRate]
    calc mixedL2Norm c * mixedL2Norm (regBg ε W t c (gradVCoeff f0 0))
        ≤ mixedL2Norm c * (Real.sqrt (bracketMass d q0)
            * (shearEnvConst d hε q0 T
              * (regFieldL2Const d hε C_W gamma * mixedL2Norm c * Sf0))) := hstep
      _ = Real.sqrt (bracketMass d q0)
            * (shearEnvConst d hε q0 T * (regFieldL2Const d hε C_W gamma * Sf0))
            * mixedL2Norm c ^ 2 := by ring
  linarith

/-! ## Item 9 — the Grönwall -/

/-- **Blueprint item 9 / `eq:P00-L2-growth`: the `L²` norm of a Duhamel solution grows at most
exponentially, at a rate that does not see the solution's envelope.**

    ‖w(t)‖_{L²}  ≤  ‖w(0)‖_{L²} · exp( κ_ε · |t| ) ,    t ∈ (−σ, σ) .

The hypotheses are exactly the barrier's own — GATE P20-C branch (C-i)'s fibre continuity and
interval-integrability, plus the Duhamel identity — together with **one** uniform envelope bound
`S` on the window and the two conjugate-symmetry hypotheses item 7 needs. **The conclusion does not
mention `S`**, and that is the point of the whole item: `S` is what licenses the differentiation
(item 8's dominating function and this module's `hderiv`), and it drops out of the estimate because
of the cancellation.

Two Grönwalls, one reflection: `Mathlib`'s `norm_le_gronwallBound_of_norm_deriv_right_le` on
`[0, t]` for `t ≥ 0`, and on `[0, −t]` applied to `s ↦ ‖w(−s)‖²_{L²}` for `t ≤ 0`. The reflected
curve obeys the same inequality because
`Limit.abs_re_coeffPairing_regProfileRhsZero_le` bounds the *modulus* of the derivative.

Interval and regime: the **open** window `(−σ, σ)` with `0 < σ`; every `d`, every `0 < ε`, every
`q₀` with `(d : ℝ) < q₀`, every `W` with `C_W > 0`, `γ ≥ 1` and `Ŵ` conjugate-symmetric.

Faithfulness: **weaker: two-sided in time, where the source states `[0, T]`; the rate carries the
horizon `T = σ` and the bridge mass `√K(d,q₀)`, which the source's `κ_ε` does not, because the
background term is measured through the envelope rather than in `L²` directly; and it inherits item
7's added conjugate-symmetry hypotheses on `Ŵ` and on the solution (`MATH-P08-Wreal`).** -/
theorem mixedL2Norm_le_of_duhamel {ε q0 Sf0 S C_W gamma σ : ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0)
    (hσ : 0 < σ) (hSf0 : 0 ≤ Sf0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ k : LatticeVec d, W (-k) = conj (W k))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m))
    {c_in : MixedCoeffField d d} {w : ℝ → MixedCoeffField d d}
    (hcont : ∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d, Continuous (w t k))
    (hconj : ∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      w t (-k) (-η) = conj (w t k η))
    (hint : ∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (w s) k η) volume 0 t)
    (hduh : ∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      w t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (w s) k η)
    (henv : ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 S (w t)) :
    ∀ t ∈ Set.Ioo (-σ) σ,
      mixedL2Norm (w t)
        ≤ mixedL2Norm c_in * Real.exp (l2GrowthRate d hε q0 σ C_W gamma Sf0 * |t|) := by
  classical
  set κ : ℝ := l2GrowthRate d hε q0 σ C_W gamma Sf0 with hκdef
  have hκ0 : 0 ≤ κ := l2GrowthRate_nonneg d hε hCW.le hSf0
  set Ef : ℝ → ℝ := fun s => mixedL2Norm (w s) ^ 2 with hEfdef
  have hEf0 : ∀ s : ℝ, 0 ≤ Ef s := fun s => sq_nonneg _
  -- `w 0 = c_in`
  have hw0 : w 0 = c_in := by
    have h0 : (0 : ℝ) ∈ Set.Icc (-σ) σ := ⟨by linarith, by linarith⟩
    funext k η
    have h := hduh 0 h0 k η
    rwa [intervalIntegral.integral_same, add_zero] at h
  -- the pointwise derivative of `w`, from the class `Regularity.lean` builds
  have hderivw := hasDerivAt_of_duhamel_of_envBound hε hd hσ.le hSf0 hCW hgam W hW hf0 hf0cont
    hcont hint hduh henv
  -- the derivative of the energy, at every interior time
  have hderivE : ∀ x ∈ Set.Ioo (-σ) σ,
      HasDerivAt Ef (2 * (coeffPairing (w x) (regProfileRhsZero ε W f0 x (w x))).re) x := by
    intro x hx
    set r : ℝ := min (σ - x) (x + σ) with hrdef
    have hr0 : 0 < r := lt_min (by linarith [hx.2]) (by linarith [hx.1])
    have hsub : Set.Ioo (x - r) (x + r) ⊆ Set.Ioo (-σ) σ := by
      intro s hs
      have h1 : r ≤ σ - x := min_le_left _ _
      have h2 : r ≤ x + σ := min_le_right _ _
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsubI : Set.Ioo (x - r) (x + r) ⊆ Set.Icc (-σ) σ :=
      le_trans hsub Set.Ioo_subset_Icc_self
    exact sq_mixedL2Norm_hasDerivAt_of_duhamel (T := σ) hε hd hSf0 hCW hgam W hW hf0 hf0cont hr0
      (fun s hs => abs_le.mpr ⟨(hsub hs).1.le, (hsub hs).2.le⟩)
      (fun s hs => hcont s (hsubI hs)) (fun s hs => henv s (hsubI hs))
      (fun s hs => hderivw s (hsub hs))
  -- the closed differential inequality, on the modulus
  have hbound : ∀ x ∈ Set.Ioo (-σ) σ,
      |2 * (coeffPairing (w x) (regProfileRhsZero ε W f0 x (w x))).re| ≤ 2 * κ * Ef x := by
    intro x hx
    have hxI : x ∈ Set.Icc (-σ) σ := Set.Ioo_subset_Icc_self hx
    have hkey := abs_re_coeffPairing_regProfileRhsZero_le (T := σ) hε hd
      (abs_le.mpr ⟨hxI.1, hxI.2⟩) hSf0 hCW hgam W hW hf0 hf0cont hWconj (hconj x hxI)
      (hcont x hxI) (henv x hxI)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hκdef, hEfdef]
    linarith
  -- the forward Grönwall on `[0, b]`
  have hfwd : ∀ b : ℝ, 0 ≤ b → b < σ → Ef b ≤ Ef 0 * Real.exp (2 * κ * b) := by
    intro b hb0 hbσ
    have hIcc : Set.Icc (0 : ℝ) b ⊆ Set.Ioo (-σ) σ := by
      intro s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcontE : ContinuousOn Ef (Set.Icc (0 : ℝ) b) := fun s hs =>
      ((hderivE s (hIcc hs)).continuousAt).continuousWithinAt
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (f := Ef)
      (f' := fun x => 2 * (coeffPairing (w x) (regProfileRhsZero ε W f0 x (w x))).re)
      (δ := Ef 0) (K := 2 * κ) (ε := 0) hcontE
      (fun x hx => (hderivE x (hIcc (Set.Ico_subset_Icc_self hx))).hasDerivWithinAt)
      (le_of_eq (Real.norm_of_nonneg (hEf0 0)))
      (fun x hx => by
        have hx' := hIcc (Set.Ico_subset_Icc_self hx)
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (hEf0 x), add_zero]
        exact hbound x hx') b (Set.right_mem_Icc.mpr hb0)
    rw [Real.norm_of_nonneg (hEf0 b), gronwallBound_ε0, sub_zero] at hgron
    exact hgron
  -- the backward Grönwall, by reflection
  have hbwd : ∀ b : ℝ, 0 ≤ b → b < σ → Ef (-b) ≤ Ef 0 * Real.exp (2 * κ * b) := by
    intro b hb0 hbσ
    set Eb : ℝ → ℝ := fun s => Ef (-s) with hEbdef
    have hIcc : ∀ s ∈ Set.Icc (0 : ℝ) b, -s ∈ Set.Ioo (-σ) σ := by
      intro s hs
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hderivEb : ∀ s ∈ Set.Icc (0 : ℝ) b,
        HasDerivAt Eb
          (-(2 * (coeffPairing (w (-s)) (regProfileRhsZero ε W f0 (-s) (w (-s)))).re)) s := by
      intro s hs
      have hneg : HasDerivAt (fun x : ℝ => -x) (-1 : ℝ) s := (hasDerivAt_id s).neg
      have := (hderivE (-s) (hIcc s hs)).comp s hneg
      simpa [hEbdef, Function.comp_def, mul_comm, mul_neg, neg_mul] using this
    have hcontE : ContinuousOn Eb (Set.Icc (0 : ℝ) b) := fun s hs =>
      ((hderivEb s hs).continuousAt).continuousWithinAt
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (f := Eb)
      (f' := fun s => -(2 * (coeffPairing (w (-s)) (regProfileRhsZero ε W f0 (-s) (w (-s)))).re))
      (δ := Eb 0) (K := 2 * κ) (ε := 0) hcontE
      (fun s hs => (hderivEb s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (le_of_eq (Real.norm_of_nonneg (hEf0 (-0))))
      (fun s hs => by
        have hs' := hIcc s (Set.Ico_subset_Icc_self hs)
        rw [Real.norm_eq_abs, abs_neg, Real.norm_of_nonneg (hEf0 (-s)), add_zero]
        exact hbound (-s) hs') b (Set.right_mem_Icc.mpr hb0)
    rw [Real.norm_of_nonneg (hEf0 (-b)), gronwallBound_ε0, sub_zero] at hgron
    simpa [hEbdef] using hgron
  -- assemble both halves
  intro t ht
  have hE : Ef t ≤ Ef 0 * Real.exp (2 * κ * |t|) := by
    rcases le_or_gt 0 t with hts | hts
    · rw [abs_of_nonneg hts]
      exact hfwd t hts ht.2
    · have hb : Ef (-(-t)) ≤ Ef 0 * Real.exp (2 * κ * (-t)) :=
        hbwd (-t) (by linarith) (by linarith [ht.1])
      rw [abs_of_neg hts]
      rwa [neg_neg] at hb
  -- de-square
  have hN0 : (0 : ℝ) ≤ mixedL2Norm c_in := mixedL2Norm_nonneg c_in
  have hE0 : Ef 0 = mixedL2Norm c_in ^ 2 := by
    have hbeta : Ef 0 = mixedL2Norm (w 0) ^ 2 := rfl
    rw [hbeta, hw0]
  have hsq : mixedL2Norm (w t) ^ 2
      ≤ (mixedL2Norm c_in * Real.exp (κ * |t|)) ^ 2 := by
    have hexp : Real.exp (2 * κ * |t|) = Real.exp (κ * |t|) ^ 2 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hE0, hexp] at hE
    calc mixedL2Norm (w t) ^ 2 = Ef t := rfl
      _ ≤ mixedL2Norm c_in ^ 2 * Real.exp (κ * |t|) ^ 2 := hE
      _ = (mixedL2Norm c_in * Real.exp (κ * |t|)) ^ 2 := by ring
  have hrhs0 : (0 : ℝ) ≤ mixedL2Norm c_in * Real.exp (κ * |t|) :=
    mul_nonneg hN0 (Real.exp_nonneg _)
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (mixedL2Norm_nonneg (w t)), Real.sqrt_sq hrhs0] at this

end

end Limit

end LandauDamping
