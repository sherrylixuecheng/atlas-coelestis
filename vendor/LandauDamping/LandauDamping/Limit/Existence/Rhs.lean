import AnalysisBase.Analysis.PolyExpSharp
import LandauDamping.Limit.Existence.Moments
import LandauDamping.Limit.Admissible

/-!
# P20 Layer C/D — the envelope closure statement for the whole `α = 0` vector field

Blueprint item 18 (the assembled ball estimate) and item 17 (the Lipschitz constant), in the
pointwise envelope, at `α = 0`. Together with `Limit/Existence/EnvelopeLipschitz.lean` this is the
complete engine of the contraction:

    ‖R_ε[f⁰](t, c)‖_env ≤ C_rhs(ε, t) ,
    ‖R_ε[f⁰](t, c) − R_ε[f⁰](t, c')‖_env ≤ L(ε, t)·‖c − c'‖_env ,

with `C_rhs` **quadratic** in the datum's envelope and `L` **proportional** to the two data's
envelopes — so the estimate is a Lipschitz bound on a ball, never a global one. That is the
pointwise counterpart of `Limit/ClosureTable.lean`'s two facts.

## The equilibrium's envelope is free from `EquilibriumClass`

Blueprint risk **R1** flags `henv` for the *background* term as the least certain field, because
`EquilibriumClass.hG0bd` bounds the velocity fibre `f̂⁰` and its gradient, not the moment family
`f⁰_α`. At `α = 0` — which is all the `α = 0` equation needs — the two coincide
(`EquilibriumClass.hf0hat`), the family is supported on the zero mode (`hf0hom`), and `hG0bd`'s
**Gevrey** weight `e^{λ₁⟨ζ⟩^{s★}}` dominates every polynomial. `Limit.envBound_equilibrium_zero`
below is that derivation, so R1's pre-approved fallback (a separate class field) is **not** taken.

The polynomial-beats-stretched-exponential step is `Analysis.rpow_mul_exp_neg_rpow_le`, obtained
from `Analysis.rpow_mul_exp_neg_le` by the substitution `v = u^{s★}`; it is a general fact with no
Landau-damping content and has been promoted to `AnalysisBase/Analysis/PolyExpSharp.lean`
(register entry `PROM-P20-gaussian-gevrey`, 2026-08-28).

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every `0 ≤ t`, every `W` with `C_W > 0`, `γ ≥ 1`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile` / `def:P15-eqn`
(`:257–279`), assembled; `ass:P07-f0` and `ass:P10a-analytic` through `Limit.EquilibriumClass`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## A polynomial is beaten by a stretched exponential

`Analysis.rpow_mul_exp_neg_rpow_le` (`AnalysisBase/Analysis/PolyExpSharp.lean`) —
`u^p·e^{−λ u^{s}} ≤ ((p/s)/λ)^{p/s}·e^{−p/s}` for `0 ≤ p`, `0 < λ`, `0 < s`, `0 ≤ u`. Promoted from
this module 2026-08-28 (register entry `PROM-P20-gaussian-gevrey`); no Landau-damping object
appeared in it. -/

/-! ## The equilibrium's zeroth fibre has an envelope at every order -/

/-- `⟨0, η⟩ = ⟨η⟩`: the mixed bracket at the zero mode is the Japanese bracket of the velocity
frequency. -/
theorem mixedBracket_zero_mode (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket (0 : LatticeVec d) η = jbr η := by
  have hsq : mixedBracket (0 : LatticeVec d) η ^ 2 = jbr η ^ 2 := by
    rw [mixedBracket_sq, jbr]
    have hL : latticeNorm (0 : LatticeVec d) = 0 := by
      rw [latticeNorm_eq_zero]
    rw [hL, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖η‖ ^ 2)]
    ring
  have h1 : (0 : ℝ) ≤ mixedBracket (0 : LatticeVec d) η := mixedBracket_nonneg _ _
  have h2 : (0 : ℝ) ≤ jbr η := by
    rw [jbr]
    exact Real.sqrt_nonneg _
  nlinarith [hsq, h1, h2]

/-- **The equilibrium's zeroth velocity fibre has a pointwise envelope at every order.**

Blueprint risk **R1**, resolved without a new class field. Three ingredients, all from
`Limit.EquilibriumClass`: the family is supported on the zero mode (`hf0hom`), the zero mode's
fibre *is* `f̂⁰` (`hf0hat`), and `hG0bd` gives `‖f̂⁰(ζ)‖ ≤ G₀·e^{−λ₁⟨ζ⟩^{s★}}` — a **Gevrey** decay,
which `Analysis.rpow_mul_exp_neg_rpow_le` converts into a bound on `⟨ζ⟩^{r}‖f̂⁰(ζ)‖` at **every**
order `r`.

`0 < λ₁` comes from `0 < λ₂ < λ_∞ < λ₁` and `0 < s★` from `1/3 < s < s★`, both fields of
`LDParameters`. -/
theorem envBound_equilibrium_zero {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (EC : EquilibriumClass P W C_W f0) {r : ℝ}
    (hr : 0 ≤ r) :
    EnvBound r
      (EC.G0 * ((r / P.sstar / P.lam1) ^ (r / P.sstar) * Real.exp (-(r / P.sstar)))) (f0 0) := by
  have hlam1 : (0 : ℝ) < P.lam1 :=
    lt_trans (lt_trans P.hlam2 P.hlam2inf) (lt_of_lt_of_le P.hlaminf1 le_rfl)
  have hsstar : (0 : ℝ) < P.sstar := by
    have h1 := P.hs_lo
    have h2 := P.hs
    linarith
  have hG0 : (0 : ℝ) ≤ EC.G0 := by
    have h := EC.hG0bd 0
    have hone := EquilibriumClass.one_le_gevrey_factor P (0 : EuclideanSpace ℝ (Fin d))
    have hf : (0 : ℝ) ≤ ‖EC.f0hat 0‖ := norm_nonneg _
    have hg : (0 : ℝ) ≤ jbr (0 : EuclideanSpace ℝ (Fin d)) * ‖EC.gradf0hat 0‖ :=
      mul_nonneg (jbr_pos _).le (norm_nonneg _)
    nlinarith [h, hone, hf, hg]
  intro k η
  by_cases hk : k = 0
  · subst hk
    -- the Gevrey bound on the fibre, then the polynomial-versus-Gevrey step
    have hfib : ‖f0 0 (0 : LatticeVec d) η‖ ≤ EC.G0 * Real.exp (-(P.lam1 * jbr η ^ P.sstar)) := by
      have hval : f0 0 (0 : LatticeVec d) η = EC.f0hat η := (EC.hf0hat η).symm
      have hbd : Real.exp (P.lam1 * jbr η ^ P.sstar) * ‖EC.f0hat η‖ ≤ EC.G0 := by
        have h := EC.hG0bd η
        have hg : (0 : ℝ) ≤ jbr η * ‖EC.gradf0hat η‖ :=
          mul_nonneg (jbr_pos η).le (norm_nonneg _)
        nlinarith [h, hg, (Real.exp_pos (P.lam1 * jbr η ^ P.sstar)).le]
      have hexp : Real.exp (-(P.lam1 * jbr η ^ P.sstar))
          = (Real.exp (P.lam1 * jbr η ^ P.sstar))⁻¹ := by rw [Real.exp_neg]
      rw [hval, hexp, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      calc ‖EC.f0hat η‖ * Real.exp (P.lam1 * jbr η ^ P.sstar)
          = Real.exp (P.lam1 * jbr η ^ P.sstar) * ‖EC.f0hat η‖ := by ring
        _ ≤ EC.G0 := hbd
    have hbr : mixedBracket (0 : LatticeVec d) η = jbr η := mixedBracket_zero_mode η
    have hgain := Analysis.rpow_mul_exp_neg_rpow_le (p := r) (lam := P.lam1) (s := P.sstar)
      (u := jbr η) hr hlam1 hsstar (jbr_pos η).le
    rw [hbr]
    calc jbr η ^ r * ‖f0 0 (0 : LatticeVec d) η‖
        ≤ jbr η ^ r * (EC.G0 * Real.exp (-(P.lam1 * jbr η ^ P.sstar))) :=
          mul_le_mul_of_nonneg_left hfib (Real.rpow_nonneg (jbr_pos η).le _)
      _ = EC.G0 * (jbr η ^ r * Real.exp (-(P.lam1 * jbr η ^ P.sstar))) := by ring
      _ ≤ EC.G0 * ((r / P.sstar / P.lam1) ^ (r / P.sstar) * Real.exp (-(r / P.sstar))) :=
          mul_le_mul_of_nonneg_left hgain hG0
  · rw [EC.hf0hom 0 k hk η, norm_zero, mul_zero]
    have hC : (0 : ℝ) ≤ (r / P.sstar / P.lam1) ^ (r / P.sstar) * Real.exp (-(r / P.sstar)) := by
      have h1 : (0 : ℝ) ≤ (r / P.sstar / P.lam1) ^ (r / P.sstar) :=
        Real.rpow_nonneg (by positivity) _
      positivity
    exact mul_nonneg hG0 hC

/-! ## The equilibrium's velocity gradient, in the envelope -/

/-- **`(∇_v f⁰)_0` spends exactly one order.** `gradVCoeff f0 0 j (k,η) = i·η_j·f̂⁰_0(k,η)`, and
`|η_j| ≤ ‖η‖ ≤ ⟨k,η⟩`, so an envelope for `f⁰_0` at order `q0 + 1` gives one for the gradient at
order `q0`. This is the pointwise counterpart of `Limit.xlowNorm_regBg_le`'s `q+1` sitting on the
equilibrium alone. -/
theorem envBound_gradVCoeff_zero {q0 Sf0 : ℝ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0)) (j : Fin d) :
    EnvBound q0 Sf0 (gradVCoeff f0 0 j) := by
  intro k η
  have hbr0 : (0 : ℝ) ≤ mixedBracket k η := mixedBracket_nonneg k η
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 := Real.rpow_nonneg hbr0 _
  have hval : gradVCoeff f0 0 j k η = Complex.I * ((η j : ℝ) : ℂ) * f0 0 k η := by
    rw [gradVCoeff_apply]
    simp
  have hcoord : ‖((η j : ℝ) : ℂ)‖ ≤ mixedBracket k η := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin d => ℝ) η j
    rw [Real.norm_eq_abs] at h
    exact le_trans h (norm_le_mixedBracket k η)
  have hnorm : ‖gradVCoeff f0 0 j k η‖ = ‖((η j : ℝ) : ℂ)‖ * ‖f0 0 k η‖ := by
    rw [hval, norm_mul, norm_mul, Complex.norm_I, one_mul]
  have hsplit : mixedBracket k η ^ (q0 + 1)
      = mixedBracket k η ^ q0 * mixedBracket k η := by
    rw [Real.rpow_add_one (mixedBracket_pos k η).ne' q0]
  rw [hnorm]
  calc mixedBracket k η ^ q0 * (‖((η j : ℝ) : ℂ)‖ * ‖f0 0 k η‖)
      ≤ mixedBracket k η ^ q0 * (mixedBracket k η * ‖f0 0 k η‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hw0
        exact mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)
    _ = mixedBracket k η ^ (q0 + 1) * ‖f0 0 k η‖ := by rw [hsplit]; ring
    _ ≤ Sf0 := hf0 k η

/-! ## The assembled constants -/

/-- **The ball constant of the `α = 0` vector field's envelope estimate.**

    C_rhs = Σ_ε(q0,t)·C_W·S·S_{f⁰} + Σ_ε(q0,t)·C_W·S·(1+t)·ε⁻¹·S ,

the background term plus the quadratic term. **Quadratic in `S`**, which is why the local existence
time depends on the ball radius. -/
def rhsEnvConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 T C_W Sf0 S : ℝ) : ℝ :=
  shearEnvConst d hε q0 T * (C_W * S * Sf0)
    + shearEnvConst d hε q0 T * (C_W * S * ((1 + T) * ε⁻¹ * S))

theorem rhsEnvConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 T C_W Sf0 S : ℝ}
    (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hSf0 : 0 ≤ Sf0) (hS : 0 ≤ S) :
    0 ≤ rhsEnvConst d hε q0 T C_W Sf0 S := by
  have hSig : (0 : ℝ) ≤ shearEnvConst d hε q0 T := shearEnvConst_nonneg d hε q0 T
  have hε' : (0 : ℝ) ≤ ε⁻¹ := by positivity
  have ht1 : (0 : ℝ) ≤ 1 + T := by linarith
  rw [rhsEnvConst]
  positivity

/-- **The Lipschitz constant of the `α = 0` vector field's envelope estimate**, on the ball where
the two data have envelopes `S` and `S'`. Three summands: the background term (linear), and the two
legs of the quadratic term's bilinear telescope. -/
def rhsLipEnvConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 T C_W Sf0 S S' : ℝ) : ℝ :=
  shearEnvConst d hε q0 T * (C_W * Sf0)
    + shearEnvConst d hε q0 T * (C_W * S * ((1 + T) * ε⁻¹))
    + shearEnvConst d hε q0 T * (C_W * ((1 + T) * ε⁻¹ * S'))

theorem rhsLipEnvConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 T C_W Sf0 S S' : ℝ}
    (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hSf0 : 0 ≤ Sf0) (hS : 0 ≤ S) (hS' : 0 ≤ S') :
    0 ≤ rhsLipEnvConst d hε q0 T C_W Sf0 S S' := by
  have hSig : (0 : ℝ) ≤ shearEnvConst d hε q0 T := shearEnvConst_nonneg d hε q0 T
  have hε' : (0 : ℝ) ≤ ε⁻¹ := by positivity
  have ht1 : (0 : ℝ) ≤ 1 + T := by linarith
  rw [rhsLipEnvConst]
  positivity

/-- Both constants are nondecreasing in the horizon: `Σ_ε` is
(`Limit.shearEnvConst_le_of_abs_le`) and every other factor is `t`-monotone. This is what makes the
setup of the contraction satisfiable — shrinking the horizon shrinks both constants. -/
theorem rhsEnvConst_le_of_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 t T C_W Sf0 S : ℝ}
    (hq0 : 0 ≤ q0) (ht : 0 ≤ t) (htT : t ≤ T) (hCW : 0 ≤ C_W) (hSf0 : 0 ≤ Sf0) (hS : 0 ≤ S) :
    rhsEnvConst d hε q0 t C_W Sf0 S ≤ rhsEnvConst d hε q0 T C_W Sf0 S := by
  have hSig := shearEnvConst_le_of_abs_le d hε hq0 (t := t) (T := T) (by rwa [abs_of_nonneg ht])
  have hSig0 : (0 : ℝ) ≤ shearEnvConst d hε q0 t := shearEnvConst_nonneg d hε q0 t
  have hSigT0 : (0 : ℝ) ≤ shearEnvConst d hε q0 T := shearEnvConst_nonneg d hε q0 T
  have hεinv : (0 : ℝ) ≤ ε⁻¹ := by positivity
  have ht1 : (0 : ℝ) ≤ 1 + t := by linarith
  have hone : (1 : ℝ) + t ≤ 1 + T := by linarith
  rw [rhsEnvConst, rhsEnvConst]
  have h1 : shearEnvConst d hε q0 t * (C_W * S * Sf0)
      ≤ shearEnvConst d hε q0 T * (C_W * S * Sf0) := by
    refine mul_le_mul_of_nonneg_right hSig ?_
    positivity
  have h2 : shearEnvConst d hε q0 t * (C_W * S * ((1 + t) * ε⁻¹ * S))
      ≤ shearEnvConst d hε q0 T * (C_W * S * ((1 + T) * ε⁻¹ * S)) := by
    refine mul_le_mul hSig ?_ ?_ hSigT0
    · have hin : (1 + t) * ε⁻¹ * S ≤ (1 + T) * ε⁻¹ * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hone hεinv) hS
      exact mul_le_mul_of_nonneg_left hin (mul_nonneg hCW hS)
    · positivity
  linarith

/-- The Lipschitz constant is nondecreasing in the horizon, for the same reason. -/
theorem rhsLipEnvConst_le_of_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 t T C_W Sf0 S S' : ℝ}
    (hq0 : 0 ≤ q0) (ht : 0 ≤ t) (htT : t ≤ T) (hCW : 0 ≤ C_W) (hSf0 : 0 ≤ Sf0) (hS : 0 ≤ S)
    (hS' : 0 ≤ S') :
    rhsLipEnvConst d hε q0 t C_W Sf0 S S' ≤ rhsLipEnvConst d hε q0 T C_W Sf0 S S' := by
  have hSig := shearEnvConst_le_of_abs_le d hε hq0 (t := t) (T := T) (by rwa [abs_of_nonneg ht])
  have hSig0 : (0 : ℝ) ≤ shearEnvConst d hε q0 t := shearEnvConst_nonneg d hε q0 t
  have hSigT0 : (0 : ℝ) ≤ shearEnvConst d hε q0 T := shearEnvConst_nonneg d hε q0 T
  have hεinv : (0 : ℝ) ≤ ε⁻¹ := by positivity
  have ht1 : (0 : ℝ) ≤ 1 + t := by linarith
  have hone : (1 : ℝ) + t ≤ 1 + T := by linarith
  rw [rhsLipEnvConst, rhsLipEnvConst]
  have h1 : shearEnvConst d hε q0 t * (C_W * Sf0)
      ≤ shearEnvConst d hε q0 T * (C_W * Sf0) := by
    refine mul_le_mul_of_nonneg_right hSig ?_
    positivity
  have h2 : shearEnvConst d hε q0 t * (C_W * S * ((1 + t) * ε⁻¹))
      ≤ shearEnvConst d hε q0 T * (C_W * S * ((1 + T) * ε⁻¹)) := by
    refine mul_le_mul hSig ?_ ?_ hSigT0
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hone hεinv)
        (mul_nonneg hCW hS)
    · positivity
  have h3 : shearEnvConst d hε q0 t * (C_W * ((1 + t) * ε⁻¹ * S'))
      ≤ shearEnvConst d hε q0 T * (C_W * ((1 + T) * ε⁻¹ * S')) := by
    refine mul_le_mul hSig ?_ ?_ hSigT0
    · refine mul_le_mul_of_nonneg_left ?_ hCW
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hone hεinv) hS'
    · positivity
  linarith

/-! ## The two envelope estimates for the `α = 0` vector field -/

/-- **Blueprint item 18 in the envelope, at `α = 0`: the whole right-hand side is closed.**

    ⟨k,η⟩^{q0}‖R_ε[f⁰](t,c)(k,η)‖ ≤ C_rhs(ε, q0, t, C_W, S_{f⁰}, S) .

The triangle inequality on the two terms, then `Limit.envBound_regBg` and
`Limit.envBound_regQuad`. -/
theorem envBound_regProfileRhsZero {ε q0 S Sf0 C_W gamma t T : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (htT : |t| ≤ T) (hSf0 : 0 ≤ Sf0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    {c : MixedCoeffField d d} (h : EnvBound q0 S c) :
    EnvBound q0 (rhsEnvConst d hε q0 T C_W Sf0 S) (regProfileRhsZero ε W f0 t c) := by
  have hbg := envBound_regBg (t := t) hε hq0 htT hSf0 hCW hgam W hW h (gradVCoeff f0 0)
    (fun j => envBound_gradVCoeff_zero hf0 j)
  have hqd := envBound_regQuad hε hq0 htT hCW hgam W hW h
  intro k η
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hval : regProfileRhsZero ε W f0 t c k η
      = -(regBg ε W t c (gradVCoeff f0 0) k η) - regQuad ε W t c k η := by
    rw [regProfileRhsZero_apply]
  rw [hval, rhsEnvConst]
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
    _ ≤ shearEnvConst d hε q0 T * (C_W * S * Sf0)
          + shearEnvConst d hε q0 T * (C_W * S * ((1 + T) * ε⁻¹ * S)) :=
        add_le_add (hbg k η) (hqd k η)

/-- **Blueprint items 17 and 18's difference form, in the envelope, at `α = 0`:**

    ⟨k,η⟩^{q0}‖R_ε[f⁰](t,c) − R_ε[f⁰](t,c')‖ ≤ L(ε, q0, t, C_W, S_{f⁰}, S, S')·S_δ .

`Limit.envBound_regBg_sub` and `Limit.envBound_regQuad_sub`, with the constant collected. **This is
the contraction's Lipschitz bound.** -/
theorem envBound_regProfileRhsZero_sub {ε q0 S S' Sd Sf0 C_W gamma t T : ℝ} (hε : 0 < ε)
    (hq0 : 0 ≤ q0) (htT : |t| ≤ T) (hSf0 : 0 ≤ Sf0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    {c c' : MixedCoeffField d d} (h : EnvBound q0 S c) (h' : EnvBound q0 S' c')
    (hd : EnvBound q0 Sd (c - c'))
    (hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hmeas' : ∀ k : LatticeVec d,
      AEStronglyMeasurable (c' k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k η ^ q0
        * ‖regProfileRhsZero ε W f0 t c k η - regProfileRhsZero ε W f0 t c' k η‖
      ≤ rhsLipEnvConst d hε q0 T C_W Sf0 S S' * Sd := by
  have hbg := envBound_regBg_sub (t := t) hε hq0 htT hSf0 hCW hgam W hW h h' hd hmeas hmeas'
    (gradVCoeff f0 0)
    (fun j => envBound_gradVCoeff_zero hf0 j) k η
  have hqd := envBound_regQuad_sub hε hq0 htT hCW hgam W hW h h' hd hmeas hmeas' k η
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hval : regProfileRhsZero ε W f0 t c k η - regProfileRhsZero ε W f0 t c' k η
      = -(regBg ε W t c (gradVCoeff f0 0) k η - regBg ε W t c' (gradVCoeff f0 0) k η)
        - (regQuad ε W t c k η - regQuad ε W t c' k η) := by
    rw [regProfileRhsZero_apply, regProfileRhsZero_apply]
    ring
  rw [hval]
  have hstep : mixedBracket k η ^ q0
        * ‖-(regBg ε W t c (gradVCoeff f0 0) k η - regBg ε W t c' (gradVCoeff f0 0) k η)
            - (regQuad ε W t c k η - regQuad ε W t c' k η)‖
      ≤ mixedBracket k η ^ q0
          * ‖regBg ε W t c (gradVCoeff f0 0) k η - regBg ε W t c' (gradVCoeff f0 0) k η‖
        + mixedBracket k η ^ q0 * ‖regQuad ε W t c k η - regQuad ε W t c' k η‖ := by
    have htri : ‖-(regBg ε W t c (gradVCoeff f0 0) k η
            - regBg ε W t c' (gradVCoeff f0 0) k η)
          - (regQuad ε W t c k η - regQuad ε W t c' k η)‖
        ≤ ‖regBg ε W t c (gradVCoeff f0 0) k η - regBg ε W t c' (gradVCoeff f0 0) k η‖
          + ‖regQuad ε W t c k η - regQuad ε W t c' k η‖ := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_neg]
    calc mixedBracket k η ^ q0
          * ‖-(regBg ε W t c (gradVCoeff f0 0) k η - regBg ε W t c' (gradVCoeff f0 0) k η)
              - (regQuad ε W t c k η - regQuad ε W t c' k η)‖
        ≤ mixedBracket k η ^ q0
            * (‖regBg ε W t c (gradVCoeff f0 0) k η
                - regBg ε W t c' (gradVCoeff f0 0) k η‖
              + ‖regQuad ε W t c k η - regQuad ε W t c' k η‖) :=
          mul_le_mul_of_nonneg_left htri hw0
      _ = mixedBracket k η ^ q0
            * ‖regBg ε W t c (gradVCoeff f0 0) k η
                - regBg ε W t c' (gradVCoeff f0 0) k η‖
          + mixedBracket k η ^ q0 * ‖regQuad ε W t c k η - regQuad ε W t c' k η‖ := by ring
  refine le_trans hstep ?_
  rw [rhsLipEnvConst]
  have hsum := add_le_add hbg hqd
  calc mixedBracket k η ^ q0
        * ‖regBg ε W t c (gradVCoeff f0 0) k η - regBg ε W t c' (gradVCoeff f0 0) k η‖
      + mixedBracket k η ^ q0 * ‖regQuad ε W t c k η - regQuad ε W t c' k η‖
      ≤ shearEnvConst d hε q0 T * (C_W * Sd * Sf0)
        + (shearEnvConst d hε q0 T * (C_W * S * ((1 + T) * ε⁻¹ * Sd))
          + shearEnvConst d hε q0 T * (C_W * Sd * ((1 + T) * ε⁻¹ * S'))) := hsum
    _ = (shearEnvConst d hε q0 T * (C_W * Sf0)
          + shearEnvConst d hε q0 T * (C_W * S * ((1 + T) * ε⁻¹))
          + shearEnvConst d hε q0 T * (C_W * ((1 + T) * ε⁻¹ * S'))) * Sd := by ring

end

end Limit

end LandauDamping
