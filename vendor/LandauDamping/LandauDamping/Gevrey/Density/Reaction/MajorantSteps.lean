/-
# The seven steps of the pointwise majorant — P12 item 20, Steps 1–6

`lem:P12-majorant` (`eq:P12-majorant`) is the packet's single largest estimate: a fifteen-factor
pointwise chain in `[0,∞]`. This file carries the steps that do **not** mention either of the two
kernels, so that `Reaction/Majorant.lean` can keep the headline theorem a short assembly over
`Reaction/MajorantSteps` plus `eq:P12-Rem` and `Echo.SchC`.

The split follows the source's own numbering (`lem:P12-majorant`'s proof):

* **Step 1** (`enorm_THL_le`) — absolute values: the modulus of `def:P12-THL`'s double Bochner
  integral is bounded by the double `lintegral` of the moduli, with the outer regularizer discarded
  by `‖r‖ ≤ 1`. `enorm_integral_le_lintegral_enorm` is unconditional, so no integrability
  hypothesis enters. This is the `HL` mirror of P11's `Density.enorm_Tnl_le`, whose `hsplit` names
  the **complementary** indicator; the two theorems share no proof term.
* **Steps 2–5** (`majorant_core`) — the real pointwise chain, from the streaming symbol
  `𝒜(t;k,kt)` down to the four factors the kernel is built from. Step 2 is the landed P11 weight
  move `streamSymbolA_le_weight_move` (`lem:P12-symbol-split` at `X = (k,ξ)`, `Y = (0,w)`), Step 3
  drops `⟨M⟩^{−σ−1} ≤ 1`, Step 4 is item 14 (`transfer_HL`), and Step 5 is the pair of conversions
  `eq:P12-convert`.
* Step 6 is item 16 (`Density.prefactor_le`, `Reaction/Transfer.lean`) and Step 7 is the kernel
  identification, both consumed in `Reaction/Majorant.lean`.

## Step 5 is where `Δ ≤ λ̄` is spent, and it is what removes the case split

`rem:P12-no-case-split`: the two conversions use the **additive** subadditivity
`⟨K⟩^s ≤ ⟨K_ξ⟩^s + ⟨w⟩^s` together with the *uniform* bound `Δ(t,τ) = λ(τ) − λ(t) ≤ λ(τ) ≤ λ(0)`.
The tempting Peetre alternative `⟨K⟩ ≤ √2⟨K_ξ⟩⟨w⟩` makes the gain coefficient `w`-dependent, hence
forces P06 to be instantiated at a `w`-dependent radius `θ(w) → 0` whose constant
`Echo.exists_colBound_SchC` does not track — it **does not close**. `exp_neg_mul_le_of_shift` below
is stated with the two coefficients `a ≤ abar` separated precisely so that the `w`-free `abar` is
visible in the conclusion.

## Regime

`0 ≤ τ ≤ t` throughout `majorant_core` (antitonicity of `λ` on `[0,∞)` is what makes the gap `Δ`
nonnegative), and the `HL` region is taken at the integration variable `ξ = tk − w`, never at
`η = kt` — correction C1, inherited from `Density.HLregion`.
-/
import Mathlib
import LandauDamping.Gevrey.Density.MajorantBound
import LandauDamping.Gevrey.Density.Reaction.Transfer

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## Carrier helpers -/

/-- Multiplying the left slot of the bilinear pairing by `i` does not change the modulus.

`cdot` is `∑ⱼ xⱼyⱼ`, linear (not sesquilinear) in each slot, so the scalar comes straight out and
`‖i‖ = 1` removes it. Needed because `def:P12-THL` writes the pairing as `i(ξ−kτ)·Ê(τ,ℓ)` while
item 16 (`Density.prefactor_le`) is stated on the bare real vector. -/
theorem norm_cdot_smul_I_cvec (v : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℂ (Fin d)) :
    ‖cdot ((Complex.I : ℂ) • cvec v) y‖ = ‖cdot (cvec v) y‖ := by
  have hlin : cdot ((Complex.I : ℂ) • cvec v) y = (Complex.I : ℂ) * cdot (cvec v) y := by
    rw [cdot, cdot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [PiLp.smul_apply, smul_eq_mul, mul_assoc]
  rw [hlin, norm_mul, Complex.norm_I, one_mul]

/-! ## Step 5 — the two conversions of `eq:P12-convert` -/

/-- **The scalar shape of `eq:P12-convert`.** If `Y ≤ X + W` with `W ≥ 0` and the decay coefficient
`a` is nonnegative and bounded by a `W`-free `abar`, then

`e^{−aX} ≤ e^{abar·W}·e^{−aY}`.

Both conversions of Step 5 are this lemma: the first at `a = c_*λ(τ)`, `abar = c_*λ̄`,
`X = ⟨M⟩^s`, `Y = ⟨M'⟩^s`; the second at `a = θ₀Δ(t,τ)`, `abar = θ₀λ̄`, `X = ⟨K_ξ⟩^s`, `Y = ⟨K⟩^s`.
Separating `a` from `abar` is exactly what `rem:P12-no-case-split` requires: the surviving
`w`-factor carries no `τ`-dependence, so the two kernels below are `w`-free. -/
theorem exp_neg_mul_le_of_shift {a abar X Y W : ℝ} (ha : 0 ≤ a) (hab : a ≤ abar) (hW : 0 ≤ W)
    (hshift : Y ≤ X + W) :
    Real.exp (-a * X) ≤ Real.exp (abar * W) * Real.exp (-a * Y) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [mul_nonneg ha hW]

/-- **`eq:P12-wshift`, `s`-power form.** The velocity shift by `w` costs one additive `⟨w⟩^s`:

`⟨n, v+w⟩^s ≤ ⟨n, v⟩^s + ⟨w⟩^s`.

`mixedBracket_rpow_add_le` at the split `(n, v) + (0, w)`, then `⟨0,w⟩ = ⟨w⟩`
(`mixedBracket_zero_left`). Used twice in Step 5: at `(n,v) = M = (k−ℓ, ξ−τℓ)`, giving
`M' = (k−ℓ, kt−τℓ)`, and at `(n,v) = K_ξ = (k, ξ)`, giving `K = (k, kt)`. -/
theorem mixedBracket_rpow_wshift (P : LDParameters d) (n : LatticeVec d)
    (v w : EuclideanSpace ℝ (Fin d)) :
    mixedBracket n (v + w) ^ P.s ≤ mixedBracket n v ^ P.s + jbr w ^ P.s := by
  have hs0 : (0 : ℝ) ≤ P.s := (s_pos P).le
  have hs1 : P.s ≤ 1 := (s_lt_one P).le
  have h := mixedBracket_rpow_add_le (d := d) (n := d) hs0 hs1 n 0 v w
  rwa [add_zero, mixedBracket_zero_left] at h

/-! ## Steps 2–5 — the real pointwise chain -/

/-- **Steps 2–5 of `lem:P12-majorant`, as one real inequality.**

For `0 ≤ τ ≤ t`, `ξ = tk − w` and `(k,ℓ,τ,ξ)` in the `HL` region,

`𝒜(t;k,kt) ≤ 2^{σ/2}(3/2)^σ · e^{μ_*⟨w⟩^s}⟨w⟩^σ ·
  [𝒜(τ;ℓ,τℓ)·e^{−c_*λ(τ)⟨M'⟩^s}·e^{−θ₀Δ⟨K⟩^s}] · 𝖡(τ;k−ℓ,ξ−τℓ)`,

with `μ_* = (1+c_*+θ₀)λ̄` of `eq:P12-thz`, `M' = (k−ℓ, kt−τℓ)` and `K = (k,kt)`.

The four source steps, in order:

* **Step 2** (`eq:P12-weight-move`) `𝒜(t;K) ≤ 2^{σ/2}𝒜(t;K_ξ)e^{λ̄⟨w⟩^s}⟨w⟩^σ` — the landed P11
  `streamSymbolA_le_weight_move`, i.e. `lem:P12-symbol-split` at `X = (k,ξ)`, `Y = (0,w)`, with
  `λ(t) ≤ λ(0)` freezing the radius;
* **Step 3** (`eq:P12-fbound`) `e^{λ(τ)⟨M⟩^s} ≤ 𝖡(τ,M)`, i.e. `⟨M⟩^{σ+1} ≥ 1` — this is where the
  distribution factor's polynomial weight is discarded, `σ+1 ≥ 0` and `⟨M⟩ ≥ 1`;
* **Step 4** (`eq:P12-step4`) item 14 `transfer_HL`, the one place the region is spent;
* **Step 5** (`eq:P12-convert`) the two `exp_neg_mul_le_of_shift` conversions, which move the two
  brackets from `ξ` to `kt` at the cost of `e^{c_*λ̄⟨w⟩^s}` and `e^{θ₀λ̄⟨w⟩^s}`.

`𝖡(τ,M)` is left on the right rather than divided out: it is exactly the factor
`Density.le_Phisharp` pairs with `‖f̂‖` to produce `Φ^♯`. -/
theorem majorant_core (P : LDParameters d) {t tau : ℝ} (h0 : 0 ≤ tau) (hle : tau ≤ t)
    (k l : LatticeVec d) (w : EuclideanSpace ℝ (Fin d))
    (hHL : HLregion k l tau (t • latticeToEuclidean k - w)) :
    streamSymbolA P t k
      ≤ 2 ^ (P.sigma / 2) * (3 / 2 : ℝ) ^ P.sigma
          * (Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0 * jbr w ^ P.s)
              * jbr w ^ P.sigma)
          * (symbolA P tau l (tau • latticeToEuclidean l)
              * Real.exp (-(cstar P.s * lam P tau)
                  * mixedBracket (k - l)
                      (t • latticeToEuclidean k - tau • latticeToEuclidean l) ^ P.s)
              * Real.exp (-(thetazero P.s * (lam P tau - lam P t))
                  * mixedBracket k (t • latticeToEuclidean k) ^ P.s))
          * symbolB P tau (k - l)
              (t • latticeToEuclidean k - w - tau • latticeToEuclidean l) := by
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hs1 : P.s < 1 := s_lt_one P
  have hsig : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  have hc0 : (0 : ℝ) < cstar P.s := cstar_pos hs0 hs1
  have hth0 : (0 : ℝ) < thetazero P.s := thetazero_pos P.s
  have hlamtau : (0 : ℝ) < lam P tau := lam_pos P tau
  have hlamt : (0 : ℝ) < lam P t := lam_pos P t
  have hlam0 : lam P tau ≤ lam P 0 := lam_le_lam_zero P h0
  have hgap : (0 : ℝ) ≤ lam P tau - lam P t := by
    have := (antitoneOn_lam P) (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr (le_trans h0 hle)) hle
    linarith
  have hjw0 : (0 : ℝ) ≤ jbr w ^ P.s := Real.rpow_nonneg (jbr_pos w).le _
  set xi : EuclideanSpace ℝ (Fin d) := t • latticeToEuclidean k - w with hxidef
  -- Step 2 (`eq:P12-weight-move`): the landed P11 weight move
  have h2 : streamSymbolA P t k
      ≤ 2 ^ (P.sigma / 2) * symbolA P t k xi * Real.exp (lam P 0 * jbr w ^ P.s)
          * jbr w ^ P.sigma := streamSymbolA_le_weight_move P t (le_trans h0 hle) k w
  -- Step 4 (`eq:P12-step4`): item 14, the one place the `HL` region is spent
  have h4 := transfer_HL P h0 hle k l xi hHL
  -- Step 3 (`eq:P12-fbound`): `⟨M⟩^{σ+1} ≥ 1`
  have h3 : Real.exp (lam P tau * mixedBracket (k - l) (xi - tau • latticeToEuclidean l) ^ P.s)
      ≤ symbolB P tau (k - l) (xi - tau • latticeToEuclidean l) := by
    rw [symbolB_eq]
    nth_rewrite 1 [← mul_one (Real.exp (lam P tau
      * mixedBracket (k - l) (xi - tau • latticeToEuclidean l) ^ P.s))]
    exact mul_le_mul_of_nonneg_left
      (one_le_mixedBracket_rpow (by linarith) _ _) (Real.exp_pos _).le
  -- Step 5 (`eq:P12-wshift`): the two velocity shifts by `w`
  have hshiftM : mixedBracket (k - l) (t • latticeToEuclidean k - tau • latticeToEuclidean l) ^ P.s
      ≤ mixedBracket (k - l) (xi - tau • latticeToEuclidean l) ^ P.s + jbr w ^ P.s := by
    have h := mixedBracket_rpow_wshift P (k - l) (xi - tau • latticeToEuclidean l) w
    rwa [show xi - tau • latticeToEuclidean l + w
      = t • latticeToEuclidean k - tau • latticeToEuclidean l by rw [hxidef]; abel] at h
  have hshiftK : mixedBracket k (t • latticeToEuclidean k) ^ P.s
      ≤ mixedBracket k xi ^ P.s + jbr w ^ P.s := by
    have h := mixedBracket_rpow_wshift P k xi w
    rwa [show xi + w = t • latticeToEuclidean k by rw [hxidef]; abel] at h
  -- Step 5 (`eq:P12-convert`): the two conversions, at the two `w`-free coefficients
  have hE1 : Real.exp (-(cstar P.s * lam P tau)
        * mixedBracket (k - l) (xi - tau • latticeToEuclidean l) ^ P.s)
      ≤ Real.exp (cstar P.s * lam P 0 * jbr w ^ P.s)
          * Real.exp (-(cstar P.s * lam P tau)
              * mixedBracket (k - l)
                  (t • latticeToEuclidean k - tau • latticeToEuclidean l) ^ P.s) :=
    exp_neg_mul_le_of_shift (mul_nonneg hc0.le hlamtau.le)
      (mul_le_mul_of_nonneg_left hlam0 hc0.le) hjw0 hshiftM
  have hE2 : Real.exp (-(thetazero P.s * (lam P tau - lam P t)) * mixedBracket k xi ^ P.s)
      ≤ Real.exp (thetazero P.s * lam P 0 * jbr w ^ P.s)
          * Real.exp (-(thetazero P.s * (lam P tau - lam P t))
              * mixedBracket k (t • latticeToEuclidean k) ^ P.s) :=
    exp_neg_mul_le_of_shift (mul_nonneg hth0.le hgap)
      (mul_le_mul_of_nonneg_left (by linarith) hth0.le) hjw0 hshiftK
  have hAL0 : (0 : ℝ) < symbolA P tau l (tau • latticeToEuclidean l) := symbolA_pos _ _ _ _
  have hBM0 : (0 : ℝ) < symbolB P tau (k - l) (xi - tau • latticeToEuclidean l) :=
    symbolB_pos _ _ _ _
  -- `e^{λ̄⟨w⟩^s}·e^{c_*λ̄⟨w⟩^s}·e^{θ₀λ̄⟨w⟩^s} = e^{μ_*⟨w⟩^s}`
  have hG : Real.exp (lam P 0 * jbr w ^ P.s)
        * (Real.exp (cstar P.s * lam P 0 * jbr w ^ P.s)
            * Real.exp (thetazero P.s * lam P 0 * jbr w ^ P.s))
      = Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0 * jbr w ^ P.s) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  set M : ℝ := mixedBracket (k - l) (xi - tau • latticeToEuclidean l) with hMdef
  set Mp : ℝ :=
    mixedBracket (k - l) (t • latticeToEuclidean k - tau • latticeToEuclidean l) with hMpdef
  set Kxi : ℝ := mixedBracket k xi with hKxidef
  set Kk : ℝ := mixedBracket k (t • latticeToEuclidean k) with hKkdef
  set AL : ℝ := symbolA P tau l (tau • latticeToEuclidean l) with hALdef
  set BM : ℝ := symbolB P tau (k - l) (xi - tau • latticeToEuclidean l) with hBMdef
  have h2p0 : (0 : ℝ) < 2 ^ (P.sigma / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h32p0 : (0 : ℝ) < (3 / 2 : ℝ) ^ P.sigma := Real.rpow_pos_of_pos (by norm_num) _
  have hWs0 : (0 : ℝ) < jbr w ^ P.sigma := Real.rpow_pos_of_pos (jbr_pos w) _
  have hG00 : (0 : ℝ) < Real.exp (lam P 0 * jbr w ^ P.s) := Real.exp_pos _
  -- Steps 3+4 combined: the `ξ`-frame bound on the bootstrap symbol
  have hstep1 : symbolA P t k xi
      ≤ (3 / 2 : ℝ) ^ P.sigma * AL * Real.exp (-(cstar P.s * lam P tau) * M ^ P.s)
          * Real.exp (-(thetazero P.s * (lam P tau - lam P t)) * Kxi ^ P.s) * BM := by
    have hcancel : Real.exp (-(lam P tau) * M ^ P.s) * Real.exp (lam P tau * M ^ P.s) = 1 := by
      rw [← Real.exp_add,
        show -(lam P tau) * M ^ P.s + lam P tau * M ^ P.s = 0 by ring, Real.exp_zero]
    have hR0 : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ P.sigma * AL
        * Real.exp (-(cstar P.s * lam P tau) * M ^ P.s)
        * Real.exp (-(thetazero P.s * (lam P tau - lam P t)) * Kxi ^ P.s) :=
      (mul_pos (mul_pos (mul_pos h32p0 hAL0) (Real.exp_pos _)) (Real.exp_pos _)).le
    calc symbolA P t k xi
        = symbolA P t k xi * Real.exp (-(lam P tau) * M ^ P.s)
            * Real.exp (lam P tau * M ^ P.s) := by
          rw [mul_assoc, hcancel, mul_one]
      _ ≤ ((3 / 2 : ℝ) ^ P.sigma * AL * Real.exp (-(cstar P.s * lam P tau) * M ^ P.s)
              * Real.exp (-(thetazero P.s * (lam P tau - lam P t)) * Kxi ^ P.s))
            * Real.exp (lam P tau * M ^ P.s) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ ≤ ((3 / 2 : ℝ) ^ P.sigma * AL * Real.exp (-(cstar P.s * lam P tau) * M ^ P.s)
              * Real.exp (-(thetazero P.s * (lam P tau - lam P t)) * Kxi ^ P.s)) * BM :=
          mul_le_mul_of_nonneg_left h3 hR0
  have hconst0 : (0 : ℝ) ≤ 2 ^ (P.sigma / 2) * (3 / 2 : ℝ) ^ P.sigma * AL * BM
      * Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ P.sigma :=
    (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h2p0 h32p0) hAL0) hBM0) hG00) hWs0).le
  calc streamSymbolA P t k
      ≤ 2 ^ (P.sigma / 2) * symbolA P t k xi * Real.exp (lam P 0 * jbr w ^ P.s)
          * jbr w ^ P.sigma := h2
    _ ≤ 2 ^ (P.sigma / 2)
          * ((3 / 2 : ℝ) ^ P.sigma * AL * Real.exp (-(cstar P.s * lam P tau) * M ^ P.s)
              * Real.exp (-(thetazero P.s * (lam P tau - lam P t)) * Kxi ^ P.s) * BM)
          * Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ P.sigma :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hstep1 h2p0.le) hG00.le) hWs0.le
    _ = (2 ^ (P.sigma / 2) * (3 / 2 : ℝ) ^ P.sigma * AL * BM
            * Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ P.sigma)
          * (Real.exp (-(cstar P.s * lam P tau) * M ^ P.s)
              * Real.exp (-(thetazero P.s * (lam P tau - lam P t)) * Kxi ^ P.s)) := by ring
    _ ≤ (2 ^ (P.sigma / 2) * (3 / 2 : ℝ) ^ P.sigma * AL * BM
            * Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ P.sigma)
          * ((Real.exp (cstar P.s * lam P 0 * jbr w ^ P.s)
                * Real.exp (-(cstar P.s * lam P tau) * Mp ^ P.s))
              * (Real.exp (thetazero P.s * lam P 0 * jbr w ^ P.s)
                * Real.exp (-(thetazero P.s * (lam P tau - lam P t)) * Kk ^ P.s))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hE1 hE2 (Real.exp_pos _).le (by positivity)) hconst0
    _ = 2 ^ (P.sigma / 2) * (3 / 2 : ℝ) ^ P.sigma
          * ((Real.exp (lam P 0 * jbr w ^ P.s)
              * (Real.exp (cstar P.s * lam P 0 * jbr w ^ P.s)
                  * Real.exp (thetazero P.s * lam P 0 * jbr w ^ P.s))) * jbr w ^ P.sigma)
          * (AL * Real.exp (-(cstar P.s * lam P tau) * Mp ^ P.s)
              * Real.exp (-(thetazero P.s * (lam P tau - lam P t)) * Kk ^ P.s)) * BM := by
        ring
    _ = _ := by rw [hG]

/-! ## Step 1 — the modulus of the double Bochner integral -/

/-- **Step 1 of `lem:P12-majorant`.** The modulus of `def:P12-THL`'s double integral is bounded by
the double `lintegral` of the moduli of its `ℓ`-summands, with the **outer** regularizer factor `r`
discarded by `‖r‖ ≤ 1`.

`enorm_integral_le_lintegral_enorm` is unconditional — a non-integrable Bochner integral is `0` and
the right-hand side is nonnegative — so, exactly as in P11's `Density.enorm_Tnl_le`, no
integrability hypothesis is needed and `ass:P10-D`'s absolute convergence of the `ℓ`-sum is never
assumed. `0 < ε` enters only through `thetaepsHeat_nonneg`.

`r` is generic (correction C2): the only property used is `‖r k ξ‖ ≤ 1`, so the bound lands once for
both `ς_ε(k,·)²` and `Π_ε(k)ς_ε(k,·)`. -/
theorem enorm_THL_le (P : LDParameters d) {eps : ℝ} (heps : 0 < eps)
    (W : LatticeVec d → ℂ) (rho : ℝ → LatticeVec d → ℂ)
    (A : ℝ → FieldTrace.MixedCoeffField d d)
    (r : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ)
    (hr : ∀ (k' : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)), ‖r k' xi‖ ≤ 1)
    (t : ℝ) (k : LatticeVec d) :
    ‖THL P eps W rho A r t k‖ₑ
      ≤ ∫⁻ tau in Set.Ioc (0 : ℝ) t, ∫⁻ xi : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                ‖Set.indicator {p : EuclideanSpace ℝ (Fin d) | HLregion k l.1 tau p}
                      (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                    * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                        (fieldSymbol W (rho tau) l.1)
                    * ((FieldTrace.sepsSymbol eps (k - l.1)
                        (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                    * A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ := by
  classical
  rw [THL, enorm_neg]
  refine le_trans (enorm_integral_le_lintegral_enorm _) (lintegral_mono fun tau => ?_)
  refine le_trans (enorm_integral_le_lintegral_enorm _) (lintegral_mono fun xi => ?_)
  set S : ℂ := ∑' l : {l : LatticeVec d // l ≠ 0},
    Set.indicator {p : EuclideanSpace ℝ (Fin d) | HLregion k l.1 tau p}
        (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
      * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
          (fieldSymbol W (rho tau) l.1)
      * ((FieldTrace.sepsSymbol eps (k - l.1) (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
      * A tau (k - l.1) (xi - tau • latticeToEuclidean l.1) with hS
  have hth0 : (0 : ℝ) ≤ FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi) :=
    FieldTrace.thetaepsHeat_nonneg heps _
  have hr1 : ‖r k xi‖ₑ ≤ (1 : ℝ≥0∞) := by
    rw [← ofReal_norm_eq_enorm, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact ENNReal.ofReal_le_ofReal (hr k xi)
  calc ‖(FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ) * r k xi * S‖ₑ
      = ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
          * ‖r k xi‖ₑ * ‖S‖ₑ := by
        rw [enorm_mul, enorm_mul, ← ofReal_norm_eq_enorm (((FieldTrace.thetaepsHeat eps
          (t • latticeToEuclidean k - xi) : ℝ) : ℂ)), Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hth0]
    _ ≤ ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
          * 1 * ‖S‖ₑ := by gcongr
    _ = ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi)) * ‖S‖ₑ := by
        rw [mul_one]
    _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        rw [hS]
        exact enorm_tsum_le_tsum_enorm

/-! ## Step 3's exit route — a single fiber value below `Φ_∞` -/

/-- Every fiber value of `Φ^♯` on the source's time window sits below `Φ_∞` (`eq:P12-Phiinfty`).

Two applications of `le_iSup` on the `ℝ≥0∞`-valued double supremum of `Density.Phiinfty`. This is
the last line of `eq:P12-fbound`: after `⟨M⟩^{−σ−1} ≤ 1` the distribution factor leaves the estimate
entirely, and what remains is a scalar kernel acting on `ϱ` alone (`rem:P12-trilinear`). -/
theorem Phisharp_le_Phiinfty (P : LDParameters d) {T : ℝ}
    (A : ℝ → (Fin d → ℕ) → FieldTrace.MixedCoeffField d d) {tau : ℝ}
    (htau : tau ∈ Set.Icc (0 : ℝ) T) (n : LatticeVec d) :
    Phisharp P (fun t => A t 0) tau n ≤ Phiinfty P A T := by
  rw [Phiinfty]
  exact le_iSup_of_le ⟨tau, htau⟩ (le_iSup_of_le n le_rfl)

/-! ## The `w`-block of `eq:P12-majorant` -/

/-- Measurability of `eq:P12-majorant`'s `w`-block `Θ_ε(w)·e^{μ_*⟨w⟩^s}·⟨w⟩^σ`, in `ℝ≥0∞`.

Continuity of each of the three factors, `Density.continuous_thetaepsHeat` for the first and
`FieldTrace.continuous_jbr_rpow` for the other two. -/
theorem measurable_wblockHL (P : LDParameters d) (eps : ℝ) :
    Measurable (fun w : EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (FieldTrace.thetaepsHeat eps w
        * Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0 * jbr w ^ P.s)
        * jbr w ^ P.sigma)) := by
  refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
  exact ((continuous_thetaepsHeat eps).mul
    (Real.continuous_exp.comp (continuous_const.mul
      (FieldTrace.continuous_jbr_rpow P.s)))).mul (FieldTrace.continuous_jbr_rpow P.sigma)

/-! ## The `dτ dw` interchange, without Tonelli

`eq:P12-majorant` puts `∫⁻ w` **outside** and the `τ`-history inside, while `def:P12-THL` writes the
reaction term with `τ` outside. In `[0,∞]` a general interchange is `lintegral_lintegral_swap`,
which needs `AEMeasurable` of the uncurried integrand on a product measure. It is not needed here:
the `w`-dependence of the majorant is *affine* in the two kernels, `S + ‖w‖·R` (that affineness is
exactly what `rem:P12-majorant-structure`(a) buys), so both orders reduce by pure `lintegral`
algebra to the same pair of products

    (∫⁻ Φ)·(∫⁻ S) + (∫⁻ Φ·‖w‖)·(∫⁻ R),

and the only hypothesis is measurability of `S` and `R` **in `τ` alone**. Same mechanism as P11's
`Density.lintegral_lintegral_muw_comm`, at a different separation. Nothing below is
Landau-damping-specific; it is kept beside its single consumer rather than promoted, as
`Base/SchurTestENN.lean` keeps its own `[0,∞]` algebra.
-/

/-- **The `dτ dw` interchange of `eq:P12-majorant`.** For an affine-in-`‖w‖` inner family, the two
integration orders agree; `hS`/`hR` are measurability in `τ` only. -/
theorem lintegral_wsep_comm (t : ℝ) (Phi : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (hPhi : Measurable Phi) (S R : ℝ → ℝ≥0∞) (hS : Measurable S) (hR : Measurable R) :
    (∫⁻ tau in Set.Ioc (0 : ℝ) t, ∫⁻ w : EuclideanSpace ℝ (Fin d),
        Phi w * (S tau + ENNReal.ofReal ‖w‖ * R tau))
      = ∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w
          * ((∫⁻ tau in Set.Ioc (0 : ℝ) t, S tau)
              + ENNReal.ofReal ‖w‖ * ∫⁻ tau in Set.Ioc (0 : ℝ) t, R tau) := by
  classical
  set jw : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun w => ENNReal.ofReal ‖w‖ with hjw
  have hjwmeas : Measurable jw := ENNReal.measurable_ofReal.comp measurable_norm
  have hPhiMul (c : ℝ≥0∞) : Measurable (fun w => Phi w * c) := hPhi.mul measurable_const
  have hPhiJw : Measurable (fun w => Phi w * jw w) := hPhi.mul hjwmeas
  set IS : ℝ≥0∞ := ∫⁻ tau in Set.Ioc (0 : ℝ) t, S tau with hIS
  set IR : ℝ≥0∞ := ∫⁻ tau in Set.Ioc (0 : ℝ) t, R tau with hIR
  have hleft : (∫⁻ tau in Set.Ioc (0 : ℝ) t, ∫⁻ w : EuclideanSpace ℝ (Fin d),
        Phi w * (S tau + jw w * R tau))
      = (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w) * IS
        + (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w * jw w) * IR := by
    have hinner : ∀ tau : ℝ, (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w * (S tau + jw w * R tau))
        = (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w) * S tau
          + (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w * jw w) * R tau := by
      intro tau
      have hpt : ∀ w : EuclideanSpace ℝ (Fin d),
          Phi w * (S tau + jw w * R tau) = Phi w * S tau + (Phi w * jw w) * R tau :=
        fun w => by ring
      rw [lintegral_congr hpt, lintegral_add_left (hPhiMul (S tau)) _,
        lintegral_mul_const _ hPhi, lintegral_mul_const _ hPhiJw]
    have hSOuter : Measurable (fun tau =>
        (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w) * S tau) := measurable_const.mul hS
    rw [lintegral_congr hinner, hIS, hIR, lintegral_add_left hSOuter _,
      lintegral_const_mul _ hS, lintegral_const_mul _ hR]
  have hright : (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w * (IS + jw w * IR))
      = (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w) * IS
        + (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w * jw w) * IR := by
    have hpt : ∀ w : EuclideanSpace ℝ (Fin d),
        Phi w * (IS + jw w * IR) = Phi w * IS + (Phi w * jw w) * IR := fun w => by ring
    rw [lintegral_congr hpt, lintegral_add_left (hPhiMul IS) _,
      lintegral_mul_const _ hPhi, lintegral_mul_const _ hPhiJw]
  rw [hleft, ← hright]

end LandauDamping.Density
