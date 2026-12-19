import LandauDamping.Limit.Forcing.CommutatorBound
import LandauDamping.Limit.Forcing.Lattice

/-!
# P21 Part B, branch (β) — the commutator majorant in the shape the assembly consumes

`Limit/Forcing/CommutatorBound.lean` bounds one lattice term of `Ĉ_B[w]` in each of the two
frequency regions of `eq:P08-regions`. Neither of its two region-specific forms, and **not** its
region-free dichotomy either, is in the shape `eq:P08-main` needs. This module produces that shape:
a single **region-free** majorant which is a sum of **three** products, each of which is a lattice
factor times a *shifted* datum field,

    ‖Σ_j Ê(ℓ)_j·p_j(k,η)·(B(t;X) − B(t;Y))·ŵ(Y)‖
      ≤ K(P)(1+|t|)·L_1(ℓ)·‖𝖡ŵ(Y)‖
      + K(P)(1+|t|)λ(t)·L_1(ℓ)·⟨X⟩^{s/2}·‖⟨∇⟩^{s/2}𝖡ŵ(Y)‖
      + K(P)(1+|t|)·L_{σ+1}(ℓ)·‖⟨·⟩e^{λ⟨·⟩^s}ŵ(Y)‖ ,

with `L_r(ℓ) = W_{r,λ(t),s}(ℓ,t·ℓ)·Σ_j‖Ê(ℓ)_j‖` the lattice factors of `Limit/Forcing/Lattice.lean`.
The case split on the region happens **inside** the proof; each region contributes two of the three
summands and the third is dropped by nonnegativity.

## Why three pieces, and why the region split cannot be avoided

Each of the three has a different destination in `eq:P08-main`, and the destinations are what
force the shape.

1. `L_1·‖𝖡ŵ‖` — the datum in the energy norm, the lattice factor at polynomial order **1**. The
   order matters: `Limit.latticeFactorL1_le` converts `L_1` into `⟨t⟩^{q−σ+1}·𝖱(t)`, *decaying*,
   because the density weight's `σ` polynomial powers exceed the one spent here by the surplus
   `κ = σ − q` of `rem:P08-two-t`.
2. `L_1·⟨X⟩^{s/2}·‖⟨∇⟩^{s/2}𝖡ŵ‖` — the **dissipation** piece. The `⟨X⟩^{s/2}` sits at the *outer*
   frequency on purpose: paired against `𝖡ŵ(X)` it produces `‖⟨∇⟩^{s/2}𝖡ŵ‖²`, which is `𝖣(t)`,
   and it is `lem:P08-split-s` (`Nonlinear.mixedBracket_rpow_split_regionII`) — available **only in
   Region II** — that puts it there. This is the only summand carrying `λ(t)`, and the only one
   whose time factor must decay: `forcingPre` asks for `λ(t)⟨t⟩^{2−κ}` at `κ ≥ 4`.
3. `L_{σ+1}·‖⟨·⟩e^{λ⟨·⟩^s}ŵ‖` — Region I's outer-symbol piece, where the commutator has no
   smallness and `B(t;X)` is absorbed onto the **lattice** side by `lem:P08-regionI`
   (`Nonlinear.regionI_sobolevGevreyWeight_le`). Its datum carries one polynomial power and the
   Gevrey factor, i.e. it has `σ` unused polynomial powers, which is what pays for the `ℓ¹_k`
   embedding `Limit.l1L2Norm_gevreyMul_one_le` downstream (`q ≤ σ`). Its lattice factor is at order
   `σ + 1`, has **no** surplus left against the order-`σ` density weight, and
   `Limit.latticeFactorL2_le` converts it at the cost of one growing `⟨t⟩` — which is fine, because
   this piece lands in `eq:P08-main`'s `C_♯⟨t⟩²𝖱𝖰` term.

   ⚠ **The streaming symbol sits on the datum here, not on the lattice (GATE P22-A).** P21 bounded
   `‖p_j(X)‖ ≤ (1+|t|)⟨X⟩ ≤ 9(1+|t|)⟨Z⟩` in *both* halves of Region I, which pushed the lattice
   factor to order `σ + 2` and left the datum bare. That is `lem:P08-T2`'s own `H(ℓ)` only when
   the density is measured at order `σ + 1`; against `eq:P09-Rfun`'s order-`σ` weight it would
   leave `⟨ℓ⟩^{2−γ_W}` after `lem:P08-fielddens` and would need `γ_W ≥ 2`, excluding Coulomb. The
   source instead uses `lem:P08-Dt` at the *shifted* frequency, `|η − tk| ≤ ⟨t⟩⟨Y⟩` — available
   here because `𝒟ₜ`'s symbol is `ℓ`-independent (`Nonlinear.dtSymbol_shift`) — putting the power
   on `G(Y) = ⟨Y⟩e^{λ⟨Y⟩^s}|ŵ(Y)|`. The `B(t;Y)` half of Region I keeps the P21 placement and
   merges into piece 1.

⚠ **`Limit.norm_commCoeff_symbolB_lattice_term_le_dichotomy` is not usable here, and neither is
`Limit.norm_commCoeff_symbolB_lattice_term_le_lowHigh`.** Both put the whole factor `B(t;Z)` on the
lattice side while keeping the datum at `𝖡ŵ(Y)`, i.e. they land in shape 3's *lattice* order with
shape 1's *datum*. That combination is dead on both counts: the surplus needed for the `⟨t⟩^{−κ}`
refund is spent, so `forcingPre`'s dissipation coefficient is unattainable at any constant; and the
datum has no unused weight, so the `ℓ¹_k` embedding would demand `γ_W > 1 + d/2` instead of
`ass:P08-W`'s `γ_W ≥ 1`, excluding the Coulomb case. Region I is therefore re-derived here along
the **source's** route (`lem:P08-T2`, `lem:P08-T3`), which `CommutatorBound.lean`'s own docstring
records as the route it deliberately did not take.

## Interval and regime

Every real `t` (no sign condition — the `t`-dependence is `1 + |t|`, inherited from
`Limit.norm_dtSymbol_le`, planner finding M1), every `d`, every `k, ℓ, η`, every field row `E` and
every coefficient field `w`. No summability: this is a single term of the lattice series. The
parameter side conditions `0 ≤ σ`, `0 < s ≤ 1`, `0 ≤ λ(t)` are derived from the `LDParameters`
hierarchy.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `eq:P08-regions`, `lem:P08-regionI`,
`lem:P08-split-s`, `lem:P08-T2` and `lem:P08-T4`'s pointwise steps.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The three weighted data fields -/

/-- **The datum weighted by the mixed Sobolev–Gevrey symbol of order `r`.**
`gevreyMul P t r w = W_{r,λ(t),s}·ŵ`, so that `r = σ+1` is `𝖡ŵ` (the energy carrier), `r = σ+1+s/2`
is `⟨∇⟩^{s/2}𝖡ŵ` (the dissipation carrier, `def:P01-quantities`) and `r = 0` is the bare Gevrey
factor `e^{λ⟨·⟩^s}ŵ` (Region I's datum). -/
def gevreyMul (P : LDParameters d) (t r : ℝ) (w : MixedCoeffField d d) : MixedCoeffField d d :=
  weightMulCoeff (sobolevGevreyWeight r (lam P t) P.s) w

theorem norm_gevreyMul (P : LDParameters d) (t r : ℝ) (w : MixedCoeffField d d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖gevreyMul P t r w k η‖ = sobolevGevreyWeight r (lam P t) P.s k η * ‖w k η‖ := by
  rw [gevreyMul, weightMulCoeff_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _)]

/-- **The energy carrier is the landed `symbolB` weighting.** `symbolB P t` and
`sobolevGevreyWeight (σ+1) (λ(t)) s` are the same function up to the order of two factors
(`symbolB_eq_sobolevGevreyWeight`), so the two spellings of the weighted datum agree. -/
theorem gevreyMul_sigma_eq (P : LDParameters d) (t : ℝ) (w : MixedCoeffField d d) :
    gevreyMul P t (P.sigma + 1) w = weightMulCoeff (symbolB P t) w := by
  funext k η
  rw [gevreyMul, weightMulCoeff_apply, weightMulCoeff_apply, symbolB_eq_sobolevGevreyWeight]

/-- **The dissipation carrier is the energy carrier with one extra `⟨X⟩^{s/2}`** — the half-split
of `Main/Functionals.lean`'s `sobolevGevreyWeight_half_split`, read on the coefficient carrier. -/
theorem mixedBracket_rpow_mul_norm_gevreyMul (P : LDParameters d) (t : ℝ)
    (w : MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k η ^ (P.s / 2) * ‖gevreyMul P t (P.sigma + 1) w k η‖
      = ‖gevreyMul P t (P.sigma + 1 + P.s / 2) w k η‖ := by
  rw [norm_gevreyMul, norm_gevreyMul,
    sobolevGevreyWeight_order_shift (P.sigma + 1 + P.s / 2) (P.sigma + 1) (lam P t) P.s k η,
    show P.sigma + 1 + P.s / 2 - (P.sigma + 1) = P.s / 2 by ring]
  ring

/-! ## The constant -/

/-- **The three-piece majorant's constant**, an upper bound for all three the two regions produce:
`(8/7)·(9/8)C_{s,σ}` from Region II (the `9/8` of `eq:P08-regionII-brackets` and the `8/7` of
`lem:P08-split-s`), `9` from `⟨X⟩ ≤ 9⟨Z⟩` in Region I's `B(Y)` half, and `9^{σ+1}` from
`lem:P08-regionI`'s absorption in its `B(X)` half — the latter dominated by the `9^{σ+2}` kept
here, which is what P21's placement of the streaming symbol needed and is left in place so that the
constant, and hence `Limit.Csharp'`/`Limit.Cflat'`, is unchanged by GATE P22-A. It depends on
`(s, σ)` alone. -/
def commPieceConst (P : LDParameters d) : ℝ :=
  max ((8 / 7 : ℝ) * commSymbolBConst P) (9 ^ (P.sigma + 2))

theorem commPieceConst_pos (P : LDParameters d) : 0 < commPieceConst P :=
  lt_of_lt_of_le (by linarith [commSymbolBConst_pos P]) (le_max_left _ _)

theorem commPieceConst_nonneg (P : LDParameters d) : 0 ≤ commPieceConst P :=
  (commPieceConst_pos P).le

theorem commSymbolBConst_le_commPieceConst (P : LDParameters d) :
    commSymbolBConst P ≤ commPieceConst P :=
  le_trans (by linarith [commSymbolBConst_nonneg P]) (le_max_left _ _)

theorem commSymbolBConst_mul_le_commPieceConst (P : LDParameters d) :
    (8 / 7 : ℝ) * commSymbolBConst P ≤ commPieceConst P := le_max_left _ _

theorem nine_le_commPieceConst (P : LDParameters d) : (9 : ℝ) ≤ commPieceConst P := by
  refine le_trans ?_ (le_max_right _ _)
  calc (9 : ℝ) = (9 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 9).symm
    _ ≤ (9 : ℝ) ^ (P.sigma + 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [sigma_nonneg P])

theorem nine_rpow_le_commPieceConst (P : LDParameters d) :
    (9 : ℝ) ^ (P.sigma + 2) ≤ commPieceConst P := le_max_right _ _

/-- **`9^{σ+1} ≤ K(P)`** — Region I's absorption constant `lem:P08-regionI`, which is what the
third piece of the majorant actually spends after GATE P22-A moved the outer streaming symbol from
the lattice side to the datum side. -/
theorem nine_rpow_sigma_add_one_le_commPieceConst (P : LDParameters d) :
    (9 : ℝ) ^ (P.sigma + 1) ≤ commPieceConst P :=
  le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    (nine_rpow_le_commPieceConst P)

/-! ## The region-free three-piece majorant -/

/-- **The pointwise commutator majorant, region-free, in the three-piece shape `eq:P08-main`'s
assembly consumes.**

At every `(k, η)` and every `ℓ`, with `X = (k,η)`, `Y = (k−ℓ, η−t·ℓ)`, `Z = (ℓ, t·ℓ)`,

    ‖Σ_j Ê(ℓ)_j·p_j(X)·(B(t;X) − B(t;Y))·ŵ(Y)‖
      ≤ K(P)(1+|t|)·L_1(ℓ)·‖𝖡ŵ(Y)‖
      + K(P)(1+|t|)·λ(t)·L_1(ℓ)·⟨X⟩^{s/2}·‖⟨∇⟩^{s/2}𝖡ŵ(Y)‖
      + K(P)(1+|t|)·L_{σ+1}(ℓ)·‖⟨·⟩e^{λ(t)⟨·⟩^s}ŵ(Y)‖ .

**Region II** (`⟨Z⟩ ≤ ⟨Y⟩/8`) supplies the first two summands from the landed
`Limit.norm_commCoeff_symbolB_lattice_term_le`, whose `(λ(t)⟨Y⟩^s + 1)` factor splits into `1` — the
first summand — and `λ(t)⟨Y⟩^s`, which `lem:P08-split-s` distributes symmetrically as
`(8/7)λ(t)⟨X⟩^{s/2}⟨Y⟩^{s/2}`, the second half joining the datum to make the dissipation carrier;
its exponential rate `c₀ = s·8^{s−1} ≤ 1` is padded up to `λ(t)`. The third summand is dropped by
nonnegativity.

**Region I** (`⟨Y⟩ ≤ 8⟨Z⟩`) supplies the first and third from `|B(X) − B(Y)| ≤ B(X) + B(Y)`,
measuring the streaming symbol differently in the two halves — this is `lem:P08-T3` and
`lem:P08-T2` respectively, and it is what keeps `γ_W ≥ 1` sufficient (GATE P22-A):

* the `B(Y)` half keeps the datum in the energy norm and pays `⟨X⟩ ≤ 9⟨Z⟩` on the streaming
  symbol, landing in the first summand;
* the `B(X)` half is absorbed onto the lattice side by `lem:P08-regionI`,
  `B(X) ≤ 9^{σ+1}e^{λ(t)⟨Y⟩^s}B(Z)`, and its streaming symbol is measured at the **shifted**
  frequency, `‖p_j(X)‖ ≤ (1+|t|)⟨Y⟩` (`Nonlinear.dtSymbol_shift` plus `norm_dtSymbol_le` at `Y`),
  so the surviving `⟨Y⟩` joins the datum rather than the lattice: the datum becomes
  `gevreyMul P t 1 w` and the lattice factor stays at order `σ + 1`.

The second summand is dropped.

Regime: every real `t` (no sign condition), every `k, ℓ, η`, every `E`, `w`, every `d`. No
summability. Faithfulness: exact — this is `lem:P08-T2` and `lem:P08-T4`'s pointwise content,
before any summation, with this packet's constant. -/
theorem norm_commCoeff_symbolB_term_le_three (P : LDParameters d) (t : ℝ)
    (E : LatticeVec d → Fin d → ℂ) (w : MixedCoeffField d d)
    (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
          * ((symbolB P t k η
              - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
          * w (k - l) (η - t • latticeToEuclidean l)‖
      ≤ commPieceConst P * (1 + |t|)
            * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                * ∑ j : Fin d, ‖E l j‖)
            * ‖gevreyMul P t (P.sigma + 1) w (k - l) (η - t • latticeToEuclidean l)‖
        + commPieceConst P * (1 + |t|) * lam P t
            * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                * ∑ j : Fin d, ‖E l j‖)
            * (mixedBracket k η ^ (P.s / 2)
                * ‖gevreyMul P t (P.sigma + 1 + P.s / 2) w
                    (k - l) (η - t • latticeToEuclidean l)‖)
        + commPieceConst P * (1 + |t|)
            * (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
                * ∑ j : Fin d, ‖E l j‖)
            * ‖gevreyMul P t 1 w (k - l) (η - t • latticeToEuclidean l)‖ := by
  classical
  have hσ : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hs1 : P.s ≤ 1 := s_le_one P
  have hlam : (0 : ℝ) ≤ lam P t := (lam_pos P t).le
  have ht0 : (0 : ℝ) ≤ 1 + |t| := by positivity
  have hK : (0 : ℝ) ≤ commPieceConst P := commPieceConst_nonneg P
  have hSnn : (0 : ℝ) ≤ ∑ j : Fin d, ‖E l j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hZ1 : (1 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) :=
    one_le_mixedBracket_onLine t l
  have hZpos : (0 : ℝ) < mixedBracket l (t • latticeToEuclidean l) :=
    lt_of_lt_of_le zero_lt_one hZ1
  have hexpZ : (0 : ℝ)
      < Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s) := Real.exp_pos _
  -- the three summands are individually nonnegative
  have hW1nn : (0 : ℝ) ≤ sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l) :=
    sobolevGevreyWeight_nonneg _ _ _ _ _
  have hW2nn : (0 : ℝ)
      ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l) :=
    sobolevGevreyWeight_nonneg _ _ _ _ _
  have hP1nn : (0 : ℝ) ≤ commPieceConst P * (1 + |t|)
      * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
          * ∑ j : Fin d, ‖E l j‖)
      * ‖gevreyMul P t (P.sigma + 1) w (k - l) (η - t • latticeToEuclidean l)‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hK ht0) (mul_nonneg hW1nn hSnn)) (norm_nonneg _)
  have hP2nn : (0 : ℝ) ≤ commPieceConst P * (1 + |t|) * lam P t
      * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
          * ∑ j : Fin d, ‖E l j‖)
      * (mixedBracket k η ^ (P.s / 2)
          * ‖gevreyMul P t (P.sigma + 1 + P.s / 2) w (k - l) (η - t • latticeToEuclidean l)‖) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK ht0) hlam) (mul_nonneg hW1nn hSnn))
      (mul_nonneg (Real.rpow_nonneg (mixedBracket_nonneg _ _) _) (norm_nonneg _))
  have hP3nn : (0 : ℝ) ≤ commPieceConst P * (1 + |t|)
      * (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
          * ∑ j : Fin d, ‖E l j‖)
      * ‖gevreyMul P t 1 w (k - l) (η - t • latticeToEuclidean l)‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hK ht0) (mul_nonneg hW2nn hSnn)) (norm_nonneg _)
  have insertMiddle : ∀ a b c : ℝ, 0 ≤ b → a + c ≤ a + b + c := by
    intro a b c hb
    linarith
  by_cases hreg : mixedBracket l (t • latticeToEuclidean l)
      ≤ 1 / 8 * mixedBracket (k - l) (η - t • latticeToEuclidean l)
  · -- Region II: the landed sharp majorant, its `(λ⟨Y⟩^s + 1)` split into the two carriers
    have hcore := norm_commCoeff_symbolB_lattice_term_le P t E w k l η hreg
    -- pad the exponential rate `c₀ = s·8^{s−1} ≤ 1`
    have hc0 : P.s * (8 : ℝ) ^ (P.s - 1) ≤ 1 := by
      have h8 : (8 : ℝ) ^ (P.s - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      have h8nn : (0 : ℝ) ≤ (8 : ℝ) ^ (P.s - 1) := Real.rpow_nonneg (by norm_num) _
      nlinarith
    have hZs : (0 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) ^ P.s :=
      Real.rpow_nonneg hZpos.le _
    have hexple : Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
          * mixedBracket l (t • latticeToEuclidean l) ^ P.s)
        ≤ Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_nonneg (sub_nonneg.mpr hc0) (mul_nonneg hlam hZs)]
    have hlatII : mixedBracket l (t • latticeToEuclidean l)
          * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
              * mixedBracket l (t • latticeToEuclidean l) ^ P.s)
        ≤ sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l) := by
      rw [sobolevGevreyWeight, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hexple hZpos.le
    -- `lem:P08-split-s`
    have hsplit := Nonlinear.mixedBracket_rpow_split_regionII (d := d) hs0.le hs1 t k l η hreg
    -- the datum bookkeeping
    have hPsi : ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖
        = ‖gevreyMul P t (P.sigma + 1) w (k - l) (η - t • latticeToEuclidean l)‖ := by
      rw [gevreyMul_sigma_eq]
    have hhalf := mixedBracket_rpow_mul_norm_gevreyMul P t w (k - l)
      (η - t • latticeToEuclidean l)
    set Ynorm : ℝ := ‖gevreyMul P t (P.sigma + 1) w (k - l) (η - t • latticeToEuclidean l)‖
      with hYnorm
    set Yhalf : ℝ :=
      ‖gevreyMul P t (P.sigma + 1 + P.s / 2) w (k - l) (η - t • latticeToEuclidean l)‖
      with hYhalf
    have hYnn : (0 : ℝ) ≤ Ynorm := norm_nonneg _
    -- the two-summand split of the derivative factor
    have hderiv : (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
          * Ynorm
        ≤ Ynorm + (8 / 7 : ℝ) * lam P t * (mixedBracket k η ^ (P.s / 2) * Yhalf) := by
      have hstep : lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s * Ynorm
          ≤ (8 / 7 : ℝ) * lam P t * (mixedBracket k η ^ (P.s / 2) * Yhalf) := by
        have h1 : mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s * Ynorm
            ≤ (8 / 7 : ℝ) * (mixedBracket k η ^ (P.s / 2)
                * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (P.s / 2)) * Ynorm :=
          mul_le_mul_of_nonneg_right hsplit hYnn
        have h2 : (8 / 7 : ℝ) * (mixedBracket k η ^ (P.s / 2)
              * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (P.s / 2)) * Ynorm
            = (8 / 7 : ℝ) * (mixedBracket k η ^ (P.s / 2)
                * (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (P.s / 2) * Ynorm)) := by
          ring
        have h3 : mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (P.s / 2) * Ynorm
            = Yhalf := by rw [hYnorm, hYhalf, hhalf]
        rw [h2, h3] at h1
        calc lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s * Ynorm
            = lam P t * (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s * Ynorm) := by
              ring
          _ ≤ lam P t * ((8 / 7 : ℝ) * (mixedBracket k η ^ (P.s / 2) * Yhalf)) :=
              mul_le_mul_of_nonneg_left h1 hlam
          _ = (8 / 7 : ℝ) * lam P t * (mixedBracket k η ^ (P.s / 2) * Yhalf) := by ring
      nlinarith [hstep]
    -- assemble Region II
    have hrest : (0 : ℝ) ≤ commSymbolBConst P * (1 + |t|) := mul_nonneg
      (commSymbolBConst_nonneg P) ht0
    have hmain : ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
            * ((symbolB P t k η
                - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l)‖
        ≤ commSymbolBConst P * (1 + |t|)
            * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                * ∑ j : Fin d, ‖E l j‖)
            * (Ynorm + (8 / 7 : ℝ) * lam P t * (mixedBracket k η ^ (P.s / 2) * Yhalf)) := by
      refine le_trans hcore ?_
      rw [hPsi] at *
      have hlatnn : (0 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l)
          * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
              * mixedBracket l (t • latticeToEuclidean l) ^ P.s) :=
        mul_nonneg hZpos.le (Real.exp_pos _).le
      have hpolynn : (0 : ℝ)
          ≤ lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1 := by
        have := Real.rpow_nonneg
          (mixedBracket_nonneg (k - l) (η - t • latticeToEuclidean l)) P.s
        nlinarith
      calc commSymbolBConst P * (1 + |t|)
              * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
              * (mixedBracket l (t • latticeToEuclidean l)
                  * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
                      * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
              * (∑ j : Fin d, ‖E l j‖) * Ynorm
          = (commSymbolBConst P * (1 + |t|))
              * ((mixedBracket l (t • latticeToEuclidean l)
                    * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
                        * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
                * (∑ j : Fin d, ‖E l j‖))
              * ((lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
                  * Ynorm) := by ring
        _ ≤ (commSymbolBConst P * (1 + |t|))
              * ((sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l))
                * (∑ j : Fin d, ‖E l j‖))
              * (Ynorm + (8 / 7 : ℝ) * lam P t
                  * (mixedBracket k η ^ (P.s / 2) * Yhalf)) := by
            refine mul_le_mul ?_ hderiv (mul_nonneg hpolynn hYnn) ?_
            · exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hlatII hSnn) hrest
            · exact mul_nonneg hrest (mul_nonneg hW1nn hSnn)
        _ = commSymbolBConst P * (1 + |t|)
              * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                  * ∑ j : Fin d, ‖E l j‖)
              * (Ynorm + (8 / 7 : ℝ) * lam P t
                  * (mixedBracket k η ^ (P.s / 2) * Yhalf)) := by ring
    refine le_trans hmain ?_
    have hCle : commSymbolBConst P ≤ commPieceConst P := commSymbolBConst_le_commPieceConst P
    have hCle' : (8 / 7 : ℝ) * commSymbolBConst P ≤ commPieceConst P :=
      commSymbolBConst_mul_le_commPieceConst P
    have hbase : (0 : ℝ) ≤ (1 + |t|)
        * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
            * ∑ j : Fin d, ‖E l j‖) :=
      mul_nonneg ht0 (mul_nonneg hW1nn hSnn)
    have hhalfnn : (0 : ℝ) ≤ mixedBracket k η ^ (P.s / 2) * Yhalf :=
      mul_nonneg (Real.rpow_nonneg (mixedBracket_nonneg _ _) _) (norm_nonneg _)
    have hstep1 : commSymbolBConst P
          * ((1 + |t|)
              * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                  * ∑ j : Fin d, ‖E l j‖))
          * Ynorm
        ≤ commPieceConst P
          * ((1 + |t|)
              * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                  * ∑ j : Fin d, ‖E l j‖))
          * Ynorm :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle hbase) hYnn
    have hstep2 : ((8 / 7 : ℝ) * commSymbolBConst P)
          * ((1 + |t|)
              * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                  * ∑ j : Fin d, ‖E l j‖))
          * (lam P t * (mixedBracket k η ^ (P.s / 2) * Yhalf))
        ≤ commPieceConst P
          * ((1 + |t|)
              * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                  * ∑ j : Fin d, ‖E l j‖))
          * (lam P t * (mixedBracket k η ^ (P.s / 2) * Yhalf)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle' hbase)
        (mul_nonneg hlam hhalfnn)
    calc commSymbolBConst P * (1 + |t|)
            * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                * ∑ j : Fin d, ‖E l j‖)
            * (Ynorm + (8 / 7 : ℝ) * lam P t * (mixedBracket k η ^ (P.s / 2) * Yhalf))
        = commSymbolBConst P
            * ((1 + |t|)
                * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                    * ∑ j : Fin d, ‖E l j‖))
            * Ynorm
          + ((8 / 7 : ℝ) * commSymbolBConst P)
            * ((1 + |t|)
                * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                    * ∑ j : Fin d, ‖E l j‖))
            * (lam P t * (mixedBracket k η ^ (P.s / 2) * Yhalf)) := by ring
      _ ≤ commPieceConst P
            * ((1 + |t|)
                * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                    * ∑ j : Fin d, ‖E l j‖))
            * Ynorm
          + commPieceConst P
            * ((1 + |t|)
                * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                    * ∑ j : Fin d, ‖E l j‖))
            * (lam P t * (mixedBracket k η ^ (P.s / 2) * Yhalf)) := add_le_add hstep1 hstep2
      _ = commPieceConst P * (1 + |t|)
            * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                * ∑ j : Fin d, ‖E l j‖)
            * Ynorm
          + commPieceConst P * (1 + |t|) * lam P t
            * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                * ∑ j : Fin d, ‖E l j‖)
            * (mixedBracket k η ^ (P.s / 2) * Yhalf) := by ring
      _ ≤ _ := le_add_of_nonneg_right hP3nn
  · -- Region I: the crude split, with `B(X)` absorbed onto the lattice side
    have hY8 : mixedBracket (k - l) (η - t • latticeToEuclidean l)
        ≤ 8 * mixedBracket l (t • latticeToEuclidean l) := by
      have h := not_le.mp hreg
      linarith
    obtain ⟨hX9, habsorb⟩ :=
      Nonlinear.regionI_sobolevGevreyWeight_le (σ := P.sigma) (s := P.s) (lam := lam P t)
        hσ hs0.le hs1 hlam t k l η hY8
    have hBX : symbolB P t k η
        ≤ 9 ^ (P.sigma + 1)
            * Real.exp (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s)
            * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l) := by
      rw [symbolB_eq_sobolevGevreyWeight]
      exact habsorb
    have hBYpos : 0 < symbolB P t (k - l) (η - t • latticeToEuclidean l) :=
      symbolB_pos P t (k - l) (η - t • latticeToEuclidean l)
    have hBXpos : 0 < symbolB P t k η := symbolB_pos P t k η
    -- the pointwise per-`j` bound
    have hj : ∀ j : Fin d,
        ‖E l j * Nonlinear.dtSymbol t k η j
            * ((symbolB P t k η
                - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l)‖
          ≤ ((9 : ℝ) * (1 + |t|)
                * sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                * ‖gevreyMul P t (P.sigma + 1) w (k - l) (η - t • latticeToEuclidean l)‖
              + (9 : ℝ) ^ (P.sigma + 1) * (1 + |t|)
                * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
                * ‖gevreyMul P t 1 w (k - l) (η - t • latticeToEuclidean l)‖) * ‖E l j‖ := by
      intro j
      have hprod : ‖E l j * Nonlinear.dtSymbol t k η j
            * ((symbolB P t k η
                - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l)‖
          = ‖E l j‖ * (‖Nonlinear.dtSymbol t k η j‖
              * |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|
              * ‖w (k - l) (η - t • latticeToEuclidean l)‖) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        ring
      rw [hprod, mul_comm (‖E l j‖)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      -- the streaming symbol, read against the lattice bracket for the `B(Y)` half …
      have hsym : ‖Nonlinear.dtSymbol t k η j‖
          ≤ (1 + |t|) * (9 * mixedBracket l (t • latticeToEuclidean l)) :=
        le_trans (norm_dtSymbol_le t k η j) (mul_le_mul_of_nonneg_left hX9 ht0)
      -- … and against the *shifted* bracket for the `B(X)` half, which is `lem:P08-Dt`'s own
      -- placement: the symbol of `𝒟ₜ` is `ℓ`-independent (`Nonlinear.dtSymbol_shift`), so it may
      -- be measured at `Y` instead of at `X`. This is what keeps Region I's lattice factor at
      -- order `σ + 1` rather than `σ + 2`, and hence what makes `latticeFactorL2_le` available at
      -- the order-`σ` density weight under `ass:P08-W`'s `γ_W ≥ 1` (GATE P22-A).
      have hsymY : ‖Nonlinear.dtSymbol t k η j‖
          ≤ (1 + |t|) * mixedBracket (k - l) (η - t • latticeToEuclidean l) := by
        rw [← Nonlinear.dtSymbol_shift t k l η j]
        exact norm_dtSymbol_le t (k - l) (η - t • latticeToEuclidean l) j
      have hdiff : |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|
          ≤ symbolB P t k η + symbolB P t (k - l) (η - t • latticeToEuclidean l) := by
        rw [abs_le]; constructor <;> linarith
      have hRnn : (0 : ℝ) ≤ (1 + |t|) * (9 * mixedBracket l (t • latticeToEuclidean l)) :=
        mul_nonneg ht0 (by linarith)
      have hYbr : (0 : ℝ) ≤ (1 + |t|) * mixedBracket (k - l) (η - t • latticeToEuclidean l) :=
        mul_nonneg ht0 (mixedBracket_nonneg _ _)
      have hdtnn : (0 : ℝ) ≤ ‖Nonlinear.dtSymbol t k η j‖ := norm_nonneg _
      have hstep : ‖Nonlinear.dtSymbol t k η j‖
            * |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|
          ≤ ((1 + |t|) * (9 * mixedBracket l (t • latticeToEuclidean l)))
              * symbolB P t (k - l) (η - t • latticeToEuclidean l)
            + ((1 + |t|) * mixedBracket (k - l) (η - t • latticeToEuclidean l))
              * symbolB P t k η := by
        have hY : ‖Nonlinear.dtSymbol t k η j‖
              * symbolB P t (k - l) (η - t • latticeToEuclidean l)
            ≤ ((1 + |t|) * (9 * mixedBracket l (t • latticeToEuclidean l)))
              * symbolB P t (k - l) (η - t • latticeToEuclidean l) :=
          mul_le_mul_of_nonneg_right hsym hBYpos.le
        have hX : ‖Nonlinear.dtSymbol t k η j‖ * symbolB P t k η
            ≤ ((1 + |t|) * mixedBracket (k - l) (η - t • latticeToEuclidean l))
              * symbolB P t k η :=
          mul_le_mul_of_nonneg_right hsymY hBXpos.le
        calc ‖Nonlinear.dtSymbol t k η j‖
              * |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|
            ≤ ‖Nonlinear.dtSymbol t k η j‖
              * (symbolB P t k η + symbolB P t (k - l) (η - t • latticeToEuclidean l)) :=
              mul_le_mul_of_nonneg_left hdiff hdtnn
          _ = ‖Nonlinear.dtSymbol t k η j‖
                * symbolB P t (k - l) (η - t • latticeToEuclidean l)
              + ‖Nonlinear.dtSymbol t k η j‖ * symbolB P t k η := by ring
          _ ≤ _ := add_le_add hY hX
      have hwnn : (0 : ℝ) ≤ ‖w (k - l) (η - t • latticeToEuclidean l)‖ := norm_nonneg _
      -- the `B(Y)` half stays in the energy carrier
      have hYterm : ((1 + |t|) * (9 * mixedBracket l (t • latticeToEuclidean l)))
            * symbolB P t (k - l) (η - t • latticeToEuclidean l)
            * ‖w (k - l) (η - t • latticeToEuclidean l)‖
          ≤ (9 : ℝ) * (1 + |t|)
            * sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
            * ‖gevreyMul P t (P.sigma + 1) w (k - l) (η - t • latticeToEuclidean l)‖ := by
        have hnorm : ‖gevreyMul P t (P.sigma + 1) w (k - l) (η - t • latticeToEuclidean l)‖
            = symbolB P t (k - l) (η - t • latticeToEuclidean l)
              * ‖w (k - l) (η - t • latticeToEuclidean l)‖ := by
          rw [norm_gevreyMul, symbolB_eq_sobolevGevreyWeight]
        have hZle : mixedBracket l (t • latticeToEuclidean l)
            ≤ sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l) := by
          rw [sobolevGevreyWeight, Real.rpow_one]
          have h1 : (1 : ℝ)
              ≤ Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s) := by
            rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
            exact Real.exp_le_exp.mpr (mul_nonneg hlam (Real.rpow_nonneg hZpos.le _))
          nlinarith
        rw [hnorm]
        have hbase : (0 : ℝ)
            ≤ symbolB P t (k - l) (η - t • latticeToEuclidean l)
              * ‖w (k - l) (η - t • latticeToEuclidean l)‖ :=
          mul_nonneg hBYpos.le hwnn
        have h9t : (0 : ℝ) ≤ 9 * (1 + |t|) := by positivity
        calc (1 + |t|) * (9 * mixedBracket l (t • latticeToEuclidean l))
                * symbolB P t (k - l) (η - t • latticeToEuclidean l)
                * ‖w (k - l) (η - t • latticeToEuclidean l)‖
            = 9 * (1 + |t|) * mixedBracket l (t • latticeToEuclidean l)
                * (symbolB P t (k - l) (η - t • latticeToEuclidean l)
                    * ‖w (k - l) (η - t • latticeToEuclidean l)‖) := by ring
          _ ≤ 9 * (1 + |t|)
                * sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                * (symbolB P t (k - l) (η - t • latticeToEuclidean l)
                    * ‖w (k - l) (η - t • latticeToEuclidean l)‖) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZle h9t) hbase
      -- the `B(X)` half moves to the lattice side, at order `σ + 1`; the streaming symbol it
      -- carries stays on the **datum** side, where it becomes the order-`1` carrier
      have hXterm : ((1 + |t|) * mixedBracket (k - l) (η - t • latticeToEuclidean l))
            * symbolB P t k η * ‖w (k - l) (η - t • latticeToEuclidean l)‖
          ≤ (9 : ℝ) ^ (P.sigma + 1) * (1 + |t|)
            * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
            * ‖gevreyMul P t 1 w (k - l) (η - t • latticeToEuclidean l)‖ := by
        have hnorm1 : ‖gevreyMul P t 1 w (k - l) (η - t • latticeToEuclidean l)‖
            = mixedBracket (k - l) (η - t • latticeToEuclidean l)
              * Real.exp (lam P t
                  * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s)
              * ‖w (k - l) (η - t • latticeToEuclidean l)‖ := by
          rw [norm_gevreyMul, sobolevGevreyWeight, Real.rpow_one]
        rw [hnorm1]
        have hWnn1 : (0 : ℝ)
            ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l) :=
          sobolevGevreyWeight_nonneg _ _ _ _ _
        have hexpY : (0 : ℝ)
            ≤ Real.exp (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s) :=
          (Real.exp_pos _).le
        have hmul : ((1 + |t|) * mixedBracket (k - l) (η - t • latticeToEuclidean l))
              * symbolB P t k η
            ≤ ((1 + |t|) * mixedBracket (k - l) (η - t • latticeToEuclidean l))
              * (9 ^ (P.sigma + 1)
                  * Real.exp (lam P t
                      * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s)
                  * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l
                      (t • latticeToEuclidean l)) :=
          mul_le_mul_of_nonneg_left hBX hYbr
        have hfin := mul_le_mul_of_nonneg_right hmul hwnn
        refine le_trans hfin (le_of_eq ?_)
        ring
      calc ‖Nonlinear.dtSymbol t k η j‖
              * |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|
              * ‖w (k - l) (η - t • latticeToEuclidean l)‖
          ≤ (((1 + |t|) * (9 * mixedBracket l (t • latticeToEuclidean l)))
                * symbolB P t (k - l) (η - t • latticeToEuclidean l)
              + ((1 + |t|) * mixedBracket (k - l) (η - t • latticeToEuclidean l))
                * symbolB P t k η)
              * ‖w (k - l) (η - t • latticeToEuclidean l)‖ :=
            mul_le_mul_of_nonneg_right hstep hwnn
        _ = ((1 + |t|) * (9 * mixedBracket l (t • latticeToEuclidean l)))
              * symbolB P t (k - l) (η - t • latticeToEuclidean l)
              * ‖w (k - l) (η - t • latticeToEuclidean l)‖
            + ((1 + |t|) * mixedBracket (k - l) (η - t • latticeToEuclidean l))
              * symbolB P t k η * ‖w (k - l) (η - t • latticeToEuclidean l)‖ := by ring
        _ ≤ _ := add_le_add hYterm hXterm
    -- sum over `j`, then pad the constants and add the dropped second summand
    have hsum : ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
            * ((symbolB P t k η
                - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l)‖
        ≤ ((9 : ℝ) * (1 + |t|)
              * sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
              * ‖gevreyMul P t (P.sigma + 1) w (k - l) (η - t • latticeToEuclidean l)‖
            + (9 : ℝ) ^ (P.sigma + 1) * (1 + |t|)
              * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
              * ‖gevreyMul P t 1 w (k - l) (η - t • latticeToEuclidean l)‖)
          * ∑ j : Fin d, ‖E l j‖ := by
      calc ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
              * ((symbolB P t k η
                  - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
              * w (k - l) (η - t • latticeToEuclidean l)‖
          ≤ ∑ j : Fin d, ‖E l j * Nonlinear.dtSymbol t k η j
              * ((symbolB P t k η
                  - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
              * w (k - l) (η - t • latticeToEuclidean l)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin d, ((9 : ℝ) * (1 + |t|)
                * sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                * ‖gevreyMul P t (P.sigma + 1) w (k - l) (η - t • latticeToEuclidean l)‖
              + (9 : ℝ) ^ (P.sigma + 1) * (1 + |t|)
                * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
                * ‖gevreyMul P t 1 w (k - l) (η - t • latticeToEuclidean l)‖) * ‖E l j‖ :=
            Finset.sum_le_sum fun j _ => hj j
        _ = _ := by rw [← Finset.mul_sum]
    refine le_trans hsum ?_
    have h9 : (9 : ℝ) ≤ commPieceConst P := nine_le_commPieceConst P
    have h9' : (9 : ℝ) ^ (P.sigma + 1) ≤ commPieceConst P :=
      nine_rpow_sigma_add_one_le_commPieceConst P
    have hA : (0 : ℝ) ≤ (1 + |t|)
        * sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
        * ‖gevreyMul P t (P.sigma + 1) w (k - l) (η - t • latticeToEuclidean l)‖
        * ∑ j : Fin d, ‖E l j‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg ht0 hW1nn) (norm_nonneg _)) hSnn
    have hB : (0 : ℝ) ≤ (1 + |t|)
        * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
        * ‖gevreyMul P t 1 w (k - l) (η - t • latticeToEuclidean l)‖
        * ∑ j : Fin d, ‖E l j‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg ht0 hW2nn) (norm_nonneg _)) hSnn
    calc ((9 : ℝ) * (1 + |t|)
            * sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
            * ‖gevreyMul P t (P.sigma + 1) w (k - l) (η - t • latticeToEuclidean l)‖
          + (9 : ℝ) ^ (P.sigma + 1) * (1 + |t|)
            * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
            * ‖gevreyMul P t 1 w (k - l) (η - t • latticeToEuclidean l)‖)
        * ∑ j : Fin d, ‖E l j‖
        = (9 : ℝ) * ((1 + |t|)
              * sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
              * ‖gevreyMul P t (P.sigma + 1) w (k - l) (η - t • latticeToEuclidean l)‖
              * ∑ j : Fin d, ‖E l j‖)
          + (9 : ℝ) ^ (P.sigma + 1) * ((1 + |t|)
              * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
              * ‖gevreyMul P t 1 w (k - l) (η - t • latticeToEuclidean l)‖
              * ∑ j : Fin d, ‖E l j‖) := by ring
      _ ≤ commPieceConst P * ((1 + |t|)
              * sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
              * ‖gevreyMul P t (P.sigma + 1) w (k - l) (η - t • latticeToEuclidean l)‖
              * ∑ j : Fin d, ‖E l j‖)
          + commPieceConst P * ((1 + |t|)
              * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
              * ‖gevreyMul P t 1 w (k - l) (η - t • latticeToEuclidean l)‖
              * ∑ j : Fin d, ‖E l j‖) :=
          add_le_add (mul_le_mul_of_nonneg_right h9 hA) (mul_le_mul_of_nonneg_right h9' hB)
      _ = commPieceConst P * (1 + |t|)
            * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                * ∑ j : Fin d, ‖E l j‖)
            * ‖gevreyMul P t (P.sigma + 1) w (k - l) (η - t • latticeToEuclidean l)‖
          + commPieceConst P * (1 + |t|)
            * (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
                * ∑ j : Fin d, ‖E l j‖)
            * ‖gevreyMul P t 1 w (k - l) (η - t • latticeToEuclidean l)‖ := by ring
      _ ≤ _ := insertMiddle _ _ _ hP2nn

end

end Limit

end LandauDamping
