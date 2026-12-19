import LandauDamping.Limit.Forcing.Pairing

/-!
# P22 moment-cancellation Layer B — `lem:P08-T0` on the coefficient carrier

(Blueprint `_formalization/p22_moment_cancellation.blueprint.md` §4, items B1–B6.)

`prop:P08-decomp` leaves three error families `𝒱_α`, `𝒮^{in}_α`, `𝒮^{out}_α` beside the exact
cancellation. Each of them is a pairing of `𝖡x` against `𝖡` of a **shear of `y` against the field
`Ê`, carried by an outer-frequency multiplier `μ`**, and §1 of the blueprint's table shows that all
five of the shapes that occur differ only in which `x`, `y` and `μ` are substituted. This module
prices that one shape, once:

    |Re ⟪𝖡x , 𝖡(Ê ⋆_t μ·y)⟫| ≤ K·P_reg·L_W·S_q·⟨t⟩·𝖱(t)·‖𝖡x‖·‖𝖡y‖ ,   ‖μ(k,η)_j‖ ≤ K .

## Two pieces, not three, and why the region split still cannot be skipped

This is the landed pair `Limit.norm_commCoeff_symbolB_term_le_three` +
`Limit.ofReal_abs_re_comm_pairing_le` with the commutator **difference** `B(X) − B(Y)` replaced by
the bare `B(X)`, and therefore with the dissipation summand deleted: nothing here produces a
`λ(t)⟨Y⟩^s` factor, so `lem:P08-split-s` never fires and only two of the three destinations occur.

⚠ **The region split is still needed, and this was checked rather than assumed.** The region-free
`LandauDamping.symbolB_prod_le_of_bare` does give `B(X) ≤ 2^{(σ+1)/2}⟨Z⟩^{σ+1}e^{λ⟨Z⟩^s}B(Y)`, but
it pairs a lattice factor at order `σ+1` with a datum at order `σ+1`, so the `ℓ¹_k` embedding would
demand `q + (σ+1) ≤ σ+1`, i.e. `q ≤ 0`; equivalently the `ℓ¹` lattice sum would need
`γ_W > 1 + d/2`, excluding Coulomb. That is the combination `Limit/Forcing/Region.lean`'s ⚠ block
records as *"dead on both counts"* (`DEC-P21-region-dichotomy-unusable`).

So the split is by `⟨Z⟩ ≤ (1/8)⟨Y⟩`, exactly as in `Region.lean`:

* **Region I** (`⟨Y⟩ ≤ 8⟨Z⟩`) — `lem:P08-regionI` absorbs `B(X) ≤ 9^{σ+1}e^{λ⟨Y⟩^s}B(Z)` onto the
  lattice side at order `σ+1`; the datum is left bare Gevrey, `gevreyMul P t 0 y`, whose `σ+1`
  unused polynomial powers pay for the `ℓ¹_k` embedding `Limit.l1L2Norm_gevreyMul_zero_le`
  (side condition `q + 0 ≤ σ + 1`, i.e. `Limit.qOrder_le_sigma`). Lattice sum in `ℓ²`,
  `Limit.latticeFactorL2_le`.
* **Region II** (`⟨Z⟩ ≤ (1/8)⟨Y⟩`) — `lem:P08-regionII` gives `B(X) ≤ (9/8)^{σ+1}e^{λ⟨Z⟩^s}B(Y)`,
  the exponential is padded to the order-`1` lattice weight by `1 ≤ ⟨Z⟩`, and the datum is the
  energy carrier `𝖡y`. Lattice sum in `ℓ¹`, `Limit.latticeFactorL1_le`, whose surplus
  `⟨t⟩^{q−σ+1} ≤ 1` is discarded.

## Interval and regime

Every `d`, every `P`, every real `t` (the `⟨t⟩`-powers are `jbr`, even in `t`), every potential
satisfying `ass:P08-W` at `γ_W ≥ 1`, every bounded outer multiplier `μ`, and every pair of
coefficient fields. The pointwise item B3 has **no** hypothesis beyond `‖μ‖ ≤ K` and `0 ≤ K`; the
analytic licences appear only at B4, where the pairing becomes a series of integrals.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-T0` (`eq:P08-T0`), through
`lem:P08-regionI` / `lem:P08-regionII` for the pointwise step and `lem:P08-fielddens` /
`lem:P08-field` for the two lattice sums.

## Disclosed deviations from the blueprint

* **The blueprint's import list is short by one.** It names
  `Limit.Forcing.{Region,Lattice}` and `Limit.CauchyRepair.MixedNorm`, but items B4 and B5 consume
  four declarations that live in `Limit/Forcing/Pairing.lean` —
  `tsum_lintegral_mul_le_ennMixedL2_mul`, `ofReal_abs_re_coeffPairing_le`,
  `ennMixedL2_gevreyMul_sq` and `l1L2Norm_gevreyMul_zero_le` — plus
  `aestronglyMeasurable_gevreyMul`, which P22 Layer A moved there. `Pairing.lean` imports all three
  of the listed modules transitively, so the single import above replaces the list rather than
  extending it.
* B2's constant is written `9^{σ+1} + (9/8)^{σ+1}`, the **region** half of `eq:P08-M`'s
  `P = √2·S_q·C_W·(9^{σ+1} + (9/8)^{σ+1})` only; the three carrier-side factors `√2`, `S_q`, `C_W`
  arrive separately downstream (through `latticeFieldConst`, `Nonlinear.Sq` and the
  `1 + |t| ≤ √2⟨t⟩` step, none of which is spent here — this shape has no streaming symbol of its
  own, a bounded `μ` standing in its place).
  Do not "reconcile" it with `Nonlinear.Pconst`.
* B3's multiplier `μ` is evaluated at the **outer** frequency `(k,η)`, which is where
  `eq:P08-Sindef`/`eq:P08-Soutdef` put `π_γ`, and which is legitimate for the streaming symbol by
  `Nonlinear.dtSymbol_shift` (item B6 is that bridge).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Item B1 — the sheared product against a bounded outer multiplier -/

/-- **The shear of `y` against the field row `E`, carried by an outer-frequency multiplier `μ`:**

    (E ⋆_t μ·y)(k,η) = Σ_ℓ Σ_j Ê(ℓ)_j·μ(k,η)_j·ŷ(k−ℓ, η−tℓ) .

A `tsum`, hence total, with Mathlib's junk value `0` off summability — exactly the convention
`Limit.commCoeffW` and `Limit.shearDot` already use.

⚠ **`μ` is evaluated at the OUTER frequency `(k, η)`, not at the shifted one.** That is where
`eq:P08-Sindef` and `eq:P08-Soutdef` put the mismatch symbol `π_γ = ∂_η^γ σ_ε`, and it is
legitimate for the streaming symbol too because `𝒟ₜ`'s symbol is `ℓ`-independent
(`Nonlinear.dtSymbol_shift`); `shearMulCoeff_dtSymbol_eq_shearDot_dtMul` is that bridge, and it is
what lets P21's Bβ5 be quoted against a `shearMulCoeff`.

Faithfulness: exact (definition; no source label). -/
def shearMulCoeff (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (μ : LatticeVec d → EuclideanSpace ℝ (Fin d) → Fin d → ℂ)
    (y : MixedCoeffField d d) : MixedCoeffField d d :=
  fun k η => ∑' l : LatticeVec d, ∑ j : Fin d,
    E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)

theorem shearMulCoeff_apply (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (μ : LatticeVec d → EuclideanSpace ℝ (Fin d) → Fin d → ℂ)
    (y : MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    shearMulCoeff t E μ y k η
      = ∑' l : LatticeVec d, ∑ j : Fin d,
          E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l) := rfl

/-! ## Item B2 — the region constant -/

/-- **The region half of `eq:P08-M`'s constant `P`.**

`eq:P08-M` reads `P = √2·S_q·C_W·(9^{σ+1} + (9/8)^{σ+1})`. This definition is the parenthesis
alone — the two absorption constants of `lem:P08-regionI` and `lem:P08-regionII`, written
separately rather than merged. The other three factors are supplied downstream and are *not*
duplicated here: `C_W` and the punctured-lattice comparison arrive through
`Limit.latticeFieldConst`, `S_q` through `Nonlinear.Sq`, and `√2` would come from the
`1 + |t| ≤ √2⟨t⟩` step, which this shape never takes because it carries no streaming symbol of its
own (a bounded `μ` replaces it).

⚠ Do **not** reconcile this with `Nonlinear.Pconst`: that is the `CylinderL2` carrier's merged
form of the same source constant, and the two are deliberately different objects.

Depends on `σ` alone. Faithfulness: exact (constant). -/
def shearPieceConst (P : LDParameters d) : ℝ :=
  (9 : ℝ) ^ (P.sigma + 1) + (9 / 8 : ℝ) ^ (P.sigma + 1)

theorem shearPieceConst_pos (P : LDParameters d) : 0 < shearPieceConst P := by
  have h1 : (0 : ℝ) < (9 : ℝ) ^ (P.sigma + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (0 : ℝ) < (9 / 8 : ℝ) ^ (P.sigma + 1) := Real.rpow_pos_of_pos (by norm_num) _
  rw [shearPieceConst]
  linarith

theorem shearPieceConst_nonneg (P : LDParameters d) : 0 ≤ shearPieceConst P :=
  (shearPieceConst_pos P).le

/-! ## Item B3 — the pointwise two-piece majorant -/

/-- **`lem:P08-T0`'s pointwise step, region-free, in the two-piece shape the pairing consumes.**

At every `(k, η)` and every `ℓ`, with `X = (k,η)`, `Y = (k−ℓ, η−t·ℓ)`, `Z = (ℓ, t·ℓ)`, and any
multiplier with `‖μ(k,η)_j‖ ≤ K`,

    ‖B(t;X)·Σ_j Ê(ℓ)_j·μ(X)_j·ŷ(Y)‖
      ≤ K·9^{σ+1}·L_{σ+1}(ℓ)·‖e^{λ(t)⟨·⟩^s}ŷ(Y)‖
        + K·(9/8)^{σ+1}·L_1(ℓ)·‖𝖡ŷ(Y)‖ ,

`L_r(ℓ) = W_{r,λ(t),s}(ℓ,t·ℓ)·Σ_j‖Ê(ℓ)_j‖`. The case split on the region happens **inside** the
proof; each region supplies one summand and the other is dropped by nonnegativity.

Regime: every real `t` (no sign condition), every `k, ℓ, η`, every `E`, `μ` with `‖μ‖ ≤ K`, every
`y`, every `d`. No summability — this is one term of the lattice series.

Faithfulness: exact — `lem:P08-T0`'s pointwise content with a bounded outer multiplier in place of
the source's implicit `1`, and with the two region constants written separately rather than merged
into `eq:P08-M`'s `P`. -/
theorem norm_symbolB_shearMul_term_le_two (P : LDParameters d) (t K : ℝ) (hK : 0 ≤ K)
    (E : LatticeVec d → Fin d → ℂ)
    (μ : LatticeVec d → EuclideanSpace ℝ (Fin d) → Fin d → ℂ)
    (hμ : ∀ k η j, ‖μ k η j‖ ≤ K) (y : MixedCoeffField d d)
    (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖((symbolB P t k η : ℝ) : ℂ)
        * ∑ j : Fin d, E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖
      ≤ K * (9 : ℝ) ^ (P.sigma + 1)
            * (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
                * ∑ j : Fin d, ‖E l j‖)
            * ‖gevreyMul P t 0 y (k - l) (η - t • latticeToEuclidean l)‖
        + K * (9 / 8 : ℝ) ^ (P.sigma + 1)
            * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                * ∑ j : Fin d, ‖E l j‖)
            * ‖gevreyMul P t (P.sigma + 1) y (k - l) (η - t • latticeToEuclidean l)‖ := by
  classical
  have hσ : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hs1 : P.s ≤ 1 := s_le_one P
  have hlam : (0 : ℝ) ≤ lam P t := (lam_pos P t).le
  have hSnn : (0 : ℝ) ≤ ∑ j : Fin d, ‖E l j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hynn : (0 : ℝ) ≤ ‖y (k - l) (η - t • latticeToEuclidean l)‖ := norm_nonneg _
  have hW1nn : (0 : ℝ) ≤ sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l) :=
    sobolevGevreyWeight_nonneg _ _ _ _ _
  have hWσnn : (0 : ℝ)
      ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l) :=
    sobolevGevreyWeight_nonneg _ _ _ _ _
  have h9nn : (0 : ℝ) ≤ (9 : ℝ) ^ (P.sigma + 1) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have h98nn : (0 : ℝ) ≤ (9 / 8 : ℝ) ^ (P.sigma + 1) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have hZ1 : (1 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) :=
    one_le_mixedBracket_onLine t l
  -- the two summands are individually nonnegative
  have hS1nn : (0 : ℝ) ≤ K * (9 : ℝ) ^ (P.sigma + 1)
      * (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
          * ∑ j : Fin d, ‖E l j‖)
      * ‖gevreyMul P t 0 y (k - l) (η - t • latticeToEuclidean l)‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hK h9nn) (mul_nonneg hWσnn hSnn)) (norm_nonneg _)
  have hS2nn : (0 : ℝ) ≤ K * (9 / 8 : ℝ) ^ (P.sigma + 1)
      * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
          * ∑ j : Fin d, ‖E l j‖)
      * ‖gevreyMul P t (P.sigma + 1) y (k - l) (η - t • latticeToEuclidean l)‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hK h98nn) (mul_nonneg hW1nn hSnn)) (norm_nonneg _)
  -- the bounded multiplier costs exactly `K`, and the field row factors out
  have hinner : ‖∑ j : Fin d, E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖
      ≤ (∑ j : Fin d, ‖E l j‖) * K * ‖y (k - l) (η - t • latticeToEuclidean l)‖ := by
    refine le_trans (norm_sum_le _ _) ?_
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        ‖E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖
          ≤ ‖E l j‖ * (K * ‖y (k - l) (η - t • latticeToEuclidean l)‖) := by
      intro j _
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hμ k η j) hynn) (norm_nonneg _)
    refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
    rw [← Finset.sum_mul]
    ring
  -- the outer symbol is nonnegative, so the norm of the product splits
  have hsplit : ‖((symbolB P t k η : ℝ) : ℂ)
        * ∑ j : Fin d, E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖
      = symbolB P t k η
        * ‖∑ j : Fin d, E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (symbolB_pos P t k η).le]
  have hBXnn : (0 : ℝ) ≤ symbolB P t k η := (symbolB_pos P t k η).le
  have hmain : symbolB P t k η
        * ‖∑ j : Fin d, E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖
      ≤ symbolB P t k η
        * ((∑ j : Fin d, ‖E l j‖) * K * ‖y (k - l) (η - t • latticeToEuclidean l)‖) :=
    mul_le_mul_of_nonneg_left hinner hBXnn
  rw [hsplit]
  refine le_trans hmain ?_
  by_cases hreg : mixedBracket l (t • latticeToEuclidean l)
      ≤ 1 / 8 * mixedBracket (k - l) (η - t • latticeToEuclidean l)
  · -- Region II: the datum is the energy carrier, the lattice factor is at order `1`
    obtain ⟨-, -, hBX⟩ :=
      Nonlinear.regionII_sobolevGevreyWeight_le (σ := P.sigma) (s := P.s) (lam := lam P t)
        hσ hs0.le hs1 hlam t k l η hreg
    have hBX' : symbolB P t k η
        ≤ (9 / 8 : ℝ) ^ (P.sigma + 1)
            * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s)
            * symbolB P t (k - l) (η - t • latticeToEuclidean l) := by
      rw [symbolB_eq_sobolevGevreyWeight, symbolB_eq_sobolevGevreyWeight]
      exact hBX
    -- pad `e^{λ⟨Z⟩^s} ≤ ⟨Z⟩e^{λ⟨Z⟩^s} = W_1(Z)`
    have hpad : Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s)
        ≤ sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l) := by
      rw [sobolevGevreyWeight, Real.rpow_one]
      nlinarith [(Real.exp_pos (lam P t
        * mixedBracket l (t • latticeToEuclidean l) ^ P.s)).le, hZ1]
    have hBX2 : symbolB P t k η
        ≤ (9 / 8 : ℝ) ^ (P.sigma + 1)
            * sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
            * symbolB P t (k - l) (η - t • latticeToEuclidean l) := by
      refine le_trans hBX' ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpad h98nn)
        (symbolB_pos P t (k - l) (η - t • latticeToEuclidean l)).le
    have hdatum : symbolB P t (k - l) (η - t • latticeToEuclidean l)
          * ‖y (k - l) (η - t • latticeToEuclidean l)‖
        = ‖gevreyMul P t (P.sigma + 1) y (k - l) (η - t • latticeToEuclidean l)‖ := by
      rw [norm_gevreyMul, symbolB_eq_sobolevGevreyWeight]
    have hrhsnn : (0 : ℝ) ≤ (∑ j : Fin d, ‖E l j‖) * K
        * ‖y (k - l) (η - t • latticeToEuclidean l)‖ :=
      mul_nonneg (mul_nonneg hSnn hK) hynn
    calc symbolB P t k η
          * ((∑ j : Fin d, ‖E l j‖) * K * ‖y (k - l) (η - t • latticeToEuclidean l)‖)
        ≤ ((9 / 8 : ℝ) ^ (P.sigma + 1)
              * sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
              * symbolB P t (k - l) (η - t • latticeToEuclidean l))
            * ((∑ j : Fin d, ‖E l j‖) * K
                * ‖y (k - l) (η - t • latticeToEuclidean l)‖) :=
          mul_le_mul_of_nonneg_right hBX2 hrhsnn
      _ = K * (9 / 8 : ℝ) ^ (P.sigma + 1)
            * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                * ∑ j : Fin d, ‖E l j‖)
            * (symbolB P t (k - l) (η - t • latticeToEuclidean l)
                * ‖y (k - l) (η - t • latticeToEuclidean l)‖) := by ring
      _ = K * (9 / 8 : ℝ) ^ (P.sigma + 1)
            * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                * ∑ j : Fin d, ‖E l j‖)
            * ‖gevreyMul P t (P.sigma + 1) y (k - l) (η - t • latticeToEuclidean l)‖ := by
          rw [hdatum]
      _ ≤ _ := le_add_of_nonneg_left hS1nn
  · -- Region I: the symbol is absorbed onto the lattice at order `σ+1`, the datum stays bare
    have hY8 : mixedBracket (k - l) (η - t • latticeToEuclidean l)
        ≤ 8 * mixedBracket l (t • latticeToEuclidean l) := by
      have h := not_le.mp hreg
      linarith
    obtain ⟨-, habsorb⟩ :=
      Nonlinear.regionI_sobolevGevreyWeight_le (σ := P.sigma) (s := P.s) (lam := lam P t)
        hσ hs0.le hs1 hlam t k l η hY8
    have hBX : symbolB P t k η
        ≤ (9 : ℝ) ^ (P.sigma + 1)
            * Real.exp (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s)
            * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l) := by
      rw [symbolB_eq_sobolevGevreyWeight]
      exact habsorb
    have hdatum : Real.exp (lam P t
            * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s)
          * ‖y (k - l) (η - t • latticeToEuclidean l)‖
        = ‖gevreyMul P t 0 y (k - l) (η - t • latticeToEuclidean l)‖ := by
      rw [norm_gevreyMul, sobolevGevreyWeight, Real.rpow_zero, one_mul]
    have hrhsnn : (0 : ℝ) ≤ (∑ j : Fin d, ‖E l j‖) * K
        * ‖y (k - l) (η - t • latticeToEuclidean l)‖ :=
      mul_nonneg (mul_nonneg hSnn hK) hynn
    calc symbolB P t k η
          * ((∑ j : Fin d, ‖E l j‖) * K * ‖y (k - l) (η - t • latticeToEuclidean l)‖)
        ≤ ((9 : ℝ) ^ (P.sigma + 1)
              * Real.exp (lam P t
                  * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s)
              * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l))
            * ((∑ j : Fin d, ‖E l j‖) * K
                * ‖y (k - l) (η - t • latticeToEuclidean l)‖) :=
          mul_le_mul_of_nonneg_right hBX hrhsnn
      _ = K * (9 : ℝ) ^ (P.sigma + 1)
            * (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
                * ∑ j : Fin d, ‖E l j‖)
            * (Real.exp (lam P t
                  * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s)
                * ‖y (k - l) (η - t • latticeToEuclidean l)‖) := by ring
      _ = K * (9 : ℝ) ^ (P.sigma + 1)
            * (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
                * ∑ j : Fin d, ‖E l j‖)
            * ‖gevreyMul P t 0 y (k - l) (η - t • latticeToEuclidean l)‖ := by rw [hdatum]
      _ ≤ _ := le_add_of_nonneg_right hS2nn

/-! ## Item B4 — `eq:P08-T0` in `[0,∞]` -/

/-- **`eq:P08-T0` on the coefficient carrier, in `[0,∞]`.**

    ofReal |Re ⟪𝖡x , 𝖡(Ê ⋆_t μ·y)⟫|
      ≤ ofReal(K·P_reg·L_W·S_q·⟨t⟩·𝖱(t)) · ‖𝖡x‖_{ℓ²_kL²_η}·‖𝖡y‖_{ℓ²_kL²_η} ,

with `P_reg = shearPieceConst P`, `L_W = latticeFieldConst d C_W γ_W`, `S_q = Nonlinear.Sq d` and
`𝖱 = ‖𝖠ρ̂(t)‖_{ℓ²_{k≠0}}` the Gevrey-weighted density norm at `eq:P09-Rfun`'s own order `σ`, on the
punctured lattice, of an independent density field `b`.

Six steps, two pieces: B3 termwise under `enorm_tsum_le_tsum_enorm`; the `η`-integral split by
`lintegral_add_left'`; the two lattice sums by `Limit.latticeFactorL2_le` (Region I, `ℓ²`) and
`Limit.latticeFactorL1_le` (Region II, `ℓ¹`, its surplus `⟨t⟩^{q−σ+1} ≤ 1` discarded); two
Cauchy–Schwarz applications, Region I through `Limit.ennMixedL2_shearConv_l2_le` +
`Limit.l1L2Norm_gevreyMul_zero_le` and Region II through
`Nonlinear.ennMixedL2_enorm_shearConv_le`; then addition and the padding `1 ≤ ⟨t⟩`.

Regime: every real `t`, every `d`, every `P`, every potential with `ass:P08-W` at `γ_W ≥ 1`, every
`K ≥ 0` and every `μ` bounded by it, every `x`, `y` with measurable fibres.

**Faithfulness: weaker** — the identity is `lem:P08-T0`'s, but it is stated under four analytic
licences the source's standing `L²` hypotheses supply without stating: `hρ` (square-summability of
the weighted density family off the zero mode), the two fibrewise measurability clauses, and
`habs`, the absolute convergence of the mode series, without which `Limit.coeffPairing` is
Mathlib's junk value `0` and the bound would be false rather than vacuous. -/
theorem ofReal_abs_re_shearMul_pairing_le (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (t : ℝ) (b : MixedCoeffField d d) {K : ℝ} (hK : 0 ≤ K)
    (μ : LatticeVec d → EuclideanSpace ℝ (Fin d) → Fin d → ℂ)
    (hμ : ∀ k η j, ‖μ k η j‖ ≤ K) (x y : MixedCoeffField d d)
    (hρ : Summable fun l : {l : LatticeVec d // l ≠ 0} => densityWeighted P b t l.1 ^ 2)
    (hmx : ∀ k : LatticeVec d,
      AEStronglyMeasurable (x k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hmy : ∀ k : LatticeVec d,
      AEStronglyMeasurable (y k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (habs : Summable fun k : LatticeVec d =>
      ‖∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (gevreyMul P t (P.sigma + 1) x k η)
          * gevreyMul P t (P.sigma + 1)
              (shearMulCoeff t (bareFieldCoeff W b t) μ y) k η‖) :
    ENNReal.ofReal |(coeffPairing (gevreyMul P t (P.sigma + 1) x)
          (gevreyMul P t (P.sigma + 1)
            (shearMulCoeff t (bareFieldCoeff W b t) μ y))).re|
      ≤ ENNReal.ofReal (K * shearPieceConst P * latticeFieldConst d C_W gamma
            * Nonlinear.Sq d * jbr t
            * punctStreamNormA P.sigma (lam P t) P.s t (bareTrace b t))
          * (ennMixedL2 (fun k η => ‖gevreyMul P t (P.sigma + 1) x k η‖ₑ)
              * ennMixedL2 (fun k η => ‖gevreyMul P t (P.sigma + 1) y k η‖ₑ)) := by
  classical
  set Efld : LatticeVec d → Fin d → ℂ := bareFieldCoeff W b t with hEfld
  set Bx : MixedCoeffField d d := gevreyMul P t (P.sigma + 1) x with hBx
  set By : MixedCoeffField d d := gevreyMul P t (P.sigma + 1) y with hBy
  set G0 : MixedCoeffField d d := gevreyMul P t 0 y with hG0
  set Sh : MixedCoeffField d d := shearMulCoeff t Efld μ y with hSh
  set Kf : ℝ := latticeFieldConst d C_W gamma with hKfdef
  set R : ℝ := punctStreamNormA P.sigma (lam P t) P.s t (bareTrace b t) with hRdef
  set H1 : LatticeVec d → ℝ :=
    fun l => K * (9 : ℝ) ^ (P.sigma + 1) * latticeFactor P W b t (P.sigma + 1) l with hH1def
  set H2 : LatticeVec d → ℝ :=
    fun l => K * (9 / 8 : ℝ) ^ (P.sigma + 1) * latticeFactor P W b t 1 l with hH2def
  -- elementary positivity
  have h9nn : (0 : ℝ) ≤ (9 : ℝ) ^ (P.sigma + 1) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have h98nn : (0 : ℝ) ≤ (9 / 8 : ℝ) ^ (P.sigma + 1) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have hKfnn : (0 : ℝ) ≤ Kf := latticeFieldConst_nonneg d hCW
  have hSq : (0 : ℝ) ≤ Nonlinear.Sq d := (Nonlinear.Sq_pos d).le
  have hRnn : (0 : ℝ) ≤ R := punctStreamNormA_nonneg _ _ _ _ _
  have hjbr1 : (1 : ℝ) ≤ jbr t := one_le_jbr t
  have hH1nn : ∀ l : LatticeVec d, 0 ≤ H1 l := fun l =>
    mul_nonneg (mul_nonneg hK h9nn) (latticeFactor_nonneg P W b t (P.sigma + 1) l)
  have hH2nn : ∀ l : LatticeVec d, 0 ≤ H2 l := fun l =>
    mul_nonneg (mul_nonneg hK h98nn) (latticeFactor_nonneg P W b t 1 l)
  -- measurability of the weighted data
  have hmBx : ∀ k : LatticeVec d,
      AEStronglyMeasurable (Bx k) (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun k =>
    aestronglyMeasurable_gevreyMul P t (P.sigma + 1) x k (hmx k)
  have hmBy : ∀ k : LatticeVec d,
      AEStronglyMeasurable (By k) (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun k =>
    aestronglyMeasurable_gevreyMul P t (P.sigma + 1) y k (hmy k)
  have hmG0 : ∀ k : LatticeVec d,
      AEStronglyMeasurable (G0 k) (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun k =>
    aestronglyMeasurable_gevreyMul P t 0 y k (hmy k)
  have heBx : ∀ k : LatticeVec d,
      AEMeasurable (fun η : EuclideanSpace ℝ (Fin d) => ‖Bx k η‖ₑ)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun k => (hmBx k).enorm
  have hshift : ∀ (u : MixedCoeffField d d),
      (∀ k : LatticeVec d,
        AEStronglyMeasurable (u k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) →
      ∀ k l : LatticeVec d, AEMeasurable
        (fun η : EuclideanSpace ℝ (Fin d) => ‖u (k - l) (η - t • latticeToEuclidean l)‖ₑ)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro u hu k l
    exact ((hu (k - l)).comp_measurePreserving
      (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (t • latticeToEuclidean l))).enorm
  have hM1meas : ∀ k : LatticeVec d, AEMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => ∑' l : LatticeVec d,
        ENNReal.ofReal (H1 l) * ‖G0 (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun k =>
    AEMeasurable.tsum fun l => (hshift G0 hmG0 k l).const_mul _
  have hM2meas : ∀ k : LatticeVec d, AEMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => ∑' l : LatticeVec d,
        ENNReal.ofReal (H2 l) * ‖By (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun k =>
    AEMeasurable.tsum fun l => (hshift By hmBy k l).const_mul _
  -- Step 1: the pointwise two-piece majorant
  have hmaj : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖gevreyMul P t (P.sigma + 1) Sh k η‖ₑ
        ≤ (∑' l : LatticeVec d,
              ENNReal.ofReal (H1 l) * ‖G0 (k - l) (η - t • latticeToEuclidean l)‖ₑ)
          + ∑' l : LatticeVec d,
              ENNReal.ofReal (H2 l) * ‖By (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
    intro k η
    have hexp : gevreyMul P t (P.sigma + 1) Sh k η
        = ∑' l : LatticeVec d, ((symbolB P t k η : ℝ) : ℂ)
            * ∑ j : Fin d, Efld l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l) := by
      rw [gevreyMul_sigma_eq, weightMulCoeff_apply, hSh, shearMulCoeff_apply]
      exact (tsum_mul_left).symm
    have hterm : ∀ l : LatticeVec d,
        ‖((symbolB P t k η : ℝ) : ℂ)
            * ∑ j : Fin d, Efld l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖ₑ
          ≤ ENNReal.ofReal (H1 l) * ‖G0 (k - l) (η - t • latticeToEuclidean l)‖ₑ
            + ENNReal.ofReal (H2 l) * ‖By (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
      intro l
      have hreal := norm_symbolB_shearMul_term_le_two P t K hK Efld μ hμ y k l η
      have hrw : K * (9 : ℝ) ^ (P.sigma + 1)
              * (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
                  * ∑ j : Fin d, ‖Efld l j‖)
              * ‖gevreyMul P t 0 y (k - l) (η - t • latticeToEuclidean l)‖
            + K * (9 / 8 : ℝ) ^ (P.sigma + 1)
              * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                  * ∑ j : Fin d, ‖Efld l j‖)
              * ‖gevreyMul P t (P.sigma + 1) y (k - l) (η - t • latticeToEuclidean l)‖
          = H1 l * ‖G0 (k - l) (η - t • latticeToEuclidean l)‖
            + H2 l * ‖By (k - l) (η - t • latticeToEuclidean l)‖ := by
        -- `simp only` closes this outright: after `set`, the two sides differ only by the
        -- associativity `simp` normalizes.
        simp only [hH1def, hH2def, hG0, hBy, latticeFactor, hEfld]
      rw [hrw] at hreal
      calc ‖((symbolB P t k η : ℝ) : ℂ)
              * ∑ j : Fin d, Efld l j * μ k η j
                  * y (k - l) (η - t • latticeToEuclidean l)‖ₑ
          ≤ ENNReal.ofReal (H1 l * ‖G0 (k - l) (η - t • latticeToEuclidean l)‖
              + H2 l * ‖By (k - l) (η - t • latticeToEuclidean l)‖) := by
            rw [← ofReal_norm_eq_enorm]
            exact ENNReal.ofReal_le_ofReal hreal
        _ = _ := by
            rw [ENNReal.ofReal_add (mul_nonneg (hH1nn l) (norm_nonneg _))
                (mul_nonneg (hH2nn l) (norm_nonneg _)),
              ENNReal.ofReal_mul (hH1nn l), ENNReal.ofReal_mul (hH2nn l),
              ofReal_norm_eq_enorm, ofReal_norm_eq_enorm]
    rw [hexp]
    refine le_trans enorm_tsum_le_tsum_enorm
      (le_trans (ENNReal.tsum_le_tsum hterm) (le_of_eq ?_))
    rw [ENNReal.tsum_add]
  -- Step 2: split the absolute pairing into its two integrals
  have hsplit : ∀ k : LatticeVec d,
      (∫⁻ η : EuclideanSpace ℝ (Fin d), ‖Bx k η‖ₑ
          * ‖gevreyMul P t (P.sigma + 1) Sh k η‖ₑ)
        ≤ (∫⁻ η : EuclideanSpace ℝ (Fin d), ‖Bx k η‖ₑ
              * ∑' l : LatticeVec d,
                  ENNReal.ofReal (H1 l) * ‖G0 (k - l) (η - t • latticeToEuclidean l)‖ₑ)
          + ∫⁻ η : EuclideanSpace ℝ (Fin d), ‖Bx k η‖ₑ
              * ∑' l : LatticeVec d,
                  ENNReal.ofReal (H2 l) * ‖By (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
    intro k
    have hpt : ∀ η : EuclideanSpace ℝ (Fin d),
        ‖Bx k η‖ₑ * ‖gevreyMul P t (P.sigma + 1) Sh k η‖ₑ
          ≤ ‖Bx k η‖ₑ * (∑' l : LatticeVec d,
                ENNReal.ofReal (H1 l) * ‖G0 (k - l) (η - t • latticeToEuclidean l)‖ₑ)
            + ‖Bx k η‖ₑ * ∑' l : LatticeVec d,
                ENNReal.ofReal (H2 l) * ‖By (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
      intro η
      calc ‖Bx k η‖ₑ * ‖gevreyMul P t (P.sigma + 1) Sh k η‖ₑ
          ≤ ‖Bx k η‖ₑ * ((∑' l : LatticeVec d,
                ENNReal.ofReal (H1 l) * ‖G0 (k - l) (η - t • latticeToEuclidean l)‖ₑ)
              + ∑' l : LatticeVec d,
                  ENNReal.ofReal (H2 l) * ‖By (k - l) (η - t • latticeToEuclidean l)‖ₑ) :=
            mul_le_mul' le_rfl (hmaj k η)
        _ = _ := by rw [mul_add]
    refine le_trans (lintegral_mono hpt) (le_of_eq ?_)
    exact lintegral_add_left' ((heBx k).mul (hM1meas k)) _
  -- Step 3: the two lattice sums
  obtain ⟨hsumL1, hleL1⟩ := latticeFactorL1_le P hCW (by linarith) W hW b t hρ
  obtain ⟨hsumL2, hleL2⟩ := latticeFactorL2_le P hCW hgam W hW b t hρ
  set qr : ℝ := ((Nonlinear.qOrder d : ℕ) : ℝ) with hqr
  have hqσ : qr ≤ P.sigma - 1 := qOrder_add_one_le_sigma P
  have hjbrq : jbr t ^ (qr - P.sigma + 1) ≤ 1 := by
    calc jbr t ^ (qr - P.sigma + 1) ≤ jbr t ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hjbr1 (by linarith)
      _ = 1 := Real.rpow_zero _
  have hjbrqnn : (0 : ℝ) ≤ jbr t ^ (qr - P.sigma + 1) := Real.rpow_nonneg (jbr_pos t).le _
  set B1 : ℝ := K * (9 : ℝ) ^ (P.sigma + 1) * (Kf * jbr t * R) with hB1def
  set B2 : ℝ :=
    K * (9 / 8 : ℝ) ^ (P.sigma + 1)
      * (Kf * Nonlinear.Sq d * jbr t ^ (qr - P.sigma + 1) * R) with hB2def
  have hH1sq : Summable fun l : LatticeVec d => H1 l ^ 2 := by
    have hpt1 : ∀ l : LatticeVec d,
        H1 l ^ 2 = (K * (9 : ℝ) ^ (P.sigma + 1)) ^ 2
          * latticeFactor P W b t (P.sigma + 1) l ^ 2 := by
      intro l
      simp only [hH1def]
      ring
    simpa only [hpt1] using hsumL2.mul_left ((K * (9 : ℝ) ^ (P.sigma + 1)) ^ 2)
  have hA1 : Real.sqrt (∑' l : LatticeVec d, H1 l ^ 2) ≤ B1 := by
    have hEq : (∑' l : LatticeVec d, H1 l ^ 2)
        = (K * (9 : ℝ) ^ (P.sigma + 1)) ^ 2
          * ∑' l : LatticeVec d, latticeFactor P W b t (P.sigma + 1) l ^ 2 := by
      rw [← tsum_mul_left]
      refine tsum_congr fun l => ?_
      simp only [hH1def]
      ring
    rw [hEq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hK h9nn), hB1def]
    exact mul_le_mul_of_nonneg_left hleL2 (mul_nonneg hK h9nn)
  have hA2 : (∑' l : LatticeVec d, ENNReal.ofReal (H2 l)) ≤ ENNReal.ofReal B2 := by
    have hsum : Summable H2 := by
      simpa only [hH2def] using hsumL1.mul_left (K * (9 / 8 : ℝ) ^ (P.sigma + 1))
    rw [← ENNReal.ofReal_tsum_of_nonneg hH2nn hsum]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : (∑' l : LatticeVec d, H2 l)
        = K * (9 / 8 : ℝ) ^ (P.sigma + 1)
          * ∑' l : LatticeVec d, latticeFactor P W b t 1 l := by
      simp only [hH2def]
      exact tsum_mul_left
    rw [heq, hB2def]
    exact mul_le_mul_of_nonneg_left hleL1 (mul_nonneg hK h98nn)
  -- Step 4: the two Cauchy–Schwarz applications
  have hCS1 : (∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d), ‖Bx k η‖ₑ
        * ∑' l : LatticeVec d,
            ENNReal.ofReal (H1 l) * ‖G0 (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      ≤ ennMixedL2 (fun k η => ‖Bx k η‖ₑ)
        * (ENNReal.ofReal B1
            * (ENNReal.ofReal (Nonlinear.Sq d) * ennMixedL2 (fun k η => ‖By k η‖ₑ))) := by
    refine le_trans (tsum_lintegral_mul_le_ennMixedL2_mul _ _ heBx hM1meas) ?_
    refine mul_le_mul' le_rfl ?_
    refine le_trans (ennMixedL2_shearConv_l2_le t H1 hH1nn hH1sq G0 hmG0) ?_
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hA1) (l1L2Norm_gevreyMul_zero_le P t y hmy)
  have hCS2 : (∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d), ‖Bx k η‖ₑ
        * ∑' l : LatticeVec d,
            ENNReal.ofReal (H2 l) * ‖By (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      ≤ ennMixedL2 (fun k η => ‖Bx k η‖ₑ)
        * (ENNReal.ofReal B2 * ennMixedL2 (fun k η => ‖By k η‖ₑ)) := by
    refine le_trans (tsum_lintegral_mul_le_ennMixedL2_mul _ _ heBx hM2meas) ?_
    refine mul_le_mul' le_rfl (le_trans (Nonlinear.ennMixedL2_enorm_shearConv_le t
      (fun l => ENNReal.ofReal (H2 l)) By hmBy) ?_)
    exact mul_le_mul' hA2 le_rfl
  -- Step 5: assemble
  have hpairbd : ENNReal.ofReal |(coeffPairing Bx (gevreyMul P t (P.sigma + 1) Sh)).re|
      ≤ ennMixedL2 (fun k η => ‖Bx k η‖ₑ)
          * (ENNReal.ofReal B1
              * (ENNReal.ofReal (Nonlinear.Sq d) * ennMixedL2 (fun k η => ‖By k η‖ₑ)))
        + ennMixedL2 (fun k η => ‖Bx k η‖ₑ)
          * (ENNReal.ofReal B2 * ennMixedL2 (fun k η => ‖By k η‖ₑ)) := by
    refine le_trans (ofReal_abs_re_coeffPairing_le Bx (gevreyMul P t (P.sigma + 1) Sh) habs) ?_
    refine le_trans (ENNReal.tsum_le_tsum hsplit) ?_
    rw [ENNReal.tsum_add]
    exact add_le_add hCS1 hCS2
  -- Step 6: the constant
  have hB1nn : (0 : ℝ) ≤ B1 := by
    rw [hB1def]
    exact mul_nonneg (mul_nonneg hK h9nn)
      (mul_nonneg (mul_nonneg hKfnn (jbr_pos t).le) hRnn)
  have hB2nn : (0 : ℝ) ≤ B2 := by
    rw [hB2def]
    exact mul_nonneg (mul_nonneg hK h98nn)
      (mul_nonneg (mul_nonneg (mul_nonneg hKfnn hSq) hjbrqnn) hRnn)
  have hrw : ennMixedL2 (fun k η => ‖Bx k η‖ₑ)
          * (ENNReal.ofReal B1
              * (ENNReal.ofReal (Nonlinear.Sq d) * ennMixedL2 (fun k η => ‖By k η‖ₑ)))
        + ennMixedL2 (fun k η => ‖Bx k η‖ₑ)
          * (ENNReal.ofReal B2 * ennMixedL2 (fun k η => ‖By k η‖ₑ))
      = (ENNReal.ofReal B1 * ENNReal.ofReal (Nonlinear.Sq d) + ENNReal.ofReal B2)
          * (ennMixedL2 (fun k η => ‖Bx k η‖ₑ) * ennMixedL2 (fun k η => ‖By k η‖ₑ)) := by
    ring
  rw [hrw] at hpairbd
  refine le_trans hpairbd (mul_le_mul' ?_ le_rfl)
  rw [← ENNReal.ofReal_mul hB1nn, ← ENNReal.ofReal_add (mul_nonneg hB1nn hSq) hB2nn]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbase : (0 : ℝ) ≤ K * Kf * Nonlinear.Sq d * R :=
    mul_nonneg (mul_nonneg (mul_nonneg hK hKfnn) hSq) hRnn
  have hstep2 : B2 ≤ K * (9 / 8 : ℝ) ^ (P.sigma + 1) * (Kf * Nonlinear.Sq d * jbr t * R) := by
    rw [hB2def]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK h98nn)
    have hmul : jbr t ^ (qr - P.sigma + 1) ≤ jbr t := le_trans hjbrq hjbr1
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmul (mul_nonneg hKfnn hSq)) hRnn
  have hstep1 : B1 * Nonlinear.Sq d
      = K * (9 : ℝ) ^ (P.sigma + 1) * (Kf * Nonlinear.Sq d * jbr t * R) := by
    rw [hB1def]; ring
  have hfinal : K * (9 : ℝ) ^ (P.sigma + 1) * (Kf * Nonlinear.Sq d * jbr t * R)
        + K * (9 / 8 : ℝ) ^ (P.sigma + 1) * (Kf * Nonlinear.Sq d * jbr t * R)
      = K * shearPieceConst P * Kf * Nonlinear.Sq d * jbr t * R := by
    rw [shearPieceConst]; ring
  linarith [hstep1, hstep2, hfinal]

/-! ## Item B5 — `eq:P08-T0` in `ℝ` -/

/-- **`eq:P08-T0` descended to `ℝ`.**

    |Re ⟪𝖡x , 𝖡(Ê ⋆_t μ·y)⟫| ≤ K·P_reg·L_W·S_q·⟨t⟩·𝖱(t)·‖𝖡x‖·‖𝖡y‖ ,

with both norms the real `gevreyNormB` and `𝖱 = Limit.traceRof` at the density field `b`.
`ENNReal.toReal_mono` under the finiteness of the right-hand side, plus
`Limit.ennMixedL2_gevreyMul_sq` to recognize each mixed norm as `√(weightedCoeffSq …).toReal`.

`hfinx`/`hfiny` are finiteness side conditions of the class `run_acceleration.md` §3.4
prescribes: `gevreyNormB` is a `Real.sqrt` of a `toReal` and collapses to `0` on the infinite
branch, so the inequality would be *false*, not vacuous, without them.

Faithfulness: exact relative to `ofReal_abs_re_shearMul_pairing_le`. -/
theorem abs_re_shearMul_pairing_le (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (t : ℝ) (b : MixedCoeffField d d) {K : ℝ} (hK : 0 ≤ K)
    (μ : LatticeVec d → EuclideanSpace ℝ (Fin d) → Fin d → ℂ)
    (hμ : ∀ k η j, ‖μ k η j‖ ≤ K) (x y : MixedCoeffField d d)
    (hρ : Summable fun l : {l : LatticeVec d // l ≠ 0} => densityWeighted P b t l.1 ^ 2)
    (hmx : ∀ k : LatticeVec d,
      AEStronglyMeasurable (x k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hmy : ∀ k : LatticeVec d,
      AEStronglyMeasurable (y k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (habs : Summable fun k : LatticeVec d =>
      ‖∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (gevreyMul P t (P.sigma + 1) x k η)
          * gevreyMul P t (P.sigma + 1)
              (shearMulCoeff t (bareFieldCoeff W b t) μ y) k η‖)
    (hfinx : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry x) ≠ ⊤)
    (hfiny : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry y) ≠ ⊤) :
    |(coeffPairing (gevreyMul P t (P.sigma + 1) x)
          (gevreyMul P t (P.sigma + 1)
            (shearMulCoeff t (bareFieldCoeff W b t) μ y))).re|
      ≤ K * shearPieceConst P * latticeFieldConst d C_W gamma * Nonlinear.Sq d * jbr t
          * traceRof P (fun _ => b) t
          * gevreyNormB P t (mixedCoeffUncurry x) * gevreyNormB P t (mixedCoeffUncurry y) := by
  classical
  have hbase := ofReal_abs_re_shearMul_pairing_le P hCW hgam W hW t b hK μ hμ x y hρ hmx hmy habs
  -- both mixed norms are finite
  have hnex : ennMixedL2 (fun k η => ‖gevreyMul P t (P.sigma + 1) x k η‖ₑ) ≠ ⊤ := by
    intro h
    apply hfinx
    rw [← ennMixedL2_gevreyMul_sq, h]
    simp
  have hney : ennMixedL2 (fun k η => ‖gevreyMul P t (P.sigma + 1) y k η‖ₑ) ≠ ⊤ := by
    intro h
    apply hfiny
    rw [← ennMixedL2_gevreyMul_sq, h]
    simp
  set C : ℝ := K * shearPieceConst P * latticeFieldConst d C_W gamma * Nonlinear.Sq d * jbr t
    * punctStreamNormA P.sigma (lam P t) P.s t (bareTrace b t) with hCdef
  have hCnn : (0 : ℝ) ≤ C := by
    rw [hCdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK
      (shearPieceConst_nonneg P)) (latticeFieldConst_nonneg d hCW))
      (Nonlinear.Sq_pos d).le) (jbr_pos t).le) (punctStreamNormA_nonneg _ _ _ _ _)
  have hRHSne : ENNReal.ofReal C
      * (ennMixedL2 (fun k η => ‖gevreyMul P t (P.sigma + 1) x k η‖ₑ)
          * ennMixedL2 (fun k η => ‖gevreyMul P t (P.sigma + 1) y k η‖ₑ)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hnex hney)
  have htoReal := ENNReal.toReal_mono hRHSne hbase
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hCnn] at htoReal
  -- recognize the two mixed norms as `gevreyNormB`
  have hnorm : ∀ w : MixedCoeffField d d,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry w) ≠ ⊤ →
      (ennMixedL2 (fun k η => ‖gevreyMul P t (P.sigma + 1) w k η‖ₑ)).toReal
        = gevreyNormB P t (mixedCoeffUncurry w) := by
    intro w _
    have hsq : (ennMixedL2 (fun k η => ‖gevreyMul P t (P.sigma + 1) w k η‖ₑ)).toReal ^ 2
        = (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
            (mixedCoeffUncurry w)).toReal := by
      rw [← ennMixedL2_gevreyMul_sq]
      exact (ENNReal.toReal_pow _ 2).symm
    rw [gevreyNormB_def, ← hsq, Real.sqrt_sq ENNReal.toReal_nonneg]
  rw [hnorm x hfinx, hnorm y hfiny] at htoReal
  have hRw : traceRof P (fun _ => b) t
      = punctStreamNormA P.sigma (lam P t) P.s t (bareTrace b t) := rfl
  rw [hRw, ← hCdef]
  linarith [htoReal]

/-! ## Item B6 — the bridge to `Limit.shearDot` -/

/-- **The streaming symbol may be read at the outer frequency.**

    shearMulCoeff t E (fun k η j => 𝒟ₜ-symbol) g = shearDot t E (fun j k' η' => 𝒟ₜ-symbol·g) ,

because `Nonlinear.dtSymbol` is `ℓ`-independent (`Nonlinear.dtSymbol_shift`). This is the bridge
that lets P21's `Limit.re_inner_symbolB_shear_eq_re_inner_comm` (Bβ5) — stated at a `shearDot` — be
quoted against a `shearMulCoeff`, and it is why item B1's outer-frequency convention costs nothing.

Faithfulness: exact (helper; no source label). -/
theorem shearMulCoeff_dtSymbol_eq_shearDot_dtMul (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (g : MixedCoeffField d d) :
    shearMulCoeff t E (fun k η j => Nonlinear.dtSymbol t k η j) g
      = shearDot t E (fun j k' η' => Nonlinear.dtSymbol t k' η' j * g k' η') := by
  funext k η
  rw [shearMulCoeff_apply, shearDot_apply]
  refine tsum_congr fun l => Finset.sum_congr rfl fun j _ => ?_
  rw [← Nonlinear.dtSymbol_shift t k l η j]
  ring

end

end Limit

end LandauDamping
