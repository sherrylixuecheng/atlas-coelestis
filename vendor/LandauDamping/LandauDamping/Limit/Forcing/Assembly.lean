import LandauDamping.Limit.Forcing.Pairing
import LandauDamping.Gevrey.Dissipation

/-!
# P21 Part B, branch (β) — `eq:P08-main` on the coefficient carrier

This module assembles the three-piece pointwise majorant of `Limit/Forcing/Region.lean`, the two
lattice sums of `Limit/Forcing/Lattice.lean` and the `[0,∞]` pairing layer of
`Limit/Forcing/Pairing.lean` into the packet's central estimate, `eq:P08-main` read at the Gevrey
symbol on the coefficient carrier.

## What is being bounded

The nonlinear pairing of `eq:P08-main` is, after the exact cancellation `lem:P08-drift`(ii)
(`Limit.re_inner_symbolB_shear_eq_re_inner_comm`), the pairing of `𝖡 v^α f` against the
**commutator** `Ĉ_B[v^α f]`. `Limit.commPairingSum` is that quantity summed over the truncated
moment range, and `Limit.sum_comm_pairing_symbolB_le` bounds it by the `𝖰`/`𝖣` split of
`eq:P08-main`:

    ∑_{|α| ≤ ⌊m⌋₊} |Re ⟪𝖡 v^α f , Ĉ_B[v^α f]⟫|
      ≤ C_♯·⟨t⟩²·𝖱(t)·𝖰(t) + C_♭·λ(t)·⟨t⟩^{2−κ}·𝖱(t)·𝖣(t) ,   κ = σ − ⌊d/2⌋ − 1 .

## The three destinations, once more

Cauchy–Schwarz is applied **three times, against two different left factors**, which is why the
absolute pairing of `Limit.ofReal_abs_re_coeffPairing_le` is needed rather than the landed
`Limit.abs_re_coeffPairing_le`:

| piece | lattice engine | left factor | lands in |
|---|---|---|---|
| Region II, `1` summand | `ℓ¹`, `latticeFactorL1_le` | `𝖡 v^α f` | `C_♯⟨t⟩²𝖱𝖰` |
| Region II, `λ⟨Y⟩^s` | `ℓ¹`, `latticeFactorL1_le` | `⟨∇⟩^{s/2}𝖡 v^α f` | `C_♭λ⟨t⟩^{2−κ}𝖱𝖣` |
| Region I | `ℓ²`, `latticeFactorL2_le` + `l1L2Norm_gevreyMul_one_le` | `𝖡 v^α f` | `C_♯⟨t⟩²𝖱𝖰` |

The middle row is the only one that decays in `t`, and it is the only one that has to: `κ ≥ 4`
(`Limit.four_le_kappa`) is what `GlobalData09.hkap` demands and what makes P08's absorption (D)
available to P22.

## The density is `eq:P09-Rfun`'s own — GATE P22-A and GATE P22-B

`𝖱 = Limit.traceRof` is the `𝖠`-weighted density norm at Sobolev order `σ`, on the punctured
lattice `ℤ^d_*`, of an **independent** density field `b`. All three departures are repairs of P21's
landed convention, and each is what a `GlobalData09` field needs: the order so that `hI1`/`hI2` can
compare `𝖱` with `Rho_eps`; the puncturing so that the index sets agree; and the free `b` so that
the whole chain can be instantiated at the **regularized** field the constructed solution's own
equation produces. The price, paid once and here, is that `Limit.sum_comm_pairing_symbolB_le`'s
time decay drops from `⟨t⟩^{2−(σ+1−q)}` to `⟨t⟩^{2−(σ−q)}` — one power less
(`DEC-P22-density-order`, `DEC-P22-regularized-density`, `DEC-P21-zero-mode`).

## `GlobalData09.forcingPre`, discharged

`Limit.forcingG` is the source's `G(t) = |Λ(t)| + |𝒩(t)|` with both terms spelled as coefficient
pairings, and `Limit.forcingPre_of_solution` is **`GlobalData09.forcingPre` proved, not assumed**,
at the family the P20 graded barrier packet constructs: P07's landed background estimate
(`abs_inner_background_le_gevreyNormB`) supplies `|Λ|` and `Limit.sum_comm_pairing_symbolB_le`
supplies `|𝒩|`. P07's density norm is already at Sobolev order `σ`, so no lifting step is needed
any more; what remains is to feed P07 the *punctured* density, which is free because its `ha` slot
sees the density only through `CylinderFourier.fieldSymbol`, whose zero mode vanishes.

## Interval and regime

`0 ≤ t` (used by `lem:P08-Zlower`'s refund only through `jbr`, and by P07's own hypothesis), every
`d`, every `P : LDParameters d` with `d < 2⌊P.m⌋₊`, every potential with `ass:P08-W`'s decay at
`γ_W ≥ 1`, the truncated moment range `multiIndexLeDeg d ⌊P.m⌋₊`, the punctured lattice `ℤ^d_*` on
the density side and the full lattice `ℤ^d` on the datum side.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, `thm:P08-main` (`eq:P08-main`);
`IntakeTex/P09_energy_bootstrap_improvement_pedantic.tex`, `eq:P09-pairings` and
`eq:P09-pointwise`.
-/

namespace LandauDamping

namespace Limit

open Background CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The two constants and the decay exponent -/

/-- **`κ = σ − q`**, the surplus of `rem:P08-two-t` at the source's own density order.
`Limit.four_le_kappa` shows `κ ≥ 4`, which is `GlobalData09.hkap` (`rem:P09-kappa`).

**This is `rem:P08-two-t`'s own `κ = σ − q` (GATE P22-A branch (A-i)).** P21 landed `σ + 1 − q`,
one power larger, because it measured the density with the `𝖡` weight rather than `eq:P09-Rfun`'s
own `𝖠`; the repair costs exactly one power of `⟨t⟩` in
`Limit.sum_comm_pairing_symbolB_le`'s decay. `DEC-P22-density-order`. -/
def kapOf (P : LDParameters d) : ℝ := P.sigma - ((Nonlinear.qOrder d : ℕ) : ℝ)

/-- **`C_♯` on the coefficient carrier.** `2√2·K(P)·d·C_W·2^{γ/2}·S_q`: the majorant constant
`K(P)` of `Limit.commPieceConst`, the field-to-density constant `Limit.latticeFieldConst`, the
lattice constant `S_q` of `eq:P08-q`, and `2√2` for `(1+|t|) ≤ √2⟨t⟩` together with the two
`⟨t⟩²`-summands (Region I and Region II's energy half).

⚠ **This is not `eq:P08-Csharp`.** The source's constant is
`N_m²Γ_m²(M₁ + PΩ_m)`, built from the velocity-moment expansion of `lem:P08-vSeps-norm` and the
`S_ε`-mismatch terms, neither of which exists on this carrier. See the module page's
`alignment:` row. -/
def Csharp' (P : LDParameters d) (C_W gamma : ℝ) : ℝ :=
  2 * Real.sqrt 2 * commPieceConst P * latticeFieldConst d C_W gamma * Nonlinear.Sq d

/-- **`C_♭` on the coefficient carrier**, the same product without the doubling: only Region II's
`λ(t)⟨Y⟩^s` summand reaches the dissipation term. Same provenance caveat as `Csharp'`. -/
def Cflat' (P : LDParameters d) (C_W gamma : ℝ) : ℝ :=
  Real.sqrt 2 * commPieceConst P * latticeFieldConst d C_W gamma * Nonlinear.Sq d

theorem Csharp'_nonneg (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W) :
    0 ≤ Csharp' P C_W gamma := by
  have h1 := commPieceConst_nonneg P
  have h2 := latticeFieldConst_nonneg d (gamma := gamma) hCW
  have h3 := (Nonlinear.Sq_pos d).le
  rw [Csharp']
  positivity

theorem Cflat'_nonneg (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W) :
    0 ≤ Cflat' P C_W gamma := by
  have h1 := commPieceConst_nonneg P
  have h2 := latticeFieldConst_nonneg d (gamma := gamma) hCW
  have h3 := (Nonlinear.Sq_pos d).le
  rw [Cflat']
  positivity

/-! ## Measurability of the weighted data

`aestronglyMeasurable_gevreyMul` and `aemeasurable_enorm_gevreyMul` were stated here at the P21
Part B landing and **moved to `Limit/Forcing/Pairing.lean`** at the P22 moment-cancellation Layer A
landing, names and statements unchanged: they are facts about `gevreyMul`, not about
`eq:P08-main`, and
`Limit/Forcing/MomentNorm.lean` consumes them without needing this module. They are still in scope
here through the import. -/

/-! ## The pairing, per multi-index -/

/-- **`eq:P08-main` at a single velocity moment, in `[0,∞]`.**

    ofReal |Re ⟪𝖡ŵ , Ĉ_B[ŵ]⟫|
      ≤ ofReal(C_♯⟨t⟩²𝖱) · 𝓜(𝖡ŵ) + ofReal(C_♭λ(t)⟨t⟩^{2−κ}𝖱) · 𝓜(⟨∇⟩^{s/2}𝖡ŵ) ,

with `𝓜` the weighted coefficient square `weightedCoeffSq` (i.e. the *square* of the mixed norm)
and `𝖱 = ‖𝖠ρ̂(t)‖_{ℓ²_{k≠0}}` the Gevrey-weighted density norm at `eq:P09-Rfun`'s own order `σ`,
on the punctured lattice, of an independent density field `b`.

This is the whole of the estimate; `Limit.sum_comm_pairing_symbolB_le` only sums it over the
truncated moment range and descends to `ℝ`. Stated in `[0,∞]` on purpose: the three Cauchy–Schwarz
applications and the two convolution bounds are all total there, and the single real-valued
hypothesis is `habs`.

Regime: every real `t` (the `⟨t⟩`-powers are `jbr`, which is even), every `d`, every `P`, every
potential with `ass:P08-W` at `γ_W ≥ 1`, every density datum `b` whose weighted mode family is
square-summable and every moment `w` with measurable fibres. Faithfulness: exact relative to
`Limit.norm_commCoeff_symbolB_term_le_three`; the constants are this packet's. -/
theorem ofReal_abs_re_comm_pairing_le (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (t : ℝ) (b w : MixedCoeffField d d)
    (hρ : Summable fun l : {l : LatticeVec d // l ≠ 0} => densityWeighted P b t l.1 ^ 2)
    (hmw : ∀ k : LatticeVec d,
      AEStronglyMeasurable (w k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (habs : Summable fun k : LatticeVec d =>
      ‖∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (gevreyMul P t (P.sigma + 1) w k η)
          * commCoeffW (symbolB P t) t (bareFieldCoeff W b t) w k η‖) :
    ENNReal.ofReal |(coeffPairing (gevreyMul P t (P.sigma + 1) w)
          (commCoeffW (symbolB P t) t (bareFieldCoeff W b t) w)).re|
      ≤ ENNReal.ofReal (Csharp' P C_W gamma * jbr t ^ (2 : ℝ)
            * punctStreamNormA P.sigma (lam P t) P.s t (bareTrace b t))
          * weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
              (mixedCoeffUncurry w)
        + ENNReal.ofReal (Cflat' P C_W gamma * lam P t * jbr t ^ (2 - kapOf P)
            * punctStreamNormA P.sigma (lam P t) P.s t (bareTrace b t))
          * weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1 + P.s / 2) (lam P t) P.s)
              (mixedCoeffUncurry w) := by
  classical
  set Efld : LatticeVec d → Fin d → ℂ := bareFieldCoeff W b t with hEfld
  set Psi : MixedCoeffField d d := gevreyMul P t (P.sigma + 1) w with hPsi
  set Psih : MixedCoeffField d d := gevreyMul P t (P.sigma + 1 + P.s / 2) w with hPsih
  set Gm : MixedCoeffField d d := gevreyMul P t 1 w with hGm
  set Cm : MixedCoeffField d d := commCoeffW (symbolB P t) t Efld w with hCm
  set K : ℝ := commPieceConst P with hKdef
  set Kf : ℝ := latticeFieldConst d C_W gamma with hKfdef
  set R : ℝ := punctStreamNormA P.sigma (lam P t) P.s t (bareTrace b t) with hRdef
  set H1 : LatticeVec d → ℝ := fun l => K * (1 + |t|) * latticeFactor P W b t 1 l with hH1def
  set H2 : LatticeVec d → ℝ :=
    fun l => K * (1 + |t|) * lam P t * latticeFactor P W b t 1 l with hH2def
  set H3 : LatticeVec d → ℝ :=
    fun l => K * (1 + |t|) * latticeFactor P W b t (P.sigma + 1) l with hH3def
  -- elementary positivity
  have hKnn : (0 : ℝ) ≤ K := commPieceConst_nonneg P
  have hKfnn : (0 : ℝ) ≤ Kf := latticeFieldConst_nonneg d hCW
  have hSq : (0 : ℝ) ≤ Nonlinear.Sq d := (Nonlinear.Sq_pos d).le
  have ht0 : (0 : ℝ) ≤ 1 + |t| := by positivity
  have hlam : (0 : ℝ) ≤ lam P t := (lam_pos P t).le
  have hRnn : (0 : ℝ) ≤ R := punctStreamNormA_nonneg _ _ _ _ _
  have hjbr1 : (1 : ℝ) ≤ jbr t := one_le_jbr t
  have hH1nn : ∀ l : LatticeVec d, 0 ≤ H1 l := fun l =>
    mul_nonneg (mul_nonneg hKnn ht0) (latticeFactor_nonneg P W b t 1 l)
  have hH2nn : ∀ l : LatticeVec d, 0 ≤ H2 l := fun l =>
    mul_nonneg (mul_nonneg (mul_nonneg hKnn ht0) hlam) (latticeFactor_nonneg P W b t 1 l)
  have hH3nn : ∀ l : LatticeVec d, 0 ≤ H3 l := fun l =>
    mul_nonneg (mul_nonneg hKnn ht0) (latticeFactor_nonneg P W b t (P.sigma + 1) l)
  -- measurability of the three weighted data
  have hmPsi : ∀ k : LatticeVec d,
      AEStronglyMeasurable (Psi k) (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun k =>
    aestronglyMeasurable_gevreyMul P t (P.sigma + 1) w k (hmw k)
  have hmPsih : ∀ k : LatticeVec d,
      AEStronglyMeasurable (Psih k) (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun k =>
    aestronglyMeasurable_gevreyMul P t (P.sigma + 1 + P.s / 2) w k (hmw k)
  have hmGm : ∀ k : LatticeVec d,
      AEStronglyMeasurable (Gm k) (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun k =>
    aestronglyMeasurable_gevreyMul P t 1 w k (hmw k)
  have hePsiAux : ∀ k : LatticeVec d,
      AEMeasurable (fun η : EuclideanSpace ℝ (Fin d) => ‖Psi k η‖ₑ)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun k => (hmPsi k).enorm
  have hePsihAux : ∀ k : LatticeVec d,
      AEMeasurable (fun η : EuclideanSpace ℝ (Fin d) => ‖Psih k η‖ₑ)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun k => (hmPsih k).enorm
  -- the shifted fibres, needed for the `tsum` majorants to be measurable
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
        ENNReal.ofReal (H1 l) * ‖Psi (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun k =>
    AEMeasurable.tsum fun l => (hshift Psi hmPsi k l).const_mul _
  have hM2meas : ∀ k : LatticeVec d, AEMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => ∑' l : LatticeVec d,
        ENNReal.ofReal (H2 l) * ‖Psih (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun k =>
    AEMeasurable.tsum fun l => (hshift Psih hmPsih k l).const_mul _
  have hM3meas : ∀ k : LatticeVec d, AEMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => ∑' l : LatticeVec d,
        ENNReal.ofReal (H3 l) * ‖Gm (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun k =>
    AEMeasurable.tsum fun l => (hshift Gm hmGm k l).const_mul _
  -- Step 1: the pointwise majorant of the commutator
  have hmaj : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖Cm k η‖ₑ
        ≤ (∑' l : LatticeVec d,
              ENNReal.ofReal (H1 l) * ‖Psi (k - l) (η - t • latticeToEuclidean l)‖ₑ)
          + ENNReal.ofReal (mixedBracket k η ^ (P.s / 2))
            * (∑' l : LatticeVec d,
                ENNReal.ofReal (H2 l) * ‖Psih (k - l) (η - t • latticeToEuclidean l)‖ₑ)
          + ∑' l : LatticeVec d,
              ENNReal.ofReal (H3 l) * ‖Gm (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
    intro k η
    have hbk : (0 : ℝ) ≤ mixedBracket k η ^ (P.s / 2) :=
      Real.rpow_nonneg (mixedBracket_nonneg k η) _
    have hterm : ∀ l : LatticeVec d,
        ‖∑ j : Fin d, Efld l j * Nonlinear.dtSymbol t k η j
            * ((symbolB P t k η
                - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l)‖ₑ
          ≤ ENNReal.ofReal (H1 l) * ‖Psi (k - l) (η - t • latticeToEuclidean l)‖ₑ
            + ENNReal.ofReal (mixedBracket k η ^ (P.s / 2))
              * (ENNReal.ofReal (H2 l) * ‖Psih (k - l) (η - t • latticeToEuclidean l)‖ₑ)
            + ENNReal.ofReal (H3 l) * ‖Gm (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
      intro l
      have hreal := norm_commCoeff_symbolB_term_le_three P t Efld w k l η
      have hrw : commPieceConst P * (1 + |t|)
              * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                  * ∑ j : Fin d, ‖Efld l j‖)
              * ‖gevreyMul P t (P.sigma + 1) w (k - l) (η - t • latticeToEuclidean l)‖
            + commPieceConst P * (1 + |t|) * lam P t
              * (sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l)
                  * ∑ j : Fin d, ‖Efld l j‖)
              * (mixedBracket k η ^ (P.s / 2)
                  * ‖gevreyMul P t (P.sigma + 1 + P.s / 2) w
                      (k - l) (η - t • latticeToEuclidean l)‖)
            + commPieceConst P * (1 + |t|)
              * (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s l (t • latticeToEuclidean l)
                  * ∑ j : Fin d, ‖Efld l j‖)
              * ‖gevreyMul P t 1 w (k - l) (η - t • latticeToEuclidean l)‖
          = H1 l * ‖Psi (k - l) (η - t • latticeToEuclidean l)‖
            + mixedBracket k η ^ (P.s / 2)
              * (H2 l * ‖Psih (k - l) (η - t • latticeToEuclidean l)‖)
            + H3 l * ‖Gm (k - l) (η - t • latticeToEuclidean l)‖ := by
        simp only [hH1def, hH2def, hH3def, hKdef, hPsi, hPsih, hGm, latticeFactor, hEfld]
        ring
      rw [hrw] at hreal
      calc ‖∑ j : Fin d, Efld l j * Nonlinear.dtSymbol t k η j
              * ((symbolB P t k η
                  - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
              * w (k - l) (η - t • latticeToEuclidean l)‖ₑ
          ≤ ENNReal.ofReal (H1 l * ‖Psi (k - l) (η - t • latticeToEuclidean l)‖
              + mixedBracket k η ^ (P.s / 2)
                * (H2 l * ‖Psih (k - l) (η - t • latticeToEuclidean l)‖)
              + H3 l * ‖Gm (k - l) (η - t • latticeToEuclidean l)‖) := by
            rw [← ofReal_norm_eq_enorm]
            exact ENNReal.ofReal_le_ofReal hreal
        _ = _ := by
            have hmid : (0 : ℝ) ≤ mixedBracket k η ^ (P.s / 2)
                * (H2 l * ‖Psih (k - l) (η - t • latticeToEuclidean l)‖) :=
              mul_nonneg hbk (mul_nonneg (hH2nn l) (norm_nonneg _))
            rw [ENNReal.ofReal_add
                (add_nonneg (mul_nonneg (hH1nn l) (norm_nonneg _)) hmid)
                (mul_nonneg (hH3nn l) (norm_nonneg _)),
              ENNReal.ofReal_add (mul_nonneg (hH1nn l) (norm_nonneg _)) hmid,
              ENNReal.ofReal_mul (hH1nn l), ENNReal.ofReal_mul hbk,
              ENNReal.ofReal_mul (hH2nn l), ENNReal.ofReal_mul (hH3nn l),
              ofReal_norm_eq_enorm, ofReal_norm_eq_enorm, ofReal_norm_eq_enorm]
    have hstep : ‖Cm k η‖ₑ
        ≤ ∑' l : LatticeVec d, ‖∑ j : Fin d, Efld l j * Nonlinear.dtSymbol t k η j
            * ((symbolB P t k η
                - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
      rw [hCm, commCoeffW_apply]
      exact enorm_tsum_le_tsum_enorm
    refine le_trans hstep (le_trans (ENNReal.tsum_le_tsum hterm) (le_of_eq ?_))
    rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left]
  -- Step 2: split the absolute pairing into its three integrals
  have hsplit : ∀ k : LatticeVec d,
      (∫⁻ η : EuclideanSpace ℝ (Fin d), ‖Psi k η‖ₑ * ‖Cm k η‖ₑ)
        ≤ (∫⁻ η : EuclideanSpace ℝ (Fin d), ‖Psi k η‖ₑ
              * ∑' l : LatticeVec d,
                  ENNReal.ofReal (H1 l) * ‖Psi (k - l) (η - t • latticeToEuclidean l)‖ₑ)
          + (∫⁻ η : EuclideanSpace ℝ (Fin d), ‖Psih k η‖ₑ
              * ∑' l : LatticeVec d,
                  ENNReal.ofReal (H2 l) * ‖Psih (k - l) (η - t • latticeToEuclidean l)‖ₑ)
          + ∫⁻ η : EuclideanSpace ℝ (Fin d), ‖Psi k η‖ₑ
              * ∑' l : LatticeVec d,
                  ENNReal.ofReal (H3 l) * ‖Gm (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
    intro k
    have hpt : ∀ η : EuclideanSpace ℝ (Fin d),
        ‖Psi k η‖ₑ * ‖Cm k η‖ₑ
          ≤ ‖Psi k η‖ₑ * (∑' l : LatticeVec d,
                ENNReal.ofReal (H1 l) * ‖Psi (k - l) (η - t • latticeToEuclidean l)‖ₑ)
            + ‖Psih k η‖ₑ * (∑' l : LatticeVec d,
                ENNReal.ofReal (H2 l) * ‖Psih (k - l) (η - t • latticeToEuclidean l)‖ₑ)
            + ‖Psi k η‖ₑ * ∑' l : LatticeVec d,
                ENNReal.ofReal (H3 l) * ‖Gm (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
      intro η
      have hhalf : ‖Psi k η‖ₑ * ENNReal.ofReal (mixedBracket k η ^ (P.s / 2))
          = ‖Psih k η‖ₑ := by
        rw [hPsi, hPsih, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm,
          ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm (‖gevreyMul P t (P.sigma + 1) w k η‖),
          mixedBracket_rpow_mul_norm_gevreyMul]
      calc ‖Psi k η‖ₑ * ‖Cm k η‖ₑ
          ≤ ‖Psi k η‖ₑ * ((∑' l : LatticeVec d,
                ENNReal.ofReal (H1 l) * ‖Psi (k - l) (η - t • latticeToEuclidean l)‖ₑ)
              + ENNReal.ofReal (mixedBracket k η ^ (P.s / 2))
                * (∑' l : LatticeVec d,
                    ENNReal.ofReal (H2 l) * ‖Psih (k - l) (η - t • latticeToEuclidean l)‖ₑ)
              + ∑' l : LatticeVec d,
                  ENNReal.ofReal (H3 l) * ‖Gm (k - l) (η - t • latticeToEuclidean l)‖ₑ) :=
            mul_le_mul' le_rfl (hmaj k η)
        _ = _ := by rw [mul_add, mul_add, ← mul_assoc, hhalf]
    refine le_trans (lintegral_mono hpt) (le_of_eq ?_)
    have hM1 := (hePsiAux k).fun_mul (hM1meas k)
    have hM2 := (hePsihAux k).fun_mul (hM2meas k)
    rw [lintegral_add_left' (hM1.fun_add hM2), lintegral_add_left' hM1]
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
  have htsqrt : (1 : ℝ) + |t| ≤ Real.sqrt 2 * jbr t := by
    have hL : (0 : ℝ) ≤ 1 + |t| := ht0
    have hR2 : (0 : ℝ) ≤ Real.sqrt 2 * jbr t :=
      mul_nonneg (Real.sqrt_nonneg 2) (jbr_pos t).le
    have hsq : (1 + |t|) ^ 2 ≤ (Real.sqrt 2 * jbr t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), jbr_real,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
      nlinarith [sq_nonneg (1 - |t|), sq_abs t]
    nlinarith [hL, hR2, hsq]
  set B1 : ℝ := K * (1 + |t|) * (Kf * Nonlinear.Sq d * jbr t ^ (qr - P.sigma + 1) * R) with hB1def
  set B2 : ℝ :=
    K * (1 + |t|) * lam P t * (Kf * Nonlinear.Sq d * jbr t ^ (qr - P.sigma + 1) * R) with hB2def
  set B3 : ℝ := K * (1 + |t|) * (Kf * jbr t * R) with hB3def
  have hA1 : (∑' l : LatticeVec d, ENNReal.ofReal (H1 l)) ≤ ENNReal.ofReal B1 := by
    have hsum : Summable H1 := by
      simpa only [hH1def] using hsumL1.mul_left (K * (1 + |t|))
    rw [← ENNReal.ofReal_tsum_of_nonneg hH1nn hsum]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : (∑' l : LatticeVec d, H1 l)
        = K * (1 + |t|) * ∑' l : LatticeVec d, latticeFactor P W b t 1 l := by
      simp only [hH1def]
      exact tsum_mul_left
    rw [heq, hB1def]
    exact mul_le_mul_of_nonneg_left hleL1 (mul_nonneg hKnn ht0)
  have hA2 : (∑' l : LatticeVec d, ENNReal.ofReal (H2 l)) ≤ ENNReal.ofReal B2 := by
    have hsum : Summable H2 := by
      simpa only [hH2def] using hsumL1.mul_left (K * (1 + |t|) * lam P t)
    rw [← ENNReal.ofReal_tsum_of_nonneg hH2nn hsum]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : (∑' l : LatticeVec d, H2 l)
        = K * (1 + |t|) * lam P t * ∑' l : LatticeVec d, latticeFactor P W b t 1 l := by
      simp only [hH2def]
      exact tsum_mul_left
    rw [heq, hB2def]
    exact mul_le_mul_of_nonneg_left hleL1 (mul_nonneg (mul_nonneg hKnn ht0) hlam)
  have hH3sq : Summable fun l : LatticeVec d => H3 l ^ 2 := by
    have hpt3 : ∀ l : LatticeVec d,
        H3 l ^ 2 = (K * (1 + |t|)) ^ 2 * latticeFactor P W b t (P.sigma + 1) l ^ 2 := by
      intro l
      simp only [hH3def]
      ring
    simpa only [hpt3] using hsumL2.mul_left ((K * (1 + |t|)) ^ 2)
  have hA3 : Real.sqrt (∑' l : LatticeVec d, H3 l ^ 2) ≤ B3 := by
    have hEq : (∑' l : LatticeVec d, H3 l ^ 2)
        = (K * (1 + |t|)) ^ 2 * ∑' l : LatticeVec d,
            latticeFactor P W b t (P.sigma + 1) l ^ 2 := by
      rw [← tsum_mul_left]
      refine tsum_congr fun l => ?_
      simp only [hH3def]
      ring
    rw [hEq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hKnn ht0), hB3def]
    exact mul_le_mul_of_nonneg_left hleL2 (mul_nonneg hKnn ht0)
  -- Step 4: the three Cauchy–Schwarz applications
  have hCS1 : (∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d), ‖Psi k η‖ₑ
        * ∑' l : LatticeVec d,
            ENNReal.ofReal (H1 l) * ‖Psi (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      ≤ ennMixedL2 (fun k η => ‖Psi k η‖ₑ)
        * (ENNReal.ofReal B1 * ennMixedL2 (fun k η => ‖Psi k η‖ₑ)) := by
    refine le_trans (tsum_lintegral_mul_le_ennMixedL2_mul _ _ hePsiAux hM1meas) ?_
    refine mul_le_mul' le_rfl (le_trans (Nonlinear.ennMixedL2_enorm_shearConv_le t
      (fun l => ENNReal.ofReal (H1 l)) Psi hmPsi) ?_)
    exact mul_le_mul' hA1 le_rfl
  have hCS2 : (∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d), ‖Psih k η‖ₑ
        * ∑' l : LatticeVec d,
            ENNReal.ofReal (H2 l) * ‖Psih (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      ≤ ennMixedL2 (fun k η => ‖Psih k η‖ₑ)
        * (ENNReal.ofReal B2 * ennMixedL2 (fun k η => ‖Psih k η‖ₑ)) := by
    refine le_trans (tsum_lintegral_mul_le_ennMixedL2_mul _ _ hePsihAux hM2meas) ?_
    refine mul_le_mul' le_rfl (le_trans (Nonlinear.ennMixedL2_enorm_shearConv_le t
      (fun l => ENNReal.ofReal (H2 l)) Psih hmPsih) ?_)
    exact mul_le_mul' hA2 le_rfl
  have hCS3 : (∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d), ‖Psi k η‖ₑ
        * ∑' l : LatticeVec d,
            ENNReal.ofReal (H3 l) * ‖Gm (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      ≤ ennMixedL2 (fun k η => ‖Psi k η‖ₑ)
        * (ENNReal.ofReal B3
            * (ENNReal.ofReal (Nonlinear.Sq d) * ennMixedL2 (fun k η => ‖Psi k η‖ₑ))) := by
    refine le_trans (tsum_lintegral_mul_le_ennMixedL2_mul _ _ hePsiAux hM3meas) ?_
    refine mul_le_mul' le_rfl ?_
    refine le_trans (ennMixedL2_shearConv_l2_le t H3 hH3nn hH3sq Gm hmGm) ?_
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hA3) (l1L2Norm_gevreyMul_one_le P t w hmw)
  -- Step 5: assemble the three pieces
  have hpairbd : ENNReal.ofReal |(coeffPairing Psi Cm).re|
      ≤ ennMixedL2 (fun k η => ‖Psi k η‖ₑ)
          * (ENNReal.ofReal B1 * ennMixedL2 (fun k η => ‖Psi k η‖ₑ))
        + ennMixedL2 (fun k η => ‖Psih k η‖ₑ)
          * (ENNReal.ofReal B2 * ennMixedL2 (fun k η => ‖Psih k η‖ₑ))
        + ennMixedL2 (fun k η => ‖Psi k η‖ₑ)
          * (ENNReal.ofReal B3
              * (ENNReal.ofReal (Nonlinear.Sq d) * ennMixedL2 (fun k η => ‖Psi k η‖ₑ))) := by
    refine le_trans (ofReal_abs_re_coeffPairing_le Psi Cm habs) ?_
    refine le_trans (ENNReal.tsum_le_tsum hsplit) ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_add]
    exact add_le_add (add_le_add hCS1 hCS2) hCS3
  -- Step 6: the squares are the weighted coefficient functionals
  have hsq1 := ennMixedL2_gevreyMul_sq P t (P.sigma + 1) w
  have hsq2 := ennMixedL2_gevreyMul_sq P t (P.sigma + 1 + P.s / 2) w
  have hrw : ennMixedL2 (fun k η => ‖Psi k η‖ₑ)
          * (ENNReal.ofReal B1 * ennMixedL2 (fun k η => ‖Psi k η‖ₑ))
        + ennMixedL2 (fun k η => ‖Psih k η‖ₑ)
          * (ENNReal.ofReal B2 * ennMixedL2 (fun k η => ‖Psih k η‖ₑ))
        + ennMixedL2 (fun k η => ‖Psi k η‖ₑ)
          * (ENNReal.ofReal B3
              * (ENNReal.ofReal (Nonlinear.Sq d) * ennMixedL2 (fun k η => ‖Psi k η‖ₑ)))
      = (ENNReal.ofReal B1 + ENNReal.ofReal B3 * ENNReal.ofReal (Nonlinear.Sq d))
          * weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
              (mixedCoeffUncurry w)
        + ENNReal.ofReal B2
          * weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1 + P.s / 2) (lam P t) P.s)
              (mixedCoeffUncurry w) := by
    rw [← hsq1, ← hsq2, hPsi, hPsih]
    ring
  rw [hrw] at hpairbd
  refine le_trans hpairbd (add_le_add (mul_le_mul' ?_ le_rfl) (mul_le_mul' ?_ le_rfl))
  · -- the energy constant
    have hB1nn : (0 : ℝ) ≤ B1 := by
      rw [hB1def]
      exact mul_nonneg (mul_nonneg hKnn ht0)
        (mul_nonneg (mul_nonneg (mul_nonneg hKfnn hSq) hjbrqnn) hRnn)
    have hB3nn : (0 : ℝ) ≤ B3 := by
      rw [hB3def]
      exact mul_nonneg (mul_nonneg hKnn ht0)
        (mul_nonneg (mul_nonneg hKfnn (jbr_pos t).le) hRnn)
    rw [← ENNReal.ofReal_mul hB3nn, ← ENNReal.ofReal_add hB1nn (mul_nonneg hB3nn hSq)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hjbrsq : jbr t ^ (2 : ℝ) = jbr t * jbr t := by
      rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.rpow_add (jbr_pos t), Real.rpow_one]
    have hstep1 : B1 ≤ K * (Real.sqrt 2 * jbr t) * (Kf * Nonlinear.Sq d * 1 * R) := by
      rw [hB1def]
      refine mul_le_mul (mul_le_mul_of_nonneg_left htsqrt hKnn)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hjbrq (mul_nonneg hKfnn hSq)) hRnn)
        (mul_nonneg (mul_nonneg (mul_nonneg hKfnn hSq) hjbrqnn) hRnn)
        (mul_nonneg hKnn (mul_nonneg (Real.sqrt_nonneg 2) (jbr_pos t).le))
    have hstep3 : B3 * Nonlinear.Sq d
        ≤ K * (Real.sqrt 2 * jbr t) * (Kf * jbr t * R) * Nonlinear.Sq d := by
      rw [hB3def]
      refine mul_le_mul_of_nonneg_right ?_ hSq
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htsqrt hKnn)
        (mul_nonneg (mul_nonneg hKfnn (jbr_pos t).le) hRnn)
    have hfinal : K * (Real.sqrt 2 * jbr t) * (Kf * Nonlinear.Sq d * 1 * R)
          + K * (Real.sqrt 2 * jbr t) * (Kf * jbr t * R) * Nonlinear.Sq d
        ≤ Csharp' P C_W gamma * jbr t ^ (2 : ℝ) * R := by
      rw [Csharp', hjbrsq, ← hKdef, ← hKfdef]
      have hbase : (0 : ℝ) ≤ Real.sqrt 2 * K * Kf * Nonlinear.Sq d * R :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hKnn) hKfnn) hSq) hRnn
      nlinarith [hbase, hjbr1, mul_nonneg hbase (sub_nonneg.mpr hjbr1)]
    linarith [hstep1, hstep3, hfinal]
  · -- the dissipation constant
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : jbr t * jbr t ^ (qr - P.sigma + 1) = jbr t ^ (2 - kapOf P) := by
      have hk : (2 : ℝ) - kapOf P = 1 + (qr - P.sigma + 1) := by
        rw [kapOf, ← hqr]; ring
      rw [hk, Real.rpow_add (jbr_pos t) 1 (qr - P.sigma + 1), Real.rpow_one]
    rw [hB2def, Cflat', ← hKdef, ← hKfdef, ← hexp]
    have hbase : (0 : ℝ) ≤ K * Kf * Nonlinear.Sq d * lam P t * R * jbr t ^ (qr - P.sigma + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKnn hKfnn) hSq) hlam) hRnn)
        hjbrqnn
    nlinarith [mul_le_mul_of_nonneg_right htsqrt hbase, hbase]

/-! ## Bβ8 — `eq:P08-main` on the coefficient carrier -/

/-- **`eq:P08-main`, summed over the truncated moment range, on the coefficient carrier.**

    ∑_{|α| ≤ ⌊m⌋₊} |Re ⟪𝖡 v^α f , Ĉ_B[v^α f]⟫|
      ≤ C_♯·⟨t⟩²·𝖱(t)·𝖰(t) + C_♭·λ(t)·⟨t⟩^{2−κ}·𝖱(t)·𝖣(t) ,

with `𝖱 = Limit.traceRof` the Gevrey-weighted bare density trace of an **independent** density
field `b`, `𝖰 = enerSqFun` and `𝖣 = dissD` the P01 bootstrap quantities at the coefficient carrier,
and `κ = Limit.kapOf P = σ − ⌊d/2⌋ − 1 ≥ 4` (`Limit.four_le_kappa`).

By `Limit.re_inner_symbolB_shear_eq_re_inner_comm` (`lem:P08-drift`(ii)) the left-hand side **is**
the nonlinear pairing `Re⟪𝖡v^αf, 𝖡(𝓕_ε·𝒟ₜ v^αf)⟫` of `eq:P08-main`, exactly and with nothing
spent; the commutator spelling is used here because that is the form the majorant of
`Limit.norm_commCoeff_symbolB_term_le_three` bounds.

## Hypotheses, and which are removable

`hρ` (square-summability of the weighted density family off the zero mode), `hfinE` and `hfinD`
(finiteness of the two weighted coefficient functionals) are the standing finiteness of the
bootstrap quantities: `traceRof`, `enerSqFun` and `dissD` are `Real.sqrt`/`toReal` of `ℝ≥0∞`
objects and collapse to the junk value `0` on the infinite branch, so the inequality would be
*false*, not vacuous, without them. `hmw` is fibrewise measurability. `habs` is the absolute
convergence of the mode series of the pairing — see `Limit.ofReal_abs_re_coeffPairing_le` for why
it cannot be dropped.

Regime: every real `t` (the `⟨t⟩`-powers are `jbr`, even in `t`), every `d`, every `P`, every
potential with `ass:P08-W`'s decay at `γ_W ≥ 1`, the truncated range `multiIndexLeDeg d ⌊P.m⌋₊`,
the punctured lattice `ℤ^d_*` on the density side and the full lattice `ℤ^d` on the datum side.

**Faithfulness: weaker** — on two independent counts.

1. The constants `Csharp'`/`Cflat'` are this packet's, not `eq:P08-Csharp`'s: the
   coefficient-carrier route does not reproduce `N_m²Γ_m²(M₁ + PΩ_m)` character for character,
   because the velocity-moment expansion `lem:P08-vSeps-norm` and the `S_ε`-mismatch terms
   `𝒮^{out}_α`, `𝒮^{in}_α` that produce those factors have no counterpart here.
2. Relative to the **P21-landed** form of this same theorem (GATE P22-A branch (A-i)):
   `Limit.sum_comm_pairing_symbolB_le`'s time decay drops from `⟨t⟩^{2−(σ+1−q)}` to
   `⟨t⟩^{2−(σ−q)}`, one power less, in exchange for the density factor being the source's own
   `𝖠`-weighted norm rather than the `𝖡`-weighted one. `κ = σ − q` is `rem:P08-two-t`'s own
   surplus, so the exponent is now the source's; the weakening is against the landed Lean, not
   against the tex. `DEC-P22-density-order`. -/
theorem sum_comm_pairing_symbolB_le (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (t : ℝ) (b : MixedCoeffField d d) (A : (Fin d → ℕ) → MixedCoeffField d d)
    (hρ : Summable fun l : {l : LatticeVec d // l ≠ 0} => densityWeighted P b t l.1 ^ 2)
    (hmw : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (A α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (habs : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      Summable fun k : LatticeVec d =>
        ‖∫ η : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (gevreyMul P t (P.sigma + 1) (A α) k η)
            * commCoeffW (symbolB P t) t (bareFieldCoeff W b t) (A α) k η‖)
    (hfinE : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (A α)) ≠ ⊤)
    (hfinD : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
        (mixedCoeffUncurry (A α)) ≠ ⊤) :
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        |(coeffPairing (gevreyMul P t (P.sigma + 1) (A α))
          (commCoeffW (symbolB P t) t (bareFieldCoeff W b t) (A α))).re|
      ≤ Csharp' P C_W gamma * jbr t ^ (2 : ℝ) * traceRof P (fun _ => b) t
          * EnergyBootstrap.enerSqFun P (fun _τ α => mixedCoeffUncurry (A α)) t
        + Cflat' P C_W gamma * lam P t * jbr t ^ (2 - kapOf P) * traceRof P (fun _ => b) t
          * dissD P (fun _τ α => mixedCoeffUncurry (A α)) t := by
  classical
  have hord : P.sigma + 1 + P.s / 2 = P.sigma + P.s / 2 + 1 := by ring
  set R : ℝ := traceRof P (fun _ => b) t with hRdef
  have hRnn : (0 : ℝ) ≤ R := traceRof_nonneg P _ t
  set c1 : ℝ := Csharp' P C_W gamma * jbr t ^ (2 : ℝ) * R with hc1def
  set c2 : ℝ := Cflat' P C_W gamma * lam P t * jbr t ^ (2 - kapOf P) * R with hc2def
  have hc1nn : (0 : ℝ) ≤ c1 :=
    mul_nonneg (mul_nonneg (Csharp'_nonneg P hCW) (Real.rpow_nonneg (jbr_pos t).le _)) hRnn
  have hc2nn : (0 : ℝ) ≤ c2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (Cflat'_nonneg P hCW) (lam_pos P t).le)
      (Real.rpow_nonneg (jbr_pos t).le _)) hRnn
  -- per multi-index, descend the `[0,∞]` bound to `ℝ`
  have hterm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      |(coeffPairing (gevreyMul P t (P.sigma + 1) (A α))
          (commCoeffW (symbolB P t) t (bareFieldCoeff W b t) (A α))).re|
        ≤ c1 * (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
              (mixedCoeffUncurry (A α))).toReal
          + c2 * (weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
              (mixedCoeffUncurry (A α))).toReal := by
    intro α hα
    have hbd := ofReal_abs_re_comm_pairing_le P hCW hgam W hW t b (A α) hρ (hmw α) (habs α hα)
    rw [hord] at hbd
    have hfin1 := hfinE α hα
    have hfin2 := hfinD α hα
    have hne : ENNReal.ofReal c1
          * weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
              (mixedCoeffUncurry (A α))
        + ENNReal.ofReal c2
          * weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
              (mixedCoeffUncurry (A α)) ≠ ⊤ := by
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2⟩
    have hmono := ENNReal.toReal_mono hne hbd
    rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hmono
    refine le_trans hmono (le_of_eq ?_)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc1nn,
      ENNReal.toReal_ofReal hc2nn]
  -- sum over the truncated range and recognize the two bootstrap quantities
  have hQ : EnergyBootstrap.enerSqFun P (fun _τ α => mixedCoeffUncurry (A α)) t
      = ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
            (mixedCoeffUncurry (A α))).toReal := by
    rw [EnergyBootstrap.enerSqFun]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [gevreyNormB_def, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hD : dissD P (fun _τ α => mixedCoeffUncurry (A α)) t
      = ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          (weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
            (mixedCoeffUncurry (A α))).toReal := rfl
  calc ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        |(coeffPairing (gevreyMul P t (P.sigma + 1) (A α))
          (commCoeffW (symbolB P t) t (bareFieldCoeff W b t) (A α))).re|
      ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          (c1 * (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
                (mixedCoeffUncurry (A α))).toReal
            + c2 * (weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
                (mixedCoeffUncurry (A α))).toReal) := Finset.sum_le_sum hterm
    _ = c1 * (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
            (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
              (mixedCoeffUncurry (A α))).toReal)
          + c2 * ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
              (weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
                (mixedCoeffUncurry (A α))).toReal := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = _ := by rw [← hQ, ← hD, hc1def, hc2def]

/-! ## Bβ10 — `eq:P09-pairings`, the forcing -/

/-- **`eq:P09-pairings`: `G(t) = |Λ(t)| + |𝒩(t)|`, both spelled as coefficient pairings.**

**Provenance correction, recorded because it changes an `alignment:` row.** The blueprint
(`_formalization/p21_p08_carrier_bridge.blueprint.md` §7, item Bβ10) cites this item's label as
`eq:P09-Gfun`. That label was resolved against
`IntakeTex/P09_energy_bootstrap_improvement_pedantic.tex` and **exists in no registered source**:
`Λ` and `𝒩` are defined at `eq:P09-pairings` (inside `ass:P09-E`), and `G = |Λ| + |𝒩|` appears
only as the integrand of `eq:P09-E` and the left-hand side of `eq:P09-pointwise`. The row below
cites `eq:P09-pairings`; this is the **third** label defect found in this packet's own table by
opening the label rather than reading it (`LBL-P21-P08-drift-clause` and
`LBL-P21-P08-regionI-labels` are the first two).

`Λ(t)` is P07's background pairing `∑_{|α| ≤ ⌊m⌋₊} Re⟪𝖡 v^α f , 𝖡 (v^α background)⟫` and `𝒩(t)` is
P08's nonlinear pairing, written — by the exact cancellation `lem:P08-drift`(ii),
`Limit.re_inner_symbolB_shear_eq_re_inner_comm` — at the **commutator** `Ĉ_B`, which is the form
`Limit.sum_comm_pairing_symbolB_le` bounds.

`Bg` is the background coefficient family: an abstract coefficient field per time and multi-index,
exactly as `prop:P07-bg-quantified` treats it (that estimate is stated for an arbitrary `a`
dominated pointwise by `‖fieldSymbol W ρ̂(k)‖·‖Φ(η − t·k)‖`, not for a synthesized object). The
equilibrium profile enters only through that domination hypothesis, which is why it does not appear
here.

⚠ **No regularization parameter, and the density field is a free argument.** The field is built
from `Limit.bareFieldCoeff`, so no `ε` occurs in `G` itself; the density it is built on is the
**independent** parameter `b` (GATE P22-B branch (B-i)), of which the P21 form is the instance
`b := fun τ => A τ 0`. Keeping `b` free is what lets P22 pin `G` at the *regularized* field
`fun τ => Jeps ε (A τ 0)`, which is the field the equation the constructed solution satisfies
actually produces (`DEC-P21-trace-regularizer`, `DEC-P22-regularized-density`).

Regime: every real `t`, every `d`, every `P`; a definition with no hypotheses. -/
def forcingG (P : LDParameters d) (W : LatticeVec d → ℂ) (b : ℝ → MixedCoeffField d d)
    (Bg A : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ) : ℝ :=
  |(∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
        (gevreyMul P t (P.sigma + 1) (Bg t α))).re|
    + |(∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
          (commCoeffW (symbolB P t) t (bareFieldCoeff W (b t) t) (A t α))).re|

theorem forcingG_nonneg (P : LDParameters d) (W : LatticeVec d → ℂ)
    (b : ℝ → MixedCoeffField d d) (Bg A : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ) :
    0 ≤ forcingG P W b Bg A t :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The weighted field of P07 **is** this module's weighted datum, uncurried. -/
theorem weightedField_eq_gevreyMul (P : LDParameters d) (t : ℝ) (u : MixedCoeffField d d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    weightedField P.sigma (lam P t) P.s (mixedCoeffUncurry u) (k, η)
      = gevreyMul P t (P.sigma + 1) u k η := rfl

/-! ## Bβ9 — `eq:P09-pointwise`, i.e. `GlobalData09.forcingPre` -/

/-! ## GATE P22-C, branch (C-i) — the P07 background half, extracted -/

/-- **`prop:P07-bg-quantified` summed over the truncated moment range, on this carrier:**

    |Re Σ_{|α| ≤ ⌊m⌋₊} ⟪𝖡 A_α , 𝖡 (Bg)_α⟫| ≤ C_⋆·⟨t⟩·𝖱(t)·𝖤(t) .

Extracted verbatim from the body of `Limit.forcingPre_of_solution` at the P22
moment-cancellation Layer D landing (GATE P22-C, branch (C-i)): that theorem now calls this one,
and the P22 forcing `Limit.forcingPreQ_of_solution` calls it too, so one proof serves both. The
statement, the constant and the hypothesis list are `forcingPre_of_solution`'s own, unchanged;
nothing was reproved and nothing was weakened.

**The punctured/full-lattice reconciliation is exact, not an inequality.** `prop:P07-bg-quantified`
is stated at Sobolev order `σ` on the FULL lattice while `Limit.traceRof` is that norm on the
punctured one; the gap is closed by *feeding P07 the punctured density*, whose `ℓ = 0` mode P07
only ever sees through `CylinderFourier.fieldSymbol W ρ`, identically `0` there because of the
`latticeNorm 0 = 0` factor. So zeroing that mode changes neither the hypothesis nor the
conclusion's left-hand side (GATE P22-A + P22-B/D, cashed in).

Regime: every `t ≥ 0` (P07's own), every `d`, `P`, every potential with `ass:P08-W` at
`γ_W ≥ 1` and `C_W > 0`, every background family admitting `hbg`'s envelope.

Faithfulness: exact relative to `Background.abs_inner_background_le_gevreyNormB` (P07), including
the punctured-density instantiation that turns P07's full-lattice `streamNormA` into
`Limit.traceRof` **exactly**. -/
theorem abs_re_background_pairing_sum_le (P : LDParameters d) {C_W gamma Theta0 : ℝ}
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (hTheta0 : 0 ≤ Theta0) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (b : ℝ → MixedCoeffField d d) (Bg A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hρ : ∀ t ∈ Set.Ici (0 : ℝ),
      Summable fun l : {l : LatticeVec d // l ≠ 0} => densityWeighted P (b t) t l.1 ^ 2)
    (hbg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∃ Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d),
        thetaAlphaSq P.sigma (lam P t) P.s Φ
            ≤ ENNReal.ofReal (((Real.sqrt d + (Nat.floor P.m : ℝ)) * Theta0) ^ 2)
          ∧ AEStronglyMeasurable (mixedCoeffUncurry (Bg t α)) (coeffMeasure d d)
          ∧ (∀ᵐ p ∂(coeffMeasure d d), ‖mixedCoeffUncurry (Bg t α) p‖
              ≤ ‖fieldSymbol W (bareTrace (b t) t) p.1‖
                * ‖Φ (p.2 - t • latticeToEuclidean p.1)‖)
          ∧ AEStronglyMeasurable (mixedCoeffUncurry (A t α)) (coeffMeasure d d)
          ∧ MemLp (weightedField P.sigma (lam P t) P.s (mixedCoeffUncurry (A t α))) 2
              (coeffMeasure d d)) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      |(∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
            (gevreyMul P t (P.sigma + 1) (Bg t α))).re|
        ≤ Background.Cstar P.sigma C_W d (Nat.floor P.m) Theta0 * jbr t * traceRof P b t
          * EnergyBootstrap.enerFun P (fun τ α => mixedCoeffUncurry (A τ α)) t := by
  classical
  intro t ht
  have ht0 : (0 : ℝ) ≤ t := ht
  have hρt := hρ t ht
  have hRnn : (0 : ℝ) ≤ traceRof P b t := traceRof_nonneg P b t
  -- **GATE P22-A + P22-B/D, cashed in.** P07's `prop:P07-bg-quantified` is stated at Sobolev
  -- order `σ` on the FULL lattice; `Limit.traceRof` is that norm at the same order but on the
  -- punctured lattice. The gap is closed not by an inequality (which would run the wrong way) but
  -- by *feeding P07 the punctured density*: its `ha` slot only ever sees the density through
  -- `CylinderFourier.fieldSymbol W ρ`, whose `ℓ = 0` value is identically `0` because of the
  -- `latticeNorm 0 = 0` factor (`CylinderFourier.norm_fieldSymbol`). So zeroing the mode `k = 0`
  -- of the density changes neither the hypothesis nor the conclusion's left-hand side, and turns
  -- P07's full-lattice `streamNormA` into `Limit.traceRof` exactly.
  set rho0 : LatticeVec d → ℂ :=
    fun k => if k = 0 then 0 else bareTrace (b t) t k with hrho0
  have hrho0ne : ∀ k : LatticeVec d, k ≠ 0 → rho0 k = bareTrace (b t) t k := by
    intro k hk
    rw [hrho0]
    simp [hk]
  have hfs : ∀ k : LatticeVec d,
      ‖fieldSymbol W rho0 k‖ = ‖fieldSymbol W (bareTrace (b t) t) k‖ := by
    intro k
    rw [norm_fieldSymbol, norm_fieldSymbol]
    by_cases hk : k = 0
    · subst hk
      rw [latticeNorm_zero]
      ring
    · rw [hrho0ne k hk]
  have hzero0 : (sobolevGevreyWeight P.sigma (lam P t) P.s (0 : LatticeVec d)
      (t • latticeToEuclidean (0 : LatticeVec d)) * ‖rho0 0‖) ^ 2 = 0 := by
    rw [hrho0]
    simp
  have hnormEq : streamNormA P.sigma (lam P t) P.s t rho0 = traceRof P b t := by
    rw [traceRof, punctStreamNormA, streamNormA]
    refine congrArg Real.sqrt ?_
    rw [tsum_eq_tsum_ne_zero hzero0]
    exact tsum_congr fun l => by rw [hrho0ne l.1 l.2]
  have hρpunct : Summable fun l : {l : LatticeVec d // l ≠ 0} =>
      (streamSymbolA P t l.1 * ‖rho0 l.1‖) ^ 2 := by
    refine hρt.congr fun l => ?_
    rw [densityWeighted, streamSymbolA_eq_sobolevGevreyWeight, hrho0ne l.1 l.2]
  have hρ' : Summable fun k : LatticeVec d => (streamSymbolA P t k * ‖rho0 k‖) ^ 2 :=
    summable_of_summable_ne_zero hρpunct
  -- P07's background pairing, per multi-index
  have hLam : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      |(coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
          (gevreyMul P t (P.sigma + 1) (Bg t α))).re|
        ≤ Background.Cstar P.sigma C_W d (Nat.floor P.m) Theta0 * jbr t * traceRof P b t
          * gevreyNormB P t (mixedCoeffUncurry (A t α)) := by
    intro α hα
    obtain ⟨Φ, hΘ, hmeasBg, hdom, hmeasA, hMemLp⟩ := hbg t ht α hα
    have hdom0 : ∀ᵐ p ∂(coeffMeasure d d), ‖mixedCoeffUncurry (Bg t α) p‖
        ≤ ‖fieldSymbol W rho0 p.1‖ * ‖Φ (p.2 - t • latticeToEuclidean p.1)‖ := by
      filter_upwards [hdom] with p hp
      rw [hfs p.1]
      exact hp
    have h07 := Background.abs_inner_background_le_gevreyNormB P t ht0 hCW hgam W
      rho0 hW Φ Theta0 hTheta0 hΘ hρ' (mixedCoeffUncurry (Bg t α)) hmeasBg
      hdom0 (mixedCoeffUncurry (A t α)) hmeasA hMemLp
    have hpair : coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
        (gevreyMul P t (P.sigma + 1) (Bg t α))
        = ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin d),
            (starRingEnd ℂ)
              (weightedField P.sigma (lam P t) P.s (mixedCoeffUncurry (A t α)) (k, η))
              * weightedField P.sigma (lam P t) P.s (mixedCoeffUncurry (Bg t α)) (k, η) := rfl
    have hjbr : Real.sqrt (1 + t ^ 2) = jbr t := (jbr_real t).symm
    rw [hjbr] at h07
    have hE : (0 : ℝ) ≤ gevreyNormB P t (mixedCoeffUncurry (A t α)) :=
      gevreyNormB_nonneg P t _
    have hC0 : (0 : ℝ) ≤ Background.Cstar P.sigma C_W d (Nat.floor P.m) Theta0 * jbr t :=
      mul_nonneg (Background.Cstar_nonneg hCW.le hTheta0) (jbr_pos t).le
    calc |(coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
            (gevreyMul P t (P.sigma + 1) (Bg t α))).re|
        ≤ ‖coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
            (gevreyMul P t (P.sigma + 1) (Bg t α))‖ := Complex.abs_re_le_norm _
      _ ≤ Background.Cstar P.sigma C_W d (Nat.floor P.m) Theta0 * jbr t
            * streamNormA P.sigma (lam P t) P.s t rho0
            * gevreyNormB P t (mixedCoeffUncurry (A t α)) := by rw [hpair]; exact h07
      _ = Background.Cstar P.sigma C_W d (Nat.floor P.m) Theta0 * jbr t * traceRof P b t
            * gevreyNormB P t (mixedCoeffUncurry (A t α)) := by rw [hnormEq]
  rw [Complex.re_sum, EnergyBootstrap.enerFun, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hLam)

/-- **`eq:P09-pointwise` — `GlobalData09.forcingPre`, proved.**

    ∀ t ≥ 0,  2·G(t) ≤ 2C_⋆⟨t⟩𝖱(t)𝖤(t) + 2C_♯⟨t⟩²𝖱(t)𝖰(t)
                        + 2(C_♭λ(t)⟨t⟩^{2−κ}𝖱(t))·𝖣(t) ,

**with the dissipation term still on the right** — this is the *pre-absorption* form, which is what
makes `LandauDamping.forcing_of_absorption` a theorem rather than an assumption, exactly as
`GlobalData09`'s own docstring requires.

The three constants are `Background.Cstar` (P07's, unchanged), `Limit.Csharp'` and `Limit.Cflat'`
(this packet's), and the exponent is `κ = Limit.kapOf P ≥ 4` (`Limit.four_le_kappa`), which is
`GlobalData09.hkap`. Every quantity on the right is a `GlobalData09` slot at its pinned value:
`R := Limit.traceR P A`, `fcoeff := fun τ α => mixedCoeffUncurry (A τ α)`, `G := Limit.forcingG`.

## What is composed

* `Background.abs_inner_background_le_gevreyNormB` (`prop:P07-bg-quantified`) for `|Λ|`, whose
  density norm is at Sobolev order `σ` — which is now `Limit.traceRof`'s own order, so the P21
  lifting step through `Limit.streamNormA_mono_order` is gone. What replaces it is instantiating
  P07 at the **punctured** density `k ↦ 1_{k≠0}·ρ̂(k)`: its `ha` slot sees the density only through
  `CylinderFourier.fieldSymbol W ρ`, whose zero mode is identically `0`
  (`CylinderFourier.norm_fieldSymbol` at `latticeNorm 0 = 0`), so neither the hypothesis nor the
  conclusion's left-hand side changes, and P07's full-lattice `streamNormA` becomes
  `Limit.traceRof` **exactly**, not up to an inequality.
* `Limit.sum_comm_pairing_symbolB_le` (`eq:P08-main`) for `|𝒩|`.

## Hypotheses

`hbg` is `prop:P07-bg-quantified`'s own hypothesis block, quantified over the forward half-line and
the truncated moment range: for each `(t, α)` a velocity profile `Φ` with `ass:P07-R`'s
`Θ⁰`-budget, the pointwise domination of the background coefficient by `‖fieldSymbol W ρ̂‖·‖Φ‖`, and
the two measurability/`L²` clauses. `hρ`, `hmw`, `habs`, `hfinE`, `hfinD` are
`Limit.sum_comm_pairing_symbolB_le`'s, at each `t`.

Regime: `Set.Ici (0 : ℝ)`; `0 ≤ t` is used by P07's own hypothesis and nowhere else. Every `d`,
every `P`, every potential with `ass:P08-W` at `γ_W ≥ 1`, every `Θ⁰ ≥ 0`, every density field `b`.

**Faithfulness: weaker, inherited from `Limit.sum_comm_pairing_symbolB_le`** — the shape is
`GlobalData09.forcingPre`'s, character for character; the departures are that theorem's constants
(`Csharp'`/`Cflat'`) and its one power of `⟨t⟩`:
`Limit.sum_comm_pairing_symbolB_le`'s time decay drops from `⟨t⟩^{2−(σ+1−q)}` to `⟨t⟩^{2−(σ−q)}`,
one power less, in exchange for the density factor being the source's own `𝖠`-weighted norm rather
than the `𝖡`-weighted one. `Limit.traceRof`'s remaining departure from `eq:P09-Rfun` is that the
trace is **bare** rather than `J_ε`-regularized (`DEC-P21-trace-regularizer`); the order and the
index set are now the source's. -/
theorem forcingPre_of_solution (P : LDParameters d) {C_W gamma Theta0 : ℝ} (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma) (hTheta0 : 0 ≤ Theta0) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (b : ℝ → MixedCoeffField d d) (Bg A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hρ : ∀ t ∈ Set.Ici (0 : ℝ),
      Summable fun l : {l : LatticeVec d // l ≠ 0} => densityWeighted P (b t) t l.1 ^ 2)
    (hmw : ∀ t ∈ Set.Ici (0 : ℝ), ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (A t α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (habs : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      Summable fun k : LatticeVec d =>
        ‖∫ η : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (gevreyMul P t (P.sigma + 1) (A t α) k η)
            * commCoeffW (symbolB P t) t (bareFieldCoeff W (b t) t) (A t α) k η‖)
    (hfinE : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (A t α)) ≠ ⊤)
    (hfinD : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
        (mixedCoeffUncurry (A t α)) ≠ ⊤)
    (hbg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∃ Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d),
        thetaAlphaSq P.sigma (lam P t) P.s Φ
            ≤ ENNReal.ofReal (((Real.sqrt d + (Nat.floor P.m : ℝ)) * Theta0) ^ 2)
          ∧ AEStronglyMeasurable (mixedCoeffUncurry (Bg t α)) (coeffMeasure d d)
          ∧ (∀ᵐ p ∂(coeffMeasure d d), ‖mixedCoeffUncurry (Bg t α) p‖
              ≤ ‖fieldSymbol W (bareTrace (b t) t) p.1‖
                * ‖Φ (p.2 - t • latticeToEuclidean p.1)‖)
          ∧ AEStronglyMeasurable (mixedCoeffUncurry (A t α)) (coeffMeasure d d)
          ∧ MemLp (weightedField P.sigma (lam P t) P.s (mixedCoeffUncurry (A t α))) 2
              (coeffMeasure d d)) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      2 * forcingG P W b Bg A t
        ≤ 2 * Background.Cstar P.sigma C_W d (Nat.floor P.m) Theta0 * jbr t * traceRof P b t
            * EnergyBootstrap.enerFun P (fun τ α => mixedCoeffUncurry (A τ α)) t
          + 2 * Csharp' P C_W gamma * jbr t ^ (2 : ℝ) * traceRof P b t
            * EnergyBootstrap.enerSqFun P (fun τ α => mixedCoeffUncurry (A τ α)) t
          + 2 * (Cflat' P C_W gamma * lam P t * jbr t ^ (2 - kapOf P) * traceRof P b t)
            * dissD P (fun τ α => mixedCoeffUncurry (A τ α)) t := by
  classical
  intro t ht
  have hρt := hρ t ht
  have hLamSum := abs_re_background_pairing_sum_le P hCW hgam hTheta0 W hW b Bg A hρ hbg t ht
  -- the nonlinear half of `G`
  have hNSum : |(∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
          (commCoeffW (symbolB P t) t (bareFieldCoeff W (b t) t) (A t α))).re|
      ≤ Csharp' P C_W gamma * jbr t ^ (2 : ℝ) * traceRof P b t
          * EnergyBootstrap.enerSqFun P (fun τ α => mixedCoeffUncurry (A τ α)) t
        + Cflat' P C_W gamma * lam P t * jbr t ^ (2 - kapOf P) * traceRof P b t
          * dissD P (fun τ α => mixedCoeffUncurry (A τ α)) t := by
    rw [Complex.re_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact sum_comm_pairing_symbolB_le P hCW.le hgam W hW t (b t) (A t) hρt (hmw t ht)
      (habs t ht) (hfinE t ht) (hfinD t ht)
  rw [forcingG]
  linarith [hLamSum, hNSum]

end

end Limit

end LandauDamping
