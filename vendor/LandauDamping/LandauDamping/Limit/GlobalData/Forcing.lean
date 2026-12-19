import LandauDamping.Limit.GlobalData.ModulusSameExponent
import LandauDamping.Limit.Forcing.Assembly

/-!
# P22 Layer D item D1 — two of the three clauses `forcingPre_of_solution` owes

`Limit.forcingPre_of_solution` (`Limit/Forcing/Assembly.lean`) is `GlobalData09.forcingPre`
character for character, but it is stated for an *arbitrary* coefficient family satisfying six
standing clauses `hρ`, `hmw`, `habs`, `hfinE`, `hfinD`, `hbg`. Three of the six are **not** among
what `Limit.exists_regProfileSolution_globalData13_unconditional` (P22 Layer A) delivers at the
constructed solution — that is exactly the gap `MATH-P21-globaldata09-inhabitation` clause (ii)
names. This module discharges two of them:

* `habs_of_solution` — absolute convergence of the mode series of the commutator pairing;
* `hfinD_of_solution` — the weighted coefficient square at the **dissipation** order
  `σ + s/2 + 1`, where the clause Layer A delivers is at the energy order `σ + 1`.

The third, `hbg`, is `prop:P07-bg-quantified`'s profile block and is
`Limit/GlobalData/Background.lean`.

## Why `hfinD` is not free from Layer C, and what it costs

`Limit.weightedCoeffSq_ne_top_of_gevBound` (Layer C item C1) has an arbitrary weight **radius** but
a Sobolev order pinned at `P.sigma + 1`; the dissipation slot is at `P.sigma + P.s / 2 + 1`. The
blueprint priced `hfinD` as "free from C1 at `μ := lam P tau`, because C1's order is a parameter" —
**it is not a parameter**, and the repair is `Limit.weightedCoeffSq_ne_top_of_everyRadius`
(`Limit/GlobalData/ModulusSameExponent.lean`), a ~20-line reduction of C1 to a free order, not a
re-derivation. Nothing else about the item changed — except that what makes every order and every
radius admissible is now the datum's **every-radius** envelope at `P.s`, not the exponent gap.

## The mechanism behind `habs`

`Limit.coeffPairing` is a `tsum` of Bochner integrals, so on a non-absolutely-convergent mode
family it is Mathlib's junk `0` and every estimate stated with it on the left is false rather than
vacuous (`Limit.ofReal_abs_re_coeffPairing_le`'s own docstring records this). `habs` is what rules
that out, and at the constructed solution it is a consequence of the Gevrey envelope alone:

1. the commutator's `ℓ`-sum is dominated termwise by the field's `ℓ¹` mass
   `∑_ℓ ∑_j ‖Ê(t,ℓ)_j‖`, which is finite by `Limit.latticeFactorL1_le` (the Sobolev–Gevrey weight
   at order `1` is `≥ 1`, so the field row is dominated by the lattice factor it appears in);
2. the weight difference is split crudely, `|𝖡(X) − 𝖡(Y)| ≤ 𝖡(X) + 𝖡(Y)`, and the streaming symbol
   is priced at `(1+|t|)⟨X⟩` (`Limit.norm_dtSymbol_le`);
3. the shifted datum is bounded two ways — `‖ŵ(Y)‖ ≤ G` and `𝖡(Y)‖ŵ(Y)‖ ≤ K₀` — leaving a
   majorant of the *outer* variable alone;
4. pairing that against the energy carrier produces the two Sobolev orders `2σ+3` (at the doubled
   radius `2λ(t)`) and `σ+2`, at which
   `Limit.exists_sobolevGevreyWeight_everyRadius_exp_le` returns a stretched-exponential
   majorant, and `Limit.tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top` sums it.

⚠ **The datum hypothesis is `Limit.GevBoundEveryRadius P.s`, not a single-radius envelope at
`P.sstar`.** The pinned `Limit.exists_sobolevGevreyWeight_gevBound_exp_le` this module used to call
is *false* at `P.sstar = P.s` (register entry `MATH-MAIN-same-exponent`), and it was never needed:
every object these clauses are applied to is `S_ε`-regularized, hence carries an envelope at every
radius by `Limit.gevBound_sepsMoment`. See `Limit/GlobalData/ModulusSameExponent.lean`. Nothing in
this module uses `LDParameters.hs` any more, and every estimate below is stated at the single
exponent `P.s`.

**No region decomposition is used**, and none is needed: `habs` is a qualitative statement, so the
crude split of step 2 — which would be far too lossy for `eq:P08-main` itself — costs nothing here.

## Interval and regime

`Set.Ici (0 : ℝ)` for the quantified forms, because that is `GlobalData09.forcingPre`'s own
interval; the single-time lemma `Limit.summable_norm_integral_comm_pairing` has **no** sign
condition on `t`. The truncated multi-index range `MultiIndex.multiIndexLeDeg d ⌊P.m⌋` throughout.
Every `d`, every `P`, every potential with `ass:P08-W` at `γ_W ≥ 0`, every density field `b` whose
weighted mode family is square-summable off the zero mode, and every moment family carrying a
pointwise Gevrey envelope at *some* positive radius at each `(t, α)`.

⚠ **`hgev` is taken in the per-`(t, α)` existential shape**, one radius and one constant at each
time and multi-index, with **no** uniformity in either. That is the weakest form that works and it
is exactly what P22 Layer A delivers (`DEC-P22-layerA-gevrey-constant-graded`: the constructed
solution's Gevrey constant is `tau`-graded and no `tau`-uniform one is attainable).

## Source

`IntakeTex/P09_energy_bootstrap_improvement_pedantic.tex`, `eq:P09-pointwise`, whose Lean form is
`Limit.forcingPre_of_solution`; the two clauses below are hypothesis slots of that theorem and
carry no label of their own.

## Main declarations

* `summable_norm_integral_comm_pairing` -- `habs` at a single time and a single moment.
* `habs_of_solution` -- its quantified form, i.e. `Limit.forcingPre_of_solution`'s `habs` slot.
* `hfinD_of_solution` -- `Limit.forcingPre_of_solution`'s `hfinD` slot.
-/

namespace LandauDamping

namespace Limit

open Background CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The `ℓ¹` mass of the field row -/

/-- **The field row `∑_j‖Ê(t,ℓ)_j‖` is `ℓ¹` in the mode**, whenever the density's weighted mode
family is square-summable off the zero mode.

The lattice factor `Limit.latticeFactor P W b t 1 ℓ` is the Sobolev–Gevrey weight at order `1`
times this row, and that weight is `≥ 1` (`CylinderFourier.one_le_sobolevGevreyWeight`), so the row
is dominated by a summable family — `Limit.latticeFactorL1_le`'s own first conclusion.

Regime: every real `t` (no sign condition), every `d`, every `0 ≤ γ_W`, every datum.
Faithfulness: exact (helper; no source label). -/
theorem summable_sum_norm_bareFieldCoeff (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W)
    (hgam : 0 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (b : MixedCoeffField d d) (t : ℝ)
    (hρ : Summable fun l : {l : LatticeVec d // l ≠ 0} => densityWeighted P b t l.1 ^ 2) :
    Summable fun l : LatticeVec d => ∑ j : Fin d, ‖bareFieldCoeff W b t l j‖ := by
  obtain ⟨hsum, _hle⟩ := latticeFactorL1_le P hCW hgam W hW b t hρ
  refine Summable.of_nonneg_of_le (fun l => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (fun l => ?_) hsum
  have h1 : (1 : ℝ) ≤ sobolevGevreyWeight 1 (lam P t) P.s l (t • latticeToEuclidean l) :=
    one_le_sobolevGevreyWeight (by norm_num) (lam_pos P t).le P.s l _
  have hS : (0 : ℝ) ≤ ∑ j : Fin d, ‖bareFieldCoeff W b t l j‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [latticeFactor]
  nlinarith

/-! ## The pointwise majorant of the commutator, in the outer variable alone -/

/-- **A crude pointwise majorant for the commutator coefficient, at a Gevrey datum.**

    ‖Ĉ_𝖡[ŵ](k,η)‖ ≤ (∑_ℓ∑_j‖Ê(t,ℓ)_j‖)·(1+|t|)⟨k,η⟩·(𝖡(t;k,η)·G + K₀) ,

with `G` the datum's Gevrey constant and `K₀` the constant of
`Limit.exists_sobolevGevreyWeight_everyRadius_exp_le` at the energy order — so the right-hand side
depends on the **outer** frequency only.

The weight difference is split as `|𝖡(X) − 𝖡(Y)| ≤ 𝖡(X) + 𝖡(Y)` and the two halves are priced
differently: `𝖡(X)` keeps the outer weight and spends `‖ŵ(Y)‖ ≤ G`, while `𝖡(Y)‖ŵ(Y)‖ ≤ K₀` is
the envelope's own product at the shifted frequency. **This is far too lossy for `eq:P08-main`** —
it discards every region gain — and it is exactly right for the qualitative statement `habs`, which
is all it serves.

Regime: every real `t`, every `k, η`, every `d`; the density's square-summability off the zero mode
and a Gevrey envelope on the datum. Faithfulness: exact (helper; no source label). -/
theorem norm_commCoeff_symbolB_le_outer (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W)
    (hgam : 0 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (t : ℝ) (b w : MixedCoeffField d d)
    (hρ : Summable fun l : {l : LatticeVec d // l ≠ 0} => densityWeighted P b t l.1 ^ 2)
    {lam' G K0 : ℝ} (hlam' : 0 < lam') (hgevw : GevBound lam' P.s G w) (hK0 : 0 ≤ K0)
    (hK : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * ‖w k η‖
        ≤ K0 * Real.exp (-(lam' * mixedBracket k η ^ P.s)))
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖commCoeffW (symbolB P t) t (bareFieldCoeff W b t) w k η‖
      ≤ (∑' l : LatticeVec d, ∑ j : Fin d, ‖bareFieldCoeff W b t l j‖)
        * ((1 + |t|) * mixedBracket k η * (symbolB P t k η * G + K0)) := by
  classical
  set E : LatticeVec d → Fin d → ℂ := bareFieldCoeff W b t with hEdef
  set S : LatticeVec d → ℝ := fun l => ∑ j : Fin d, ‖E l j‖ with hSdef
  set M : ℝ := (1 + |t|) * mixedBracket k η * (symbolB P t k η * G + K0) with hMdef
  have hG0 : (0 : ℝ) ≤ G := hgevw.nonneg
  have hSsum : Summable S := summable_sum_norm_bareFieldCoeff P hCW hgam W hW b t hρ
  have hSnn : ∀ l : LatticeVec d, 0 ≤ S l := fun l => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hBXnn : (0 : ℝ) ≤ symbolB P t k η := (symbolB_pos P t k η).le
  have hMnn : (0 : ℝ) ≤ M := by
    have h1 : (0 : ℝ) ≤ 1 + |t| := by positivity
    have h2 : (0 : ℝ) ≤ mixedBracket k η := mixedBracket_nonneg k η
    have h3 : (0 : ℝ) ≤ symbolB P t k η * G + K0 := by positivity
    rw [hMdef]; positivity
  -- the termwise bound, in the outer variable alone
  have hterm : ∀ l : LatticeVec d,
      ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
          * ((symbolB P t k η
              - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
          * w (k - l) (η - t • latticeToEuclidean l)‖
        ≤ S l * M := by
    intro l
    set Y1 : LatticeVec d := k - l with hY1
    set Y2 : EuclideanSpace ℝ (Fin d) := η - t • latticeToEuclidean l with hY2
    have hBYnn : (0 : ℝ) ≤ symbolB P t Y1 Y2 := (symbolB_pos P t Y1 Y2).le
    have hwYnn : (0 : ℝ) ≤ ‖w Y1 Y2‖ := norm_nonneg _
    -- the shifted datum, bounded two ways
    have hwG : ‖w Y1 Y2‖ ≤ G := hgevw.norm_le hlam'.le Y1 Y2
    have hBYw : symbolB P t Y1 Y2 * ‖w Y1 Y2‖ ≤ K0 := by
      have hexp : Real.exp (-(lam' * mixedBracket Y1 Y2 ^ P.s)) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hb : (0 : ℝ) ≤ mixedBracket Y1 Y2 ^ P.s :=
          Real.rpow_nonneg (mixedBracket_nonneg Y1 Y2) _
        nlinarith [hlam'.le]
      have h1 := hK Y1 Y2
      rw [symbolB_eq_sobolevGevreyWeight]
      nlinarith [h1, hK0]
    -- the scalar factors of a single `j`-summand
    have hcore : ∀ j : Fin d,
        ‖E l j * Nonlinear.dtSymbol t k η j
            * ((symbolB P t k η - symbolB P t Y1 Y2 : ℝ) : ℂ) * w Y1 Y2‖
          ≤ ‖E l j‖ * M := by
      intro j
      have hnorm : ‖E l j * Nonlinear.dtSymbol t k η j
            * ((symbolB P t k η - symbolB P t Y1 Y2 : ℝ) : ℂ) * w Y1 Y2‖
          = ‖E l j‖ * ‖Nonlinear.dtSymbol t k η j‖
              * |symbolB P t k η - symbolB P t Y1 Y2| * ‖w Y1 Y2‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hdt : ‖Nonlinear.dtSymbol t k η j‖ ≤ (1 + |t|) * mixedBracket k η :=
        norm_dtSymbol_le t k η j
      have hdtnn : (0 : ℝ) ≤ ‖Nonlinear.dtSymbol t k η j‖ := norm_nonneg _
      have hdiff : |symbolB P t k η - symbolB P t Y1 Y2|
          ≤ symbolB P t k η + symbolB P t Y1 Y2 := by
        rw [abs_le]
        constructor <;> linarith
      have hEnn : (0 : ℝ) ≤ ‖E l j‖ := norm_nonneg _
      have htnn : (0 : ℝ) ≤ (1 + |t|) * mixedBracket k η := by
        have : (0 : ℝ) ≤ 1 + |t| := by positivity
        exact mul_nonneg this (mixedBracket_nonneg k η)
      -- the two halves of the split, each priced by its own bound
      have hsplit : (symbolB P t k η + symbolB P t Y1 Y2) * ‖w Y1 Y2‖
          ≤ symbolB P t k η * G + K0 := by
        nlinarith [hBXnn, hwYnn, hwG, hBYw]
      have hmid : ‖Nonlinear.dtSymbol t k η j‖
            * |symbolB P t k η - symbolB P t Y1 Y2| * ‖w Y1 Y2‖ ≤ M := by
        have h1 : |symbolB P t k η - symbolB P t Y1 Y2| * ‖w Y1 Y2‖
            ≤ symbolB P t k η * G + K0 := by
          nlinarith [hdiff, hwYnn, hsplit, abs_nonneg (symbolB P t k η - symbolB P t Y1 Y2)]
        have h2 : (0 : ℝ) ≤ |symbolB P t k η - symbolB P t Y1 Y2| * ‖w Y1 Y2‖ :=
          mul_nonneg (abs_nonneg _) hwYnn
        have h3 : (0 : ℝ) ≤ symbolB P t k η * G + K0 := by positivity
        rw [hMdef, mul_assoc]
        nlinarith [hdt, hdtnn, h1, h2, h3, htnn]
      rw [hnorm, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact hmid) hEnn
    calc ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
            * ((symbolB P t k η - symbolB P t Y1 Y2 : ℝ) : ℂ) * w Y1 Y2‖
        ≤ ∑ j : Fin d, ‖E l j * Nonlinear.dtSymbol t k η j
            * ((symbolB P t k η - symbolB P t Y1 Y2 : ℝ) : ℂ) * w Y1 Y2‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin d, ‖E l j‖ * M := Finset.sum_le_sum fun j _ => hcore j
      _ = S l * M := by rw [hSdef, Finset.sum_mul]
  -- the majorant is summable, so the `ℓ`-series converges absolutely
  have hmajsum : Summable fun l : LatticeVec d => S l * M := hSsum.mul_right M
  have habsl : Summable fun l : LatticeVec d =>
      ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
        * ((symbolB P t k η
            - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
        * w (k - l) (η - t • latticeToEuclidean l)‖ :=
    Summable.of_nonneg_of_le (fun l => norm_nonneg _) hterm hmajsum
  calc ‖commCoeffW (symbolB P t) t E w k η‖
      ≤ ∑' l : LatticeVec d,
          ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
            * ((symbolB P t k η
                - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l)‖ := by
        rw [commCoeffW_apply]
        exact norm_tsum_le_tsum_norm habsl
    _ ≤ ∑' l : LatticeVec d, S l * M := habsl.tsum_le_tsum hterm hmajsum
    _ = (∑' l : LatticeVec d, S l) * M := tsum_mul_right

/-! ## The pointwise majorant of the pairing integrand -/

/-- **The commutator pairing's integrand has a stretched-exponential majorant in the outer
frequency alone**, at any Gevrey datum:

    ‖𝖡ŵ(k,η)‖·‖Ĉ_𝖡[ŵ](k,η)‖ ≤ C·e^{−(λ'/4)⟨k,η⟩^{s_*}} .

Three steps: `Limit.norm_commCoeff_symbolB_le_outer` for the commutator,
`CylinderFourier.norm_gevreyMul` for the energy carrier, and then the product

    (Ψ_{σ+1,λ(t)}‖ŵ‖)·⟨k,η⟩·(𝖡·G + K₀)
      = G·(Ψ_{2σ+3,2λ(t)}‖ŵ‖) + K₀·(Ψ_{σ+2,λ(t)}‖ŵ‖) ,

each half dominated by `e^{−λ'⟨k,η⟩^{P.s}}` at its own Sobolev order and weight radius, by
`Limit.exists_sobolevGevreyWeight_everyRadius_exp_le`. **The margin `λ'` is a free parameter here**,
not a radius read off the datum: the every-radius hypothesis supplies whatever radius the three
weights need, so no relation between `λ'` and the datum is required.

**Hoisted out of `summable_norm_integral_comm_pairing`** at the P22 Layer E landing, statement of
that theorem unchanged: `Limit.ShearCancelLicence`'s `hIC` needs the *pointwise* bound, and the
only alternative was a second copy of these sixty lines.

Regime: every real `t` — **no sign condition** — every `d`, every `P`, every potential with
`ass:P08-W` at `γ_W ≥ 0`, every density field `b` square-summable off the zero mode, every datum
carrying a Gevrey envelope at **every** radius at the exponent `P.s`.

Faithfulness: exact (helper; no source label). -/
theorem exists_norm_gevreyMul_mul_commCoeff_exp_le (P : LDParameters d) {C_W gamma : ℝ}
    (hCW : 0 ≤ C_W) (hgam : 0 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (t : ℝ) (b w : MixedCoeffField d d)
    (hρ : Summable fun l : {l : LatticeVec d // l ≠ 0} => densityWeighted P b t l.1 ^ 2)
    {lam' : ℝ} (hlam' : 0 < lam') (hgevw : GevBoundEveryRadius P.s w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖gevreyMul P t (P.sigma + 1) w k η‖
          * ‖commCoeffW (symbolB P t) t (bareFieldCoeff W b t) w k η‖
        ≤ C * Real.exp (-(lam' * mixedBracket k η ^ P.s)) := by
  classical
  have hs0 : (0 : ℝ) < P.s := by
    have h1 := P.hs_lo
    linarith
  have hmu : (0 : ℝ) ≤ lam P t := (lam_pos P t).le
  -- the datum's own envelope at the margin's radius, which prices `‖ŵ(Y)‖ ≤ G`
  obtain ⟨G, hgevw'⟩ := hgevw lam' hlam'.le
  have hG0 : (0 : ℝ) ≤ G := hgevw'.nonneg
  -- the three envelope constants: the energy order, and the two orders the product produces
  obtain ⟨K0, hK00, hK0⟩ :=
    exists_sobolevGevreyWeight_everyRadius_exp_le P (r := P.sigma + 1) (mu := lam P t)
      hmu hlam' hgevw
  obtain ⟨K1, hK10, hK1⟩ :=
    exists_sobolevGevreyWeight_everyRadius_exp_le P (r := 2 * P.sigma + 3)
      (mu := 2 * lam P t) (by linarith) hlam' hgevw
  obtain ⟨K2, hK20, hK2⟩ :=
    exists_sobolevGevreyWeight_everyRadius_exp_le P (r := P.sigma + 2) (mu := lam P t)
      hmu hlam' hgevw
  set Sb : ℝ := ∑' l : LatticeVec d, ∑ j : Fin d, ‖bareFieldCoeff W b t l j‖ with hSbdef
  have hSb0 : (0 : ℝ) ≤ Sb := tsum_nonneg fun l => Finset.sum_nonneg fun _ _ => norm_nonneg _
  set Cbig : ℝ := Sb * (1 + |t|) * (G * K1 + K0 * K2) with hCbigdef
  have hCbig0 : (0 : ℝ) ≤ Cbig := by
    have h1 : (0 : ℝ) ≤ 1 + |t| := by positivity
    rw [hCbigdef]; positivity
  -- the pointwise majorant of the integrand, in the outer variable alone
  refine ⟨Cbig, hCbig0, ?_⟩
  · intro k η
    have hcomm := norm_commCoeff_symbolB_le_outer P hCW hgam W hW t b w hρ hlam' hgevw' hK00
      hK0 k η
    have hpsi : ‖gevreyMul P t (P.sigma + 1) w k η‖
        = sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * ‖w k η‖ :=
      norm_gevreyMul P t (P.sigma + 1) w k η
    have hpsinn : (0 : ℝ) ≤ ‖gevreyMul P t (P.sigma + 1) w k η‖ := norm_nonneg _
    -- the two weight identities the product produces
    have hXpos : (0 : ℝ) < mixedBracket k η := mixedBracket_pos k η
    have hw1 : sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η
        = mixedBracket k η ^ (P.sigma + 1)
          * Real.exp (lam P t * mixedBracket k η ^ P.s) := rfl
    have hw2 : sobolevGevreyWeight (2 * P.sigma + 3) (2 * lam P t) P.s k η
        = mixedBracket k η ^ (2 * P.sigma + 3)
          * Real.exp (2 * lam P t * mixedBracket k η ^ P.s) := rfl
    have hw3 : sobolevGevreyWeight (P.sigma + 2) (lam P t) P.s k η
        = mixedBracket k η ^ (P.sigma + 2)
          * Real.exp (lam P t * mixedBracket k η ^ P.s) := rfl
    have hpow2 : mixedBracket k η ^ (2 * P.sigma + 3)
        = mixedBracket k η ^ (P.sigma + 1) * mixedBracket k η ^ (P.sigma + 1)
          * mixedBracket k η := by
      rw [← Real.rpow_add hXpos,
        show (2 : ℝ) * P.sigma + 3 = (P.sigma + 1 + (P.sigma + 1)) + 1 by ring,
        Real.rpow_add_one hXpos.ne']
    have hpow1 : mixedBracket k η ^ (P.sigma + 2)
        = mixedBracket k η ^ (P.sigma + 1) * mixedBracket k η := by
      rw [show P.sigma + 2 = (P.sigma + 1) + 1 by ring, Real.rpow_add_one hXpos.ne']
    have hexp2 : Real.exp (2 * lam P t * mixedBracket k η ^ P.s)
        = Real.exp (lam P t * mixedBracket k η ^ P.s)
          * Real.exp (lam P t * mixedBracket k η ^ P.s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hprod1 : mixedBracket k η * symbolB P t k η
          * (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * ‖w k η‖)
        = sobolevGevreyWeight (2 * P.sigma + 3) (2 * lam P t) P.s k η * ‖w k η‖ := by
      rw [symbolB_eq_sobolevGevreyWeight, hw2, hpow2, hexp2, hw1]
      ring
    have hprod2 : mixedBracket k η
          * (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * ‖w k η‖)
        = sobolevGevreyWeight (P.sigma + 2) (lam P t) P.s k η * ‖w k η‖ := by
      rw [hw3, hpow1, hw1]
      ring
    have hb1 := hK1 k η
    have hb2 := hK2 k η
    set X : ℝ := mixedBracket k η with hXdef
    set Eexp : ℝ := Real.exp (-(lam' * X ^ P.s)) with hEexpdef
    have hEexp0 : (0 : ℝ) < Eexp := Real.exp_pos _
    have hXnn : (0 : ℝ) ≤ X := mixedBracket_nonneg k η
    have hBnn : (0 : ℝ) ≤ symbolB P t k η := (symbolB_pos P t k η).le
    have htnn : (0 : ℝ) ≤ 1 + |t| := by positivity
    -- expand the product and recognize the two envelope bounds
    calc ‖gevreyMul P t (P.sigma + 1) w k η‖
            * ‖commCoeffW (symbolB P t) t (bareFieldCoeff W b t) w k η‖
        ≤ ‖gevreyMul P t (P.sigma + 1) w k η‖
            * (Sb * ((1 + |t|) * X * (symbolB P t k η * G + K0))) :=
          mul_le_mul_of_nonneg_left hcomm hpsinn
      _ = Sb * (1 + |t|)
            * (G * (X * symbolB P t k η
                  * (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * ‖w k η‖))
              + K0 * (X
                  * (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * ‖w k η‖))) := by
          rw [hpsi]; ring
      _ = Sb * (1 + |t|)
            * (G * (sobolevGevreyWeight (2 * P.sigma + 3) (2 * lam P t) P.s k η * ‖w k η‖)
              + K0 * (sobolevGevreyWeight (P.sigma + 2) (lam P t) P.s k η * ‖w k η‖)) := by
          rw [hprod1, hprod2]
      _ ≤ Sb * (1 + |t|) * (G * (K1 * Eexp) + K0 * (K2 * Eexp)) := by
          have hlead : (0 : ℝ) ≤ Sb * (1 + |t|) := mul_nonneg hSb0 htnn
          have hin : G * (sobolevGevreyWeight (2 * P.sigma + 3) (2 * lam P t) P.s k η
                * ‖w k η‖)
              + K0 * (sobolevGevreyWeight (P.sigma + 2) (lam P t) P.s k η * ‖w k η‖)
            ≤ G * (K1 * Eexp) + K0 * (K2 * Eexp) := by
            have h1 : G * (sobolevGevreyWeight (2 * P.sigma + 3) (2 * lam P t) P.s k η
                * ‖w k η‖) ≤ G * (K1 * Eexp) :=
              mul_le_mul_of_nonneg_left hb1 hG0
            have h2 : K0 * (sobolevGevreyWeight (P.sigma + 2) (lam P t) P.s k η * ‖w k η‖)
                ≤ K0 * (K2 * Eexp) := mul_le_mul_of_nonneg_left hb2 hK00
            linarith
          exact mul_le_mul_of_nonneg_left hin hlead
      _ = Cbig * Eexp := by rw [hCbigdef]; ring

/-! ## `habs`, at a single time and a single moment -/

/-- **The mode series of the commutator pairing converges absolutely**, at any Gevrey datum.

    ∑_k ‖∫ conj(𝖡ŵ(k,η))·Ĉ_𝖡[ŵ](k,η) dη‖ < ∞ .

This is `Limit.forcingPre_of_solution`'s `habs` slot at one `(t, α)`. The pointwise majorant is
`exists_norm_gevreyMul_mul_commCoeff_exp_le`; summing it is
`Limit.tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top`, and the descent from `[0,∞]` to a real
`Summable` is `ENNReal.summable_toReal`.

**Everything is done in `[0,∞]`**, so no integrability of the fibre integrals is assumed: the
Bochner integral inside the norm is bounded by its own `∫⁻` of enorms
(`MeasureTheory.enorm_integral_le_lintegral_enorm`), which is total.

Regime: every real `t` — **no sign condition** — every `d`, every `P`, every potential with
`ass:P08-W` at `γ_W ≥ 0`, every density field `b` square-summable off the zero mode, every datum
carrying a Gevrey envelope at **every** radius at the exponent `P.s`. Faithfulness: exact. -/
theorem summable_norm_integral_comm_pairing (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W)
    (hgam : 0 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (t : ℝ) (b w : MixedCoeffField d d)
    (hρ : Summable fun l : {l : LatticeVec d // l ≠ 0} => densityWeighted P b t l.1 ^ 2)
    {lam' : ℝ} (hlam' : 0 < lam') (hgevw : GevBoundEveryRadius P.s w) :
    Summable fun k : LatticeVec d =>
      ‖∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (gevreyMul P t (P.sigma + 1) w k η)
          * commCoeffW (symbolB P t) t (bareFieldCoeff W b t) w k η‖ := by
  classical
  have hs0 : (0 : ℝ) < P.s := by
    have h1 := P.hs_lo
    linarith
  obtain ⟨Cbig, hCbig0, hptw⟩ :=
    exists_norm_gevreyMul_mul_commCoeff_exp_le P hCW hgam W hW t b w hρ hlam' hgevw
  -- cross to `[0,∞]`: the mode series is dominated by a summable lattice-times-fibre integral
  have hdom : ∀ k : LatticeVec d,
      ENNReal.ofReal ‖∫ η : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (gevreyMul P t (P.sigma + 1) w k η)
            * commCoeffW (symbolB P t) t (bareFieldCoeff W b t) w k η‖
        ≤ ∫⁻ η : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (Cbig
              * Real.exp (-(lam' * mixedBracket k η ^ P.s))) := by
    intro k
    rw [ofReal_norm_eq_enorm]
    refine le_trans (enorm_integral_le_lintegral_enorm _) (lintegral_mono fun η => ?_)
    have henorm : ‖(starRingEnd ℂ) (gevreyMul P t (P.sigma + 1) w k η)
          * commCoeffW (symbolB P t) t (bareFieldCoeff W b t) w k η‖ₑ
        = ENNReal.ofReal (‖gevreyMul P t (P.sigma + 1) w k η‖
            * ‖commCoeffW (symbolB P t) t (bareFieldCoeff W b t) w k η‖) := by
      rw [enorm_mul, ← ofReal_norm_eq_enorm ((starRingEnd ℂ) (gevreyMul P t (P.sigma + 1) w k η)),
        RCLike.norm_conj, ← ofReal_norm_eq_enorm,
        ← ENNReal.ofReal_mul (norm_nonneg _)]
    rw [henorm]
    exact ENNReal.ofReal_le_ofReal (hptw k η)
  have hfin : (∑' k : LatticeVec d,
      ENNReal.ofReal ‖∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (gevreyMul P t (P.sigma + 1) w k η)
          * commCoeffW (symbolB P t) t (bareFieldCoeff W b t) w k η‖) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hdom)
    exact tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top (d := d) (C := Cbig) hCbig0
      (by linarith) hs0
  -- and back to a real `Summable`
  refine (ENNReal.summable_toReal hfin).congr fun k => ?_
  exact ENNReal.toReal_ofReal (norm_nonneg _)

/-! ## The two quantified clauses -/

/-- **P22 item D1, clause `habs`** — `Limit.forcingPre_of_solution`'s absolute-convergence slot, at
the constructed solution.

Regime: `Set.Ici (0 : ℝ)` and the truncated multi-index range, which is
`Limit.forcingPre_of_solution`'s own; the single-time content
(`Limit.summable_norm_integral_comm_pairing`) is proved at every real `t`.

⚠ `hgev` is the **per-`(t, α)`** every-radius Gevrey envelope at the exponent `P.s`, with no
uniformity in `t` or `α` — which is what an `S_ε`-regularized moment family carries, by
`Limit.gevBoundEveryRadius_sepsMoment`. A single-radius envelope at the *larger* exponent `P.sstar`
also supplies it (`Limit.gevBoundEveryRadius_of_gevBound_sstar`), which is how P22 Layer A's
`Limit.exists_regProfileSolution_globalData13_unconditional` and its `tau`-graded constant
(`DEC-P22-layerA-gevrey-constant-graded`) feed this clause.

Faithfulness: exact. -/
theorem habs_of_solution (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W) (hgam : 0 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (b : ℝ → MixedCoeffField d d) (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hρ : ∀ t ∈ Set.Ici (0 : ℝ),
      Summable fun l : {l : LatticeVec d // l ≠ 0} => densityWeighted P (b t) t l.1 ^ 2)
    (hgev : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      GevBoundEveryRadius P.s (A t α)) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      Summable fun k : LatticeVec d =>
        ‖∫ η : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (gevreyMul P t (P.sigma + 1) (A t α) k η)
            * commCoeffW (symbolB P t) t (bareFieldCoeff W (b t) t) (A t α) k η‖ := by
  intro t ht α hα
  exact summable_norm_integral_comm_pairing P hCW hgam W hW t (b t) (A t α) (hρ t ht)
    zero_lt_one (hgev t ht α hα)

/-- **P22 item D1, clause `hfinD`** — `Limit.forcingPre_of_solution`'s finiteness slot at the
**dissipation** Sobolev order `σ + s/2 + 1`.

`Limit.exists_regProfileSolution_globalData13_unconditional`'s seventh conclusion is the same
statement at the *energy* order `σ + 1`; the dissipation order is half a power of `P.s` higher and
is not reachable from it by monotonicity in the order (which runs the wrong way — the weight
*grows* with the order). What supplies it is
`Limit.weightedCoeffSq_ne_top_of_everyRadius`, item C1 at a free order **and at the single exponent
`P.s`**, from the same every-radius Gevrey envelope `habs_of_solution` reads.

Regime: `Set.Ici (0 : ℝ)` and the truncated multi-index range, which is
`Limit.forcingPre_of_solution`'s own. Every `d`, every `P`, every coefficient family carrying a
per-`(t, α)` Gevrey envelope at every radius at the exponent `P.s`.

Faithfulness: exact. -/
theorem hfinD_of_solution (P : LDParameters d) (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hgev : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      GevBoundEveryRadius P.s (A t α)) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
        (mixedCoeffUncurry (A t α)) ≠ ⊤ := by
  intro t ht α hα
  exact weightedCoeffSq_ne_top_of_everyRadius P (r := P.sigma + P.s / 2 + 1)
    (lam_pos P t).le (hgev t ht α hα)

end

end Limit

end LandauDamping
