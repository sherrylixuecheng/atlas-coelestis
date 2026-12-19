import LandauDamping.Limit.Profile.VolterraIntegrability
import LandauDamping.Gevrey.Density.BootstrapImprovement.Regions

/-!
# P23 Layer I item I1 — `Limit.profileHnl` *is* `Density.Hnl`

Blueprint item I1 of `_formalization/p23_globaldata_assembly.blueprint.md` §4. One idea: the
nonlinear source term that `Limit/Profile/Volterra.lean` produces from the regularized profile
equation is, character for character, the nonlinear source term that the P13 density tree splits
into `T_HL + T_nl`. Nothing else lives here.

## The four-factor match, one `have` at a time

`Limit/Profile/Volterra.lean`'s own module docstring (`:17–36`) states the standing rule for this
seam and it is repeated here because this is the *second* occurrence of it: the two `ℓ`-summands are
products of four factors, each written in a different landed spelling, every one of which is a
`rfl`-or-`ring` reconciliation **individually**. A sign error in one factor would be absorbed by
`ring` on the aggregate and produce a true-but-different identity that `Density.Hnl_eq_THL_add_Tnl`
would then happily consume. So they are matched one at a time:

| `Limit.regQuad_apply`'s spelling | `Density.nlSummand`'s spelling |
|---|---|
| `∑ j, … * …` | `Density.cdot x y = ∑ j, x j * y j` — deliberately **not** `inner` |
| `FieldTrace.fieldCoeff ε W (b τ) τ ℓ j` | `CylinderFourier.fieldSymbol W (ρ̂ τ) ℓ j` |
| `Nonlinear.dtSymbol τ k ξ j` | `((Complex.I : ℂ) • Density.cvec (ξ − τ·k)) j` |
| `σ_ε(k−ℓ, ξ−τ·ℓ) · b τ (k−ℓ) (ξ−τ·ℓ)` | the same, on the nose |

`Density.cdot` is not `inner` precisely so that nothing conjugates at this seam. The two sides do
carry the `j`-sum's two factors in the **opposite order**, which is the one place a `mul_comm` is
spent, inside the summand and nowhere else.

## Punctured versus full lattice sum

`Density.Hnl` sums over `ℓ ∈ ℤ^d ∖ {0}`; `Limit.regQuad` (through `Limit.shearDot`) sums over the
whole lattice. The two are the same number **unconditionally** — no summability, no `0 < ε`, no
finite support: the `ℓ = 0` summand carries `Ê_ε(τ,0) = 0` as a factor
(`FieldTrace.fieldCoeff_zero`, whose `k_j` prefactor vanishes there with no hypothesis), so the
punctured sum is `tsum_subtype_eq_of_support_subset` at the support inclusion. This is why
`Limit.shearDot_reg_eq_finsetSum` — which the blueprint lists as a dependency — is **not** used:
the `ξ`-integral never has to cross the lattice sum, because the sum sits inside the `ξ`-integral on
*both* sides.

## Interval and regime

`0 ≤ t`; every `ε` (no sign condition is used), every `d`, every kernel symbol `W`, every mode `k`,
every coefficient family. The forward restriction is the source's own: `prop:P11-volterra-flat`
defines `H^{nl}` "for `t ∈ [0,T]`" (`P11_density_source_easy_terms_pedantic.tex:2168`), and it is
where the two spellings genuinely differ — `Limit.profileHnl` integrates over `0..t` as an
`intervalIntegral` while `Density.Hnl` integrates over the set `Set.Ioc 0 t`, and at `t < 0` the
first is `−∫_{Ioc t 0}` while the second is the integral over the empty set.

## Source

`IntakeTex/P11_density_source_easy_terms_pedantic.tex`, `eq:P11-Hnl-flat` (`:2177`), the second
display of `prop:P11-volterra-flat`.

## Main theorems

* `nlSummand_eq_regQuad_term` — the four-factor match, at one lattice mode.
* `tsum_nlSummand_eq_tsum_regQuad_term` — the punctured sum is the full sum.
* `Pieps_mul_thetaepsHeat_mul_regQuad_eq` — the `ξ`-integrands agree, with `Π_ε` moved inside.
* `profileHnl_eq_Hnl` — **I1**, `eq:P11-Hnl-flat`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The four-factor match at one lattice mode -/

/-- **I1, factor by factor.** `Density.nlSummand`'s `ℓ`-summand is `Limit.regQuad_apply`'s, at the
density trace of the same coefficient family.

The four factors are matched in four separate `have`s (see the module docstring's table); `ring`
sees the product only after all four are aligned, and the only algebra it performs is the
commutation of the two factors inside the `j`-sum.

Faithfulness: exact — no hypothesis on `ε`, `W`, `b`, `τ`, `k`, `ξ` or `ℓ`. -/
theorem nlSummand_eq_regQuad_term (ε : ℝ) (W : LatticeVec d → ℂ)
    (b : ℝ → MixedCoeffField d d) (τ : ℝ) (k : LatticeVec d)
    (ξ : EuclideanSpace ℝ (Fin d)) (l : {l : LatticeVec d // l ≠ 0}) :
    Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l
      = (∑ j : Fin d, fieldCoeff ε W (b τ) τ l.1 j * Nonlinear.dtSymbol τ k ξ j)
          * ((sepsSymbol ε (k - l.1) (ξ - τ • latticeToEuclidean l.1) : ℝ) : ℂ)
          * b τ (k - l.1) (ξ - τ • latticeToEuclidean l.1) := by
  classical
  -- factor 1: the field symbol, with the density trace abstracted
  have h₁ : ∀ j : Fin d,
      CylinderFourier.fieldSymbol W (fun k' => densityTrace ε (b τ) τ k') l.1 j
        = fieldCoeff ε W (b τ) τ l.1 j := by
    intro j
    rw [CylinderFourier.fieldSymbol_apply, fieldCoeff_apply]
  -- factor 2: the complexified streaming symbol `i(ξ − τk)_j`
  have h₂ : ∀ j : Fin d,
      ((Complex.I : ℂ) • Density.cvec (ξ - τ • latticeToEuclidean k)) j
        = Nonlinear.dtSymbol τ k ξ j := by
    intro j
    rw [Nonlinear.dtSymbol_apply]
    simp only [PiLp.smul_apply, Density.cvec_apply, smul_eq_mul]
  -- the `j`-sum, with the two factors commuted and nothing else
  have hcd : Density.cdot ((Complex.I : ℂ) • Density.cvec (ξ - τ • latticeToEuclidean k))
        (CylinderFourier.fieldSymbol W (fun k' => densityTrace ε (b τ) τ k') l.1)
      = ∑ j : Fin d, fieldCoeff ε W (b τ) τ l.1 j * Nonlinear.dtSymbol τ k ξ j := by
    rw [Density.cdot]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h₁ j, h₂ j]
    ring
  -- factors 3 and 4 — the shifted Gaussian symbol and the shifted datum — are the same terms on
  -- the nose, which is what the `rfl` step below checks.
  calc Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l
      = Density.cdot ((Complex.I : ℂ) • Density.cvec (ξ - τ • latticeToEuclidean k))
            (CylinderFourier.fieldSymbol W (fun k' => densityTrace ε (b τ) τ k') l.1)
          * ((sepsSymbol ε (k - l.1) (ξ - τ • latticeToEuclidean l.1) : ℝ) : ℂ)
          * b τ (k - l.1) (ξ - τ • latticeToEuclidean l.1) := rfl
    _ = (∑ j : Fin d, fieldCoeff ε W (b τ) τ l.1 j * Nonlinear.dtSymbol τ k ξ j)
          * ((sepsSymbol ε (k - l.1) (ξ - τ • latticeToEuclidean l.1) : ℝ) : ℂ)
          * b τ (k - l.1) (ξ - τ • latticeToEuclidean l.1) := by rw [hcd]

/-- **The `ℓ = 0` summand of `Limit.regQuad_apply` vanishes**, so the full lattice sum and the
punctured one are the same number — with no summability hypothesis, because
`FieldTrace.fieldCoeff_zero` is unconditional.

Faithfulness: exact. -/
theorem tsum_nlSummand_eq_tsum_regQuad_term (ε : ℝ) (W : LatticeVec d → ℂ)
    (b : ℝ → MixedCoeffField d d) (τ : ℝ) (k : LatticeVec d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (∑' l : {l : LatticeVec d // l ≠ 0},
        Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l)
      = ∑' l : LatticeVec d,
          (∑ j : Fin d, fieldCoeff ε W (b τ) τ l j * Nonlinear.dtSymbol τ k ξ j)
            * ((sepsSymbol ε (k - l) (ξ - τ • latticeToEuclidean l) : ℝ) : ℂ)
            * b τ (k - l) (ξ - τ • latticeToEuclidean l) := by
  classical
  set F : LatticeVec d → ℂ := fun l =>
    (∑ j : Fin d, fieldCoeff ε W (b τ) τ l j * Nonlinear.dtSymbol τ k ξ j)
      * ((sepsSymbol ε (k - l) (ξ - τ • latticeToEuclidean l) : ℝ) : ℂ)
      * b τ (k - l) (ξ - τ • latticeToEuclidean l) with hF
  have hzero : F 0 = 0 := by
    have h : ∀ j : Fin d, fieldCoeff ε W (b τ) τ (0 : LatticeVec d) j = 0 :=
      fun j => congrFun (fieldCoeff_zero ε W (b τ) τ) j
    simp only [hF, h, zero_mul, Finset.sum_const_zero]
  have hsupp : Function.support F ⊆ {l : LatticeVec d | l ≠ 0} := by
    intro l hl
    refine Set.mem_setOf_eq ▸ fun h0 => hl ?_
    rw [h0]
    exact hzero
  calc (∑' l : {l : LatticeVec d // l ≠ 0},
          Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l)
      = ∑' l : {l : LatticeVec d // l ≠ 0}, F l.1 :=
        tsum_congr fun l => nlSummand_eq_regQuad_term ε W b τ k ξ l
    _ = ∑' l : LatticeVec d, F l := tsum_subtype_eq_of_support_subset hsupp

/-! ## The `ξ`-integrands -/

/-- **The two `ξ`-integrands agree**, with `Π_ε(k)` moved from outside the `ξ`-integral (where
`Limit.profileHnl` puts it, since it does not depend on `ξ`) to inside it (where
`Density.Hnl`'s outer regularizer `r k ξ = Π_ε(k)·σ_ε(k,ξ)` carries it).

Faithfulness: exact — pointwise in `(τ, ξ)`, no hypothesis. -/
theorem Pieps_mul_thetaepsHeat_mul_regQuad_eq (ε : ℝ) (W : LatticeVec d → ℂ)
    (b : ℝ → MixedCoeffField d d) (t τ : ℝ) (k : LatticeVec d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (Pieps ε k : ℂ)
        * ((thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * regQuad ε W τ (b τ) k ξ)
      = (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
          * ((Pieps ε k * sepsSymbol ε k ξ : ℝ) : ℂ)
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l := by
  rw [tsum_nlSummand_eq_tsum_regQuad_term ε W b τ k ξ, regQuad_apply]
  push_cast
  ring

/-! ## I1 -/

/-- **P23 item I1 — `eq:P11-Hnl-flat`.** The nonlinear source of the regularized profile equation
is the nonlinear source of the P13 density decomposition, at the flat outer regularizer
`r(k,ξ) = Π_ε(k)·σ_ε(k,ξ)` and the density trace `ρ̂_ε(τ,k) = densityTrace ε (S.a τ 0) τ k`.

    H^{nl}_ε(t,k) = −∫_{(0,t]} ∫ Θ_ε(tk−ξ)·Π_ε(k)σ_ε(k,ξ)·∑_{ℓ≠0} (ℓ-summand) dξ dτ .

⚠ **Four-factor seam.** See the module docstring: the summands are matched one factor at a time by
`nlSummand_eq_regQuad_term`, and `ring` is never shown the aggregate.

⚠ **Two departures from the blueprint's printed signature**, both recorded in
`DEC-P23-i1-forward-time`:

* `ht : 0 ≤ t` is **added**, and the statement is false without it — at `t < 0` the left side is
  `+∫_{Ioc t 0}` while the right side is the integral over the empty set. It is the source's own
  restriction (`prop:P11-volterra-flat` defines `H^{nl}` for `t ∈ [0,T]`,
  `P11_density_source_easy_terms_pedantic.tex:2168`), so the statement stays faithful to
  `eq:P11-Hnl-flat`.
* `hε : 0 < ε` and the integrability slot `hint` are **dropped**, not carried with a leading
  underscore: neither is used — the identity is an unconditional reassociation of two integrands
  plus `intervalIntegral.integral_of_le`, and the `ξ`-integral never crosses the lattice sum. P23
  item H4's precedent governs (`hmeas` "DROPPED, not carried … carrying it would weaken the
  theorem for nothing"), and here carrying `hint` would additionally oblige every consumer to
  manufacture a licence nothing consumes.

Faithfulness: exact. -/
theorem profileHnl_eq_Hnl (P : LDParameters d) {ε : ℝ}
    (W : LatticeVec d → ℂ) (S : RegProfileSolution P ε W) {t : ℝ} (ht : 0 ≤ t)
    (k : LatticeVec d) :
    profileHnl ε W S.a t k
      = Density.Hnl P ε W (fun τ k' => densityTrace ε (S.a τ 0) τ k') (fun τ => S.a τ 0)
          (fun k' ξ => ((Pieps ε k' * sepsSymbol ε k' ξ : ℝ) : ℂ)) t k := by
  classical
  -- the mode cutoff crosses the `ξ`-integral, and the integrands then agree pointwise
  have hstep : ∀ τ : ℝ,
      (Pieps ε k : ℂ) * ∫ ξ : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * regQuad ε W τ (S.a τ 0) k ξ
        = ∫ ξ : EuclideanSpace ℝ (Fin d),
            (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
              * ((Pieps ε k * sepsSymbol ε k ξ : ℝ) : ℂ)
              * ∑' l : {l : LatticeVec d // l ≠ 0},
                  Density.nlSummand ε W (fun s k' => densityTrace ε (S.a s 0) s k')
                    (fun s => S.a s 0) τ k ξ l := by
    intro τ
    have hcross : (Pieps ε k : ℂ) * ∫ ξ : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * regQuad ε W τ (S.a τ 0) k ξ
        = ∫ ξ : EuclideanSpace ℝ (Fin d), (Pieps ε k : ℂ)
            * ((thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
                * regQuad ε W τ (S.a τ 0) k ξ) :=
      (integral_const_mul (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        ((Pieps ε k : ℝ) : ℂ)
        (fun ξ => (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
          * regQuad ε W τ (S.a τ 0) k ξ)).symm
    rw [hcross]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
      Pieps_mul_thetaepsHeat_mul_regQuad_eq ε W (fun s => S.a s 0) t τ k ξ)
  simp only [profileHnl, Density.Hnl]
  rw [intervalIntegral_eq_setIntegral_Ioc ht]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun τ => hstep τ)

end

end Limit

end LandauDamping
