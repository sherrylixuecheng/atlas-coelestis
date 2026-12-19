import LandauDamping.Limit.Existence.MomentRhs

/-!
# P20b Layer I2 — the difference (Lipschitz) form of the per-order closure table

Blueprint item 11. `Limit/Existence/EnvelopeLipschitz.lean` supplies the difference form at the
multi-index `α = 0`; this module supplies it at **every** `α`, which is what the graded Picard
telescope of Layer I5 contracts with.

## Three legs, not five

Blueprint risk **R-A2** feared a five-leg telescope, because `sepsMoment` and `dtMoment` each move
between the two data. Measured: they do not add legs, because both are **linear** in the family
(`Limit.sepsMoment_sub_fun`, `Limit.dtMoment_sub`), so the two inner operators pass a difference
straight through and what remains is the *bilinear* telescope of the shear product, which has two
legs (`Limit.shearDot_bilinear_telescope_of_support`) — plus one for the background term. So:

* **background** — linear in the datum, so the difference form is the ball estimate at the
  difference: the landed `Limit.envBound_regBg_sub` at `g := gradVCoeff f0 α` with item 6;
* **quadratic, leg 1** — the field at `b_0` against the *differenced* streaming family;
* **quadratic, leg 2** — the *differenced* field against the streaming family at `b'`.

The landed five-term display `Limit.regQuadMoment_sub_regQuadMoment` is **not** used: it needs
`FieldTrace.MixedCoeffL2` and five `Summable` hypotheses, none of which an envelope-only class
carries, and it varies `ε` as well as the datum. On `Π_ε`'s finite mode support the two-leg
telescope is an identity between finite sums and needs no summability at all — the same saving
`Limit/Existence/EnvelopeLipschitz.lean` records at `α = 0`.

## Divergence from the blueprint's item text, disclosed

Blueprint item 11 writes the bound as `rhsMomentLipConst … α * Sd (∑ j, α j)`, i.e. with the
difference budget factored out. That product shape is **not** available at general `α` without
assuming the difference budget monotone in the order: the Leibniz sums read `Sd` at every order
`≤ |α|`, not only at `|α|`. The conclusion here is therefore stated with the honest constant

    rhsMomentLipConst … α
      = Σ_ε(q0,T)·C_W·S_δ(0)·(1+|α|)·S_{f⁰}(|α|)          (background)
        + Q(α; S_0, S_δ, R_δ) + Q(α; S_δ(0), S', R') ,     (the two quadratic legs)

which is **linear** in `S_δ` in each leg — that linearity is all the contraction of Layer I5 needs,
and Layer I3's collapse produces the product form from it in one step under the monotonicity it
already assumes. No source label is attached to item 11, so this is a helper's shape, not a
weakening of a source statement.

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every `t` with `|t| ≤ T` (**absolute** role), every `W`
with `C_W > 0` and `γ ≥ 1`, every multi-index. The two fibrewise-measurability packages are on the
**zeroth** moments only, because that is the only slot the field factor `𝓕_ε` reads.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile` / `def:P15-eqn`
(`:257–279`) — the difference form of the closure statement, at every velocity moment.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-- **The Lipschitz constant of `eq:reg-profile`'s right-hand side at order `α`.**

The background term at the differenced datum plus the two legs of the quadratic term's bilinear
telescope. `Sd` is the difference budget, `Sp` the second field's own budget, and `Rd`/`Rp` the
one-step-lower parameters `Limit.dtSepsMomentEnv` takes for each.

Faithfulness: exact (a definition). -/
def rhsMomentLipConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 T C_W S0 : ℝ) (Sf0 : ℕ → ℝ)
    (Sd Sp Rd Rp : (Fin d → ℕ) → ℝ) (α : Fin d → ℕ) : ℝ :=
  shearEnvConst d hε q0 T * (C_W * Sd 0 * ((1 + ((∑ j, α j : ℕ) : ℝ)) * Sf0 (∑ j, α j)))
    + (regQuadMomentEnv d hε q0 T C_W S0 Sd Rd α
      + regQuadMomentEnv d hε q0 T C_W (Sd 0) Sp Rp α)

theorem rhsMomentLipConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 T C_W S0 : ℝ} {Sf0 : ℕ → ℝ}
    (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hS0 : 0 ≤ S0) (hSf0 : ∀ n, 0 ≤ Sf0 n)
    {Sd Sp Rd Rp : (Fin d → ℕ) → ℝ} (hSd : ∀ γ, 0 ≤ Sd γ) (hSp : ∀ γ, 0 ≤ Sp γ)
    (hRd : ∀ γ, 0 ≤ Rd γ) (hRp : ∀ γ, 0 ≤ Rp γ) (α : Fin d → ℕ) :
    0 ≤ rhsMomentLipConst d hε q0 T C_W S0 Sf0 Sd Sp Rd Rp α := by
  rw [rhsMomentLipConst]
  refine add_nonneg ?_ (add_nonneg (regQuadMomentEnv_nonneg d hε hT hCW hS0 hSd hRd α)
    (regQuadMomentEnv_nonneg d hε hT hCW (hSd 0) hSp hRp α))
  refine mul_nonneg (shearEnvConst_nonneg d hε q0 T) (mul_nonneg (mul_nonneg hCW (hSd 0)) ?_)
  have h1 : (0 : ℝ) ≤ 1 + ((∑ j, α j : ℕ) : ℝ) := by positivity
  exact mul_nonneg h1 (hSf0 _)

/-- **Blueprint item 11: `heqn`'s right-hand side is Lipschitz in the moment family, at every
order.**

    ⟨k,η⟩^{q0}‖R_ε[f⁰](t, b)_α (k,η) − R_ε[f⁰](t, b')_α (k,η)‖ ≤ L(α) ,

with `L(α)` **linear** in the difference budget `S_δ` in each of its three legs. This is the
contraction's engine at index `α`; see the module docstring for why there are three legs and not
five, and for the disclosed shape of `L(α)`.

Faithfulness: exact. -/
theorem envBound_regProfileRhs_sub {ε q0 S0 t T C_W gamma : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (htT : |t| ≤ T) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {Sf0 : ℕ → ℝ} {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hmono : Monotone Sf0)
    (hf0 : ∀ α : Fin d → ℕ, EnvBound (q0 + 1) (Sf0 (∑ j, α j)) (f0 α))
    {Sd Sp Rd Rp : (Fin d → ℕ) → ℝ} {b b' : (Fin d → ℕ) → MixedCoeffField d d}
    (hb0 : EnvBound q0 S0 (b 0)) (hb' : ∀ β, EnvBound q0 (Sp β) (b' β))
    (hd : ∀ β, EnvBound q0 (Sd β) (b β - b' β))
    (hmeas : ∀ k : LatticeVec d,
      AEStronglyMeasurable (b 0 k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hmeas' : ∀ k : LatticeVec d,
      AEStronglyMeasurable (b' 0 k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hRd0 : ∀ γ, 0 ≤ Rd γ)
    (hRd : ∀ (γ : Fin d → ℕ) (i : Fin d), γ i ≠ 0 → sepsMomentEnv d (γ - Pi.single i 1) Sd ≤ Rd γ)
    (hRp0 : ∀ γ, 0 ≤ Rp γ)
    (hRp : ∀ (γ : Fin d → ℕ) (i : Fin d), γ i ≠ 0 → sepsMomentEnv d (γ - Pi.single i 1) Sp ≤ Rp γ)
    (α : Fin d → ℕ) :
    EnvBound q0 (rhsMomentLipConst d hε q0 T C_W S0 Sf0 Sd Sp Rd Rp α)
      (fun k η => regProfileRhs ε W f0 t b α k η - regProfileRhs ε W f0 t b' α k η) := by
  classical
  have hT0 : (0 : ℝ) ≤ T := le_trans (abs_nonneg t) htT
  have hS0' : (0 : ℝ) ≤ S0 := hb0.nonneg
  have hSdnn : ∀ γ : Fin d → ℕ, 0 ≤ Sd γ := fun γ => (hd γ).nonneg
  have hSpnn : ∀ γ : Fin d → ℕ, 0 ≤ Sp γ := fun γ => (hb' γ).nonneg
  -- the background leg: linear in the datum
  have hSg0 : (0 : ℝ) ≤ (1 + ((∑ j, α j : ℕ) : ℝ)) * Sf0 (∑ j, α j) := by
    have h := (hf0 α).nonneg
    have h1 : (0 : ℝ) ≤ 1 + ((∑ j, α j : ℕ) : ℝ) := by positivity
    exact mul_nonneg h1 h
  have hbg := envBound_regBg_sub (t := t) hε hq0 htT hSg0 hCW hgam W hW hb0 (hb' 0) (hd 0)
    hmeas hmeas' (gradVCoeff f0 α) (fun j => envBound_gradVCoeff hmono hf0 α j)
  -- the two inner operators are linear, so the differenced streaming family is the family of the
  -- differenced data
  have hinner : ∀ β : Fin d → ℕ,
      (fun (j : Fin d) (m : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)) =>
          dtMoment t (sepsMoment ε b) β j m ξ - dtMoment t (sepsMoment ε b') β j m ξ)
        = dtMoment t (sepsMoment ε (b - b')) β := by
    intro β
    funext j m ξ
    rw [sepsMoment_sub_fun, dtMoment_sub]
    rfl
  -- quadratic leg 1
  have hleg1 : ∀ β : Fin d → ℕ,
      EnvBound q0
        (shearEnvConst d hε q0 T * (C_W * S0 * dtSepsMomentEnv d T ε β Sd (Rd β)))
        (shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε (b - b')) β)) := by
    intro β
    exact envBound_shearDot_of_support hε hq0 (mul_nonneg hCW.le hS0')
      (dtSepsMomentEnv_nonneg d hε hT0 β hSdnn (hRd0 β)) htT (fieldCoeff ε W (b 0) t)
      (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W (b 0) t hl j)
      (fun l j => norm_fieldCoeff_le_of_envBound hε hq0 hCW hgam W hW hb0 t l j)
      (dtMoment t (sepsMoment ε (b - b')) β)
      (fun j => envBound_dtMoment_sepsMoment_lower hε htT hd β j (hRd0 β)
        (fun i hi => hRd β i hi))
  -- quadratic leg 2
  have hleg2 : ∀ β : Fin d → ℕ,
      EnvBound q0
        (shearEnvConst d hε q0 T * (C_W * Sd 0 * dtSepsMomentEnv d T ε β Sp (Rp β)))
        (shearDot t (fun l j => fieldCoeff ε W (b 0) t l j - fieldCoeff ε W (b' 0) t l j)
          (dtMoment t (sepsMoment ε b') β)) := by
    intro β
    refine envBound_shearDot_of_support hε hq0 (mul_nonneg hCW.le (hSdnn 0))
      (dtSepsMomentEnv_nonneg d hε hT0 β hSpnn (hRp0 β)) htT
      (fun l j => fieldCoeff ε W (b 0) t l j - fieldCoeff ε W (b' 0) t l j) ?_ ?_
      (dtMoment t (sepsMoment ε b') β)
      (fun j => envBound_dtMoment_sepsMoment_lower hε htT hb' β j (hRp0 β)
        (fun i hi => hRp β i hi))
    · intro l hl j
      have h1 := fieldCoeff_eq_zero_of_not_mem_regModes hε W (b 0) t hl j
      have h2 := fieldCoeff_eq_zero_of_not_mem_regModes hε W (b' 0) t hl j
      change fieldCoeff ε W (b 0) t l j - fieldCoeff ε W (b' 0) t l j = 0
      rw [h1, h2, sub_zero]
    · intro l j
      exact norm_fieldCoeff_sub_le_of_envBound hε hq0 hCW hgam W hW hb0 (hb' 0) (hd 0)
        hmeas hmeas' t l j
  -- the two-leg bilinear telescope, at each Leibniz index
  have htel : ∀ (β : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε (b - b')) β) k η
          + shearDot t (fun l j => fieldCoeff ε W (b 0) t l j - fieldCoeff ε W (b' 0) t l j)
              (dtMoment t (sepsMoment ε b') β) k η
        = shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε b) β) k η
          - shearDot t (fieldCoeff ε W (b' 0) t) (dtMoment t (sepsMoment ε b') β) k η := by
    intro β k η
    rw [← hinner β]
    exact (shearDot_bilinear_telescope_of_support t (regModes (d := d) hε)
      (fieldCoeff ε W (b 0) t) (fieldCoeff ε W (b' 0) t)
      (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W (b 0) t hl j)
      (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W (b' 0) t hl j)
      (dtMoment t (sepsMoment ε b) β) (dtMoment t (sepsMoment ε b') β) k η).symm
  -- the quadratic difference, in the envelope
  have hquad := envBound_sepsMoment hε (fun β => (hleg1 β).add (hleg2 β)) α
  have hqdiff : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      sepsMoment ε
          (fun β => fun (k' : LatticeVec d) (η' : EuclideanSpace ℝ (Fin d)) =>
            shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε (b - b')) β) k' η'
              + shearDot t
                  (fun l j => fieldCoeff ε W (b 0) t l j - fieldCoeff ε W (b' 0) t l j)
                  (dtMoment t (sepsMoment ε b') β) k' η') α k η
        = regQuadMoment ε W t b α k η - regQuadMoment ε W t b' α k η := by
    intro k η
    rw [regQuadMoment, regQuadMoment]
    exact sepsMoment_sub_of_pointwise ε _ _ _ α k η fun β => htel β k η
  -- assemble
  intro k η
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hquadk : mixedBracket k η ^ q0
        * ‖regQuadMoment ε W t b α k η - regQuadMoment ε W t b' α k η‖
      ≤ regQuadMomentEnv d hε q0 T C_W S0 Sd Rd α
        + regQuadMomentEnv d hε q0 T C_W (Sd 0) Sp Rp α := by
    have h := hquad k η
    rw [hqdiff k η] at h
    refine le_trans h (le_of_eq ?_)
    rw [regQuadMomentEnv, regQuadMomentEnv, ← sepsMomentEnv_add]
  have hval : regProfileRhs ε W f0 t b α k η - regProfileRhs ε W f0 t b' α k η
      = -(regBg ε W t (b 0) (gradVCoeff f0 α) k η
            - regBg ε W t (b' 0) (gradVCoeff f0 α) k η)
        - (regQuadMoment ε W t b α k η - regQuadMoment ε W t b' α k η) := by
    rw [regProfileRhs_apply, regProfileRhs_apply]
    ring
  change mixedBracket k η ^ q0
      * ‖regProfileRhs ε W f0 t b α k η - regProfileRhs ε W f0 t b' α k η‖
    ≤ rhsMomentLipConst d hε q0 T C_W S0 Sf0 Sd Sp Rd Rp α
  rw [hval, rhsMomentLipConst]
  calc mixedBracket k η ^ q0
        * ‖-(regBg ε W t (b 0) (gradVCoeff f0 α) k η
              - regBg ε W t (b' 0) (gradVCoeff f0 α) k η)
            - (regQuadMoment ε W t b α k η - regQuadMoment ε W t b' α k η)‖
      ≤ mixedBracket k η ^ q0
          * (‖regBg ε W t (b 0) (gradVCoeff f0 α) k η
                - regBg ε W t (b' 0) (gradVCoeff f0 α) k η‖
            + ‖regQuadMoment ε W t b α k η - regQuadMoment ε W t b' α k η‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hw0
        refine le_trans (norm_sub_le _ _) ?_
        rw [norm_neg]
    _ = mixedBracket k η ^ q0
            * ‖regBg ε W t (b 0) (gradVCoeff f0 α) k η
                - regBg ε W t (b' 0) (gradVCoeff f0 α) k η‖
          + mixedBracket k η ^ q0
            * ‖regQuadMoment ε W t b α k η - regQuadMoment ε W t b' α k η‖ := by ring
    _ ≤ shearEnvConst d hε q0 T
            * (C_W * Sd 0 * ((1 + ((∑ j, α j : ℕ) : ℝ)) * Sf0 (∑ j, α j)))
          + (regQuadMomentEnv d hε q0 T C_W S0 Sd Rd α
            + regQuadMomentEnv d hε q0 T C_W (Sd 0) Sp Rp α) :=
        add_le_add (hbg k η) hquadk

end

end Limit

end LandauDamping
