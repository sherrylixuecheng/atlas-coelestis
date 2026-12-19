import LandauDamping.Limit.Existence.MomentRhsLip
import LandauDamping.Limit.CauchyRepair.DiffFamily

/-!
# P20b Layer I2 — the identification: `∂_η^β` of the `α = 0` vector field is its `β`-th moment

Blueprint item 12, and it is the whole of what `DEC-P20-moment-construction` called *the
identification*. Both halves are already landed at every multi-index — that is the packet's §0.2
measurement — so this module is their composition:

* the **background** half is `Limit.gradVComm_of_reg_field` (P20 Layer A,
  `Existence/FiniteMode.lean`);
* the **quadratic** half is `Limit.iteratedCoordDerivX_regQuad_momentOf` (P20 Layer E,
  `Existence/Interchange.lean`);
* and `Limit.iteratedCoordDerivX_sub_fun` / `Limit.iteratedCoordDerivX_complex_const_mul` split
  the difference of the two, which is where the two `ContDiff ℝ ∞` hypotheses are spent
  (`iteratedCoordDerivX` is total, so linearity is not free).

Nothing here is per-index work.

## The binder trap this module is written around

⚠ The landed `Limit.iteratedCoordDerivX_regQuad_momentOf` binds its **sample time** as `(t r : ℝ)`
— an `r` that is *not* the window radius. Every Layer I5–I7 declaration of this packet carries a
window radius also called `r`, so the two collide at every call site. The sample time is therefore
called
`u` here, and the landed lemma's `r` slot is passed **positionally**. Blueprint risk **R-A0b**.

## Interval and regime

Every `d`, every `0 < ε`, every `W`, every real `t` (the instant the vector field is evaluated at)
and every real `u` (the instant the generating field is sampled at) — the two are unrelated and
neither is a base time; both sides are evaluated at one instant. Every multi-index, every mode.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile` / `def:P15-eqn`
(`:257–279`): the assertion that `regProfileRhs … β` *is* the `β`-th velocity moment of
`regProfileRhsZero`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Two smoothness helpers the split needs -/

/-- **The equilibrium's zeroth velocity-gradient fibre is `C^∞` whenever the equilibrium's is.**

`gradVCoeff f0 0 j = i·η_j·f⁰_0` — the remainder's coefficient `(0 : ℂ)` kills the second summand —
so the fibre is a polynomial times the datum's fibre. Extracted from the landed
`Limit.gradVComm_of_reg_field`'s internal `hgreg`, which is not exported and is needed again by
Layer I4's hypothesis package.

Faithfulness: exact (helper). -/
theorem contDiff_gradVCoeff_zero_fibre {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0reg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => f0 0 m (xToEuclidean ζ)))
    (j : Fin d) (m : LatticeVec d) :
    ContDiff ℝ ∞ (fun ζ : X d => gradVCoeff f0 0 j m (xToEuclidean ζ)) := by
  have hzero : ∀ (m' : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      gradVCoeff f0 0 j m' η = Complex.I * ((η j : ℝ) : ℂ) * f0 0 m' η := by
    intro m' η
    rw [gradVCoeff_apply]
    simp
  have hproj : ContDiff ℝ ∞ (fun ζ : X d => ((ζ j : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin d => ℝ) j)
  have heq : (fun ζ : X d => gradVCoeff f0 0 j m (xToEuclidean ζ))
      = fun ζ : X d => Complex.I * ((ζ j : ℝ) : ℂ) * f0 0 m (xToEuclidean ζ) := by
    funext ζ
    rw [hzero m (xToEuclidean ζ)]
    rfl
  rw [heq]
  exact ((contDiff_const (c := Complex.I)).mul hproj).mul (hf0reg m)

/-- **The background term's velocity fibre is `C^∞` whenever the sheared family's fibres are.**

`Limit.contDiff_shearDot_reg_fibre` is the same statement for the *specific* family
`𝒟ₜ S_ε c`; the background term shears the equilibrium's velocity gradient instead, so the family
is a parameter here. `Π_ε`'s finite mode support turns the shear into a `Finset` sum and each
summand is a constant times a translate.

Faithfulness: exact (helper). -/
theorem contDiff_regBg_fibre {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ) (t : ℝ)
    (b : MixedCoeffField d d) (g : Fin d → MixedCoeffField d d)
    (hg : ∀ (j : Fin d) (m : LatticeVec d),
      ContDiff ℝ ∞ (fun ζ : X d => g j m (xToEuclidean ζ)))
    (m : LatticeVec d) :
    ContDiff ℝ ∞ (fun ζ : X d => regBg ε W t b g m (xToEuclidean ζ)) := by
  classical
  have heq : (fun ζ : X d => regBg ε W t b g m (xToEuclidean ζ))
      = fun ζ : X d => ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
          fieldCoeff ε W b t l j
            * g j (m - l) (xToEuclidean ζ - t • latticeToEuclidean l) := by
    funext ζ
    rw [regBg]
    exact shearDot_eq_finsetSum_of_support t (regModes (d := d) hε) (fieldCoeff ε W b t)
      (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W b t hl j) g m (xToEuclidean ζ)
  rw [heq]
  refine ContDiff.sum fun l _ => ContDiff.sum fun j _ => ?_
  exact (contDiff_const (c := fieldCoeff ε W b t l j)).mul
    (contDiff_shift_fibre (hg j (m - l)) (t • latticeToEuclidean l))

/-- **The `α = 0` vector field's velocity fibre is `C^∞` whenever the datum's is.**

Both terms: the background by `Limit.contDiff_regBg_fibre` at
`Limit.contDiff_gradVCoeff_zero_fibre`, the quadratic by the landed
`Limit.contDiff_shearDot_reg_fibre` under the outer `S_ε`
(`Limit.contDiff_Seps_fiber`). This is one of the three conjuncts of Layer I4's hypothesis package.

Faithfulness: exact (helper). -/
theorem contDiff_regProfileRhsZero_fibre {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ) (t : ℝ)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0reg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => f0 0 m (xToEuclidean ζ)))
    (b : MixedCoeffField d d)
    (hbreg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => b m (xToEuclidean ζ)))
    (k : LatticeVec d) :
    ContDiff ℝ ∞ (fun ζ : X d => regProfileRhsZero ε W f0 t b k (xToEuclidean ζ)) := by
  have hA : ContDiff ℝ ∞ (fun ζ : X d => regBg ε W t b (gradVCoeff f0 0) k (xToEuclidean ζ)) :=
    contDiff_regBg_fibre hε W t b (gradVCoeff f0 0)
      (fun j m => contDiff_gradVCoeff_zero_fibre hf0reg j m) k
  have hB : ContDiff ℝ ∞ (fun ζ : X d => regQuad ε W t b k (xToEuclidean ζ)) :=
    contDiff_Seps_fiber ε (shearDot t (fieldCoeff ε W b t) (dtMul t (Seps ε b))) k
      (contDiff_shearDot_reg_fibre hε W t b hbreg k)
  have hfun : (fun ζ : X d => regProfileRhsZero ε W f0 t b k (xToEuclidean ζ))
      = fun ζ : X d => regBg ε W t b (gradVCoeff f0 0) k (xToEuclidean ζ) * (-1 : ℂ)
          + regQuad ε W t b k (xToEuclidean ζ) * (-1 : ℂ) := by
    funext ζ
    rw [regProfileRhsZero_apply]
    ring
  rw [hfun]
  exact (hA.mul contDiff_const).add (hB.mul contDiff_const)

/-! ## Item 12 — the identification -/

/-- **Blueprint item 12 — `∂_η^β` of `eq:reg-profile`'s `α = 0` vector field is `i^{|β|}` times its
`β`-th moment form.**

    ∂_η^β ( R_ε[f⁰](t, c_u)_0 )(k, ·) = i^{|β|} · R_ε[f⁰](t, momentOf c u)_β (k, ·) .

This is the identification `DEC-P20-moment-construction` asked for, and it is a **composition**: the
background half is `Limit.gradVComm_of_reg_field` (landed at every `β` since P20 Layer A), the
quadratic half is `Limit.iteratedCoordDerivX_regQuad_momentOf` (landed at every `β` since P20 Layer
E), and the difference splits because both terms' fibres are `C^∞`.

⚠ The sample time is called `u`, not `r`: see the module docstring (risk R-A0b).

Faithfulness: exact, conditional on the two `ContDiff ℝ ∞` hypotheses, which are standing data in
this development (GATE P20b-B) and are genuinely needed because
`CoordSobolev.iteratedCoordDerivX` is total. -/
theorem iteratedCoordDerivX_regProfileRhsZero_momentOf {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) (t u : ℝ) (c : ℝ → MixedCoeffField d d)
    (hcreg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => c u m (xToEuclidean ζ)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : IsVelocityMomentFamily f0)
    (hf0reg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => f0 0 m (xToEuclidean ζ)))
    (β : Fin d → ℕ) (k : LatticeVec d) :
    CoordSobolev.iteratedCoordDerivX β
        (fun ζ : X d => regProfileRhsZero ε W f0 t (c u) k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I ^ (∑ i, β i)
          * regProfileRhs ε W f0 t (momentOf c u) β k (xToEuclidean ζ) := by
  have hA : ContDiff ℝ ∞
      (fun ζ : X d => regBg ε W t (c u) (gradVCoeff f0 0) k (xToEuclidean ζ)) :=
    contDiff_regBg_fibre hε W t (c u) (gradVCoeff f0 0)
      (fun j m => contDiff_gradVCoeff_zero_fibre hf0reg j m) k
  have hB : ContDiff ℝ ∞ (fun ζ : X d => regQuad ε W t (c u) k (xToEuclidean ζ)) :=
    contDiff_Seps_fiber ε (shearDot t (fieldCoeff ε W (c u) t) (dtMul t (Seps ε (c u)))) k
      (contDiff_shearDot_reg_fibre hε W t (c u) hcreg k)
  have hAd : CoordSobolev.iteratedCoordDerivX β
        (fun ζ : X d => regBg ε W t (c u) (gradVCoeff f0 0) k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I ^ (∑ i, β i)
          * regBg ε W t (c u) (gradVCoeff f0 β) k (xToEuclidean ζ) :=
    gradVComm_of_reg_field hε W t (c u) hf0 hf0reg β k
  have hBd : CoordSobolev.iteratedCoordDerivX β
        (fun ζ : X d => regQuad ε W t (c u) k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I ^ (∑ i, β i)
          * regQuadMoment ε W t (momentOf c u) β k (xToEuclidean ζ) :=
    iteratedCoordDerivX_regQuad_momentOf hε W t u c hcreg β k
  -- `iteratedCoordDerivX_sub_fun` and `iteratedCoordDerivX_complex_const_mul` are stated at the
  -- codomain `ℂ`, so their `-` and `*` are `Complex`'s own and `rw` fires. The general-target
  -- `iteratedCoordDerivX_add_fun` does **not** rewrite here: at `F := ℂ` its `+` carries the
  -- `NormedAddCommGroup ℂ` action rather than `Complex.instAdd` (`AGENTS.md`, the
  -- general-normed-space bullet).
  have hfun : (fun ζ : X d => regProfileRhsZero ε W f0 t (c u) k (xToEuclidean ζ))
      = fun ζ : X d => (-1 : ℂ) * regBg ε W t (c u) (gradVCoeff f0 0) k (xToEuclidean ζ)
          - regQuad ε W t (c u) k (xToEuclidean ζ) := by
    funext ζ
    rw [regProfileRhsZero_apply]
    ring
  rw [hfun, iteratedCoordDerivX_sub_fun β ((contDiff_const (c := (-1 : ℂ))).mul hA) hB,
    iteratedCoordDerivX_complex_const_mul β (-1 : ℂ) hA, hAd, hBd]
  funext ζ
  rw [regProfileRhs_apply, momentOf_zero]
  ring

end

end Limit

end LandauDamping
