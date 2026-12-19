import LandauDamping.Limit.ClosureTable
import LandauDamping.Limit.Profile.AlgebraMoment

/-!
# P20 Layer A — the finite-mode toolkit for the regularized field

`FieldTrace.Pieps ε k = if latticeNorm k ≤ ε⁻¹ then 1 else 0` is a **sharp cut-off**, so
`FieldTrace.finite_support_Pieps` says its support is finite. `Jeps` carries `Pieps ε k` as an
outer factor, `densityTrace` is `Jeps` at `η = t·k`, and `fieldCoeff ε W a t k j` carries
`densityTrace ε a t k`. **Therefore the regularized field coefficient vanishes off a finite set of
lattice modes**, and every shear product against it is a finite sum.

That single observation does two things this development had priced as open work.

## 1. `ShearSummable` at the regularized field is unconditional

`Limit.ShearSummable` is what makes `Limit.shearDot`'s `tsum` the intended object rather than
Mathlib's junk value `0`, and `Limit/ClosureTable.lean` carries it as an explicit **input** at every
use, with the only landed discharge being at the zero field
(`Limit/CauchyRepair/UniqWitness.lean`). `Limit.shearSummable_reg` below discharges it at the
regularized field with **no hypothesis on the datum, on the sheared family, on the potential or on
the time** — only `0 < ε`. Register entry `MATH-P18-shearsummable-reg` priced this through an
`ℓ¹_k`-plus-fibrewise-`L²` route; that route is unnecessary here and the entry is restated to the
**unregularized** side, where `bareFieldCoeff` has no such support property and the difficulty is
real.

## 2. `GATE-E`'s term-by-term differentiation license is a theorem at every `ε > 0`

`Limit.isVelocityMomentFamily_regQuadMoment` and `Limit.iteratedCoordDerivX_regQuad` carry `hcomm`:
`∂_η^α` must pass the shear product's lattice `tsum` term by term. In general that is
differentiation of an infinite series and needs a locally uniform summable bound on the derivatives
(register entry `MATH-P10-shear-momentderiv`). At the regularized field the sum is **finite**, so
the license reduces to linearity of `iteratedCoordDerivX` over a `Finset.sum`
(`Limit.iteratedCoordDerivX_finset_sum`, new here) plus smoothness of each summand
(`Limit.contDiff_dtMul_fiber`, `Limit.contDiff_Seps_fiber`,
`FieldTrace.iteratedCoordDerivX_translation`). `Limit.regQuadComm_of_reg_field` and
`Limit.gradVComm_of_reg_field` are that discharge.

⚠ **Do not route any of this through `bareFieldCoeff`.** `Limit.fieldCoeff_eq_bareFieldCoeff` is
`rfl` at `bareFieldCoeff W (Jeps ε a) t`, so the two spellings are interconvertible for free — but
the finite support is a property of `Pieps`, i.e. of the *regularized* field only. A proof that
slips into the bare spelling loses it silently.

## Interval and regime

Every `d`, every `0 < ε`, every kernel symbol `W`, every real `t` (no sign condition), every
multi-index. Nothing in this module is an inequality and nothing in it mentions `LDParameters`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`: `eq:reg-profile` / `def:P15-eqn`
(`:257–279`), through the regularizer `Π_ε` of `def:P15-eqn`'s own mollification. The two
identification statements carry `GATE-E`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Item 1 — the field vanishes off `Π_ε`'s support -/

/-- **Item 1 — the regularized field coefficient vanishes wherever the mode cut-off does.**

`fieldCoeff ε W a t l j = −i·l_j·Ŵ(l)·densityTrace ε a t l` and `densityTrace ε a t l` is
`Jeps ε a l (t·l)`, whose outer factor is `Π_ε(l)`. So `Π_ε(l) = 0` kills the whole coefficient,
for every component `j`, every datum `a`, every time `t`.

Faithfulness: exact (helper). -/
theorem fieldCoeff_eq_zero_of_Pieps (ε : ℝ) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d) (t : ℝ) (l : LatticeVec d) (hl : Pieps ε l = 0) (j : Fin d) :
    fieldCoeff ε W a t l j = 0 := by
  rw [fieldCoeff_apply, densityTrace_def, Jeps_apply, hl]
  simp

/-! ## Item 2 — the field's mode support is finite -/

/-- **Item 2 — the regularized field has finite mode support.**

A subset of `Π_ε`'s support, which is finite by `FieldTrace.finite_support_Pieps`. Stated per
component `j`, though the containing finite set does not depend on `j` — that is what lets item 5
use a single `Finset` for the whole `Fin d`-indexed shear.

Faithfulness: exact (helper). -/
theorem finite_support_fieldCoeff {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d) (t : ℝ) (j : Fin d) :
    {l : LatticeVec d | fieldCoeff ε W a t l j ≠ 0}.Finite := by
  refine Set.Finite.subset (finite_support_Pieps (d := d) hε) ?_
  intro l hl
  simp only [Set.mem_setOf_eq] at hl ⊢
  intro hz
  exact hl (fieldCoeff_eq_zero_of_Pieps ε W a t l hz j)

/-! ## Item 3 — `ShearSummable` at the regularized field, unconditionally -/

/-- **Item 3 — every shear against the regularized field is lattice-summable, with no hypothesis
beyond `0 < ε`.**

The family `l ↦ 𝓕_ε[b](t,l)_j · u_j(k−l, η−t·l)` vanishes off the finite set
`{l | Π_ε(l) ≠ 0}`, so `summable_of_ne_finset_zero` applies.

**This discharges the `hshear`/`hshearG`/`hshearD` slot of all three landed Layer-D closure
statements (`Limit.xlowNorm_regBg_le`, `Limit.xlowNorm_regQuadMoment_le`,
`Limit.xlowNorm_regProfileRhs_le`) at every Picard iterate, for free.** Register entry
`MATH-P18-shearsummable-reg`, restated to the unregularized side.

Faithfulness: exact. -/
theorem shearSummable_reg {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (b : MixedCoeffField d d) (t : ℝ) (u : Fin d → MixedCoeffField d d) :
    ShearSummable t (fieldCoeff ε W b t) u := by
  classical
  intro k η j
  refine summable_of_ne_finset_zero
    (s := (finite_support_Pieps (d := d) hε).toFinset) ?_
  intro l hl
  have hz : Pieps ε l = 0 := by
    by_contra hne
    exact hl (Set.Finite.mem_toFinset _ |>.mpr hne)
  rw [fieldCoeff_eq_zero_of_Pieps ε W b t l hz j, zero_mul]

/-- **Item 4 — the `j`-summed summability**, which is the shape `Limit.shearTerm`-hypotheses of
`Limit/Profile/Algebra.lean`'s telescopes ask for.

Faithfulness: exact. -/
theorem summable_shearTerm_reg {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (b : MixedCoeffField d d) (t : ℝ) (u : Fin d → MixedCoeffField d d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    Summable (shearTerm t (fieldCoeff ε W b t) u k η) :=
  (shearSummable_reg hε W b t u).summable_shearTerm k η

/-! ## Item 5 — the shear against the regularized field is a `Finset` sum -/

/-- **Item 5 — the shear product against the regularized field is a finite sum.**

    (𝓕_ε[b](t)·u)(k, η) = Σ_{ℓ ∈ supp Π_ε} Σ_j 𝓕_ε[b](t,ℓ)_j · u_j(k−ℓ, η−t·ℓ) .

The `Finset` is `Π_ε`'s support and does **not** depend on `j`, `k`, `η` or `u`. This is the form
items 7 and 8 differentiate term by term.

Faithfulness: exact. -/
theorem shearDot_reg_eq_finsetSum {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (b : MixedCoeffField d d) (t : ℝ) (u : Fin d → MixedCoeffField d d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    shearDot t (fieldCoeff ε W b t) u k η
      = ∑ l ∈ (finite_support_Pieps (d := d) hε).toFinset, ∑ j : Fin d,
          fieldCoeff ε W b t l j * u j (k - l) (η - t • latticeToEuclidean l) := by
  classical
  rw [shearDot_apply]
  refine tsum_eq_sum ?_
  intro l hl
  have hz : Pieps ε l = 0 := by
    by_contra hne
    exact hl (Set.Finite.mem_toFinset _ |>.mpr hne)
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [fieldCoeff_eq_zero_of_Pieps ε W b t l hz j, zero_mul]

/-! ## Item 6 — `∂_x^α` over a `Finset` sum -/

/-- **Item 6 — `∂_x^α` is additive over a `Finset` sum of `C^∞` summands.**

    ∂_x^α ( Σ_{i ∈ s} f_i ) = Σ_{i ∈ s} ∂_x^α f_i .

`Finset.induction_on` off the binary `Limit.iteratedCoordDerivX_add_fun`, carrying `ContDiff` of
the partial sums (`ContDiff.sum`). **Absent from both repositories** — only the binary form and
`FieldTrace.iteratedCoordDerivX_clm` existed. The smoothness hypothesis is essential, not
cosmetic: `CoordSobolev.iteratedCoordDerivX` is total (`fderiv`'s junk value `0` off the
differentiable set), so the identity is false for general summands.

Promotion candidate, in `PROM-P10-coordderiv-linear`'s batch: the statement carries no
Landau-damping object. It cannot go to `AnalysisBase` as things stand, because
`CoordSobolev.iteratedCoordDerivX` is itself declared in this repository.

Faithfulness: exact (helper). -/
theorem iteratedCoordDerivX_finset_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (s : Finset ι) (f : ι → X d → F)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (α : Fin d → ℕ) :
    CoordSobolev.iteratedCoordDerivX α (fun x => ∑ i ∈ s, f i x)
      = fun x => ∑ i ∈ s, CoordSobolev.iteratedCoordDerivX α (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      funext x
      have hzero : CoordSobolev.iteratedCoordDerivX α (fun _ : X d => (0 : F)) x
          = (0 : F) := by
        have h := FieldTrace.iteratedCoordDerivX_clm (0 : F →L[ℝ] F)
          (contDiff_const (c := (0 : F))) α x
        simpa using h
      simpa using hzero
  | insert a s' ha ih =>
      have hfa : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a s')
      have hfs' : ∀ i ∈ s', ContDiff ℝ ∞ (f i) := fun i hi =>
        hf i (Finset.mem_insert_of_mem hi)
      have hsum : ContDiff ℝ ∞ (fun x : X d => ∑ i ∈ s', f i x) :=
        ContDiff.sum fun i hi => hfs' i hi
      have hpush := ih hfs'
      funext x
      have hstep : (fun x : X d => ∑ i ∈ insert a s', f i x)
          = fun x : X d => f a x + ∑ i ∈ s', f i x := by
        funext y
        rw [Finset.sum_insert ha]
      rw [hstep, congrFun (iteratedCoordDerivX_add_fun α hfa hsum) x, congrFun hpush x,
        Finset.sum_insert ha]

/-! ## Smoothness of a shifted fibre

`iteratedCoordDerivX` acts on the sup-normed `Geometry.X d`, and the shear's shifted argument is
`xToEuclidean ζ − t·ℓ`. Both statements below are pure re-chartings of the shift; they are the
bridge items 7 and 8 need in order to apply item 6. -/

/-- The shear's shifted argument, written as a translation **inside** `X d`. -/
theorem xToEuclidean_add_euclideanToX (v : EuclideanSpace ℝ (Fin d)) (ζ : X d) :
    xToEuclidean (ζ + euclideanToX (-v)) = xToEuclidean ζ - v := by
  have h : xToEuclidean (ζ + euclideanToX (-v))
      = xToEuclidean ζ + xToEuclidean (euclideanToX (-v)) := rfl
  rw [h, xToEuclidean_euclideanToX]
  abel

/-- **The shifted fibre of a `C^∞` fibre is `C^∞`.** Composition with the translation
`ζ ↦ ζ + euclideanToX (−v)` of `X d`. -/
theorem contDiff_shift_fibre {G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hG : ContDiff ℝ ∞ (fun ζ : X d => G (xToEuclidean ζ))) (v : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun ζ : X d => G (xToEuclidean ζ - v)) := by
  have hshift : (fun ζ : X d => G (xToEuclidean ζ - v))
      = fun ζ : X d => (fun z : X d => G (xToEuclidean z)) (ζ + euclideanToX (-v)) := by
    funext ζ
    change G (xToEuclidean ζ - v) = G (xToEuclidean (ζ + euclideanToX (-v)))
    rw [xToEuclidean_add_euclideanToX]
  rw [hshift]
  exact hG.comp (contDiff_id.add contDiff_const)

/-- **`∂_x^α` of a shifted fibre is the shifted `∂_x^α`.** The landed
`FieldTrace.iteratedCoordDerivX_translation`, re-charted through `xToEuclidean`. -/
theorem iteratedCoordDerivX_shift_fibre {G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hG : ContDiff ℝ ∞ (fun ζ : X d => G (xToEuclidean ζ))) (v : EuclideanSpace ℝ (Fin d))
    (α : Fin d → ℕ) (ζ : X d) :
    CoordSobolev.iteratedCoordDerivX α (fun z : X d => G (xToEuclidean z - v)) ζ
      = CoordSobolev.iteratedCoordDerivX α (fun z : X d => G (xToEuclidean z))
          (ζ + euclideanToX (-v)) := by
  have hshift : (fun z : X d => G (xToEuclidean z - v))
      = fun z : X d => (fun y : X d => G (xToEuclidean y)) (z + euclideanToX (-v)) := by
    funext z
    change G (xToEuclidean z - v) = G (xToEuclidean (z + euclideanToX (-v)))
    rw [xToEuclidean_add_euclideanToX]
  rw [hshift]
  exact congrFun (FieldTrace.iteratedCoordDerivX_translation α hG (euclideanToX (-v))) ζ

/-! ## Items 7 and 8 — `GATE-E`'s license, discharged at every `ε > 0` -/

/-- **The term-by-term differentiation license, at the regularized field.**

    ∂_η^α ( 𝓕_ε[b](t)·u )(k, ·) = Σ_ℓ Σ_j 𝓕_ε[b](t,ℓ)_j · ∂_η^α [ u_j(k−ℓ, · − t·ℓ) ] .

This is the general shape of the `hcomm` hypothesis carried by
`Limit.isVelocityMomentFamily_shearDot_dtMoment`, `Limit.isVelocityMomentFamily_regQuadMoment` and
`Limit.iteratedCoordDerivX_regQuad`. In general it is differentiation of an infinite series; **at
the regularized field the `ℓ`-sum is finite** (item 5), so it is item 6 applied twice — once over
`Π_ε`'s support and once over `Fin d` — with `Limit.iteratedCoordDerivX_complex_const_mul` taking
the field coefficient out of each summand.

The only hypothesis is smoothness of the sheared family's fibres, which is standing data in this
development (it is the `S3RegX` bundle's content) and is genuinely needed rather than cosmetic,
because `CoordSobolev.iteratedCoordDerivX` is total.

Faithfulness: exact — **this is `MATH-P10-shear-momentderiv`'s license, discharged for the
regularized field; the entry stays open for the unregularized side.** -/
theorem iteratedCoordDerivX_shearDot_reg {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (b : MixedCoeffField d d) (t : ℝ) (u : Fin d → MixedCoeffField d d)
    (hureg : ∀ (j : Fin d) (m : LatticeVec d),
      ContDiff ℝ ∞ (fun ζ : X d => u j m (xToEuclidean ζ)))
    (α : Fin d → ℕ) (k : LatticeVec d) :
    CoordSobolev.iteratedCoordDerivX α
        (fun ζ : X d => shearDot t (fieldCoeff ε W b t) u k (xToEuclidean ζ))
      = fun ζ : X d => ∑' l : LatticeVec d, ∑ j : Fin d,
          fieldCoeff ε W b t l j * CoordSobolev.iteratedCoordDerivX α
            (fun ζ' : X d => u j (k - l) (xToEuclidean ζ' - t • latticeToEuclidean l)) ζ := by
  classical
  have hshift : ∀ (l : LatticeVec d) (j : Fin d), ContDiff ℝ ∞
      (fun ζ : X d => u j (k - l) (xToEuclidean ζ - t • latticeToEuclidean l)) :=
    fun l j => contDiff_shift_fibre (hureg j (k - l)) (t • latticeToEuclidean l)
  have hterm : ∀ (l : LatticeVec d) (j : Fin d), ContDiff ℝ ∞
      (fun ζ : X d => fieldCoeff ε W b t l j
        * u j (k - l) (xToEuclidean ζ - t • latticeToEuclidean l)) :=
    fun l j => (contDiff_const (c := fieldCoeff ε W b t l j)).mul (hshift l j)
  have hrow : ∀ l : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => ∑ j : Fin d,
      fieldCoeff ε W b t l j
        * u j (k - l) (xToEuclidean ζ - t • latticeToEuclidean l)) :=
    fun l => ContDiff.sum fun j _ => hterm l j
  have hoff : ∀ l ∉ (finite_support_Pieps (d := d) hε).toFinset, ∀ j : Fin d,
      fieldCoeff ε W b t l j = 0 := by
    intro l hl j
    have hz : Pieps ε l = 0 := by
      by_contra hne
      exact hl (Set.Finite.mem_toFinset _ |>.mpr hne)
    exact fieldCoeff_eq_zero_of_Pieps ε W b t l hz j
  have hargs : (fun ζ : X d => shearDot t (fieldCoeff ε W b t) u k (xToEuclidean ζ))
      = fun ζ : X d => ∑ l ∈ (finite_support_Pieps (d := d) hε).toFinset, ∑ j : Fin d,
          fieldCoeff ε W b t l j
            * u j (k - l) (xToEuclidean ζ - t • latticeToEuclidean l) := by
    funext ζ
    exact shearDot_reg_eq_finsetSum hε W b t u k (xToEuclidean ζ)
  rw [hargs, iteratedCoordDerivX_finset_sum (finite_support_Pieps (d := d) hε).toFinset
    (fun l ζ => ∑ j : Fin d, fieldCoeff ε W b t l j
      * u j (k - l) (xToEuclidean ζ - t • latticeToEuclidean l))
    (fun l _ => hrow l) α]
  funext ζ
  rw [tsum_eq_sum (s := (finite_support_Pieps (d := d) hε).toFinset) (fun l hl =>
    Finset.sum_eq_zero fun j _ => by rw [hoff l hl j, zero_mul])]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [congrFun (iteratedCoordDerivX_finset_sum (Finset.univ : Finset (Fin d))
    (fun j ζ => fieldCoeff ε W b t l j
      * u j (k - l) (xToEuclidean ζ - t • latticeToEuclidean l))
    (fun j _ => hterm l j) α) ζ]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrFun (iteratedCoordDerivX_complex_const_mul α (fieldCoeff ε W b t l j)
    (hshift l j)) ζ

/-- **Item 7 — `GATE-E`'s license at `eq:reg-profile`'s quadratic term.**

Exactly the `hcomm` hypothesis of `Limit.isVelocityMomentFamily_regQuadMoment` and
`Limit.iteratedCoordDerivX_regQuad`, discharged. The sheared family is `𝒟ₜ S_ε b_0`, whose fibres
are `C^∞` whenever `b_0`'s are (`Limit.contDiff_Seps_fiber` then `Limit.contDiff_dtMul_fiber`).

Faithfulness: exact — **discharges `MATH-P10-shear-momentderiv` at every `ε > 0`; the entry stays
open for the unregularized side.** -/
theorem regQuadComm_of_reg_field {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ) (t : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hbreg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => b 0 m (xToEuclidean ζ)))
    (α : Fin d → ℕ) (k : LatticeVec d) :
    CoordSobolev.iteratedCoordDerivX α
        (fun ζ : X d => shearDot t (fieldCoeff ε W (b 0) t)
          (dtMul t (Seps ε (b 0))) k (xToEuclidean ζ))
      = fun ζ : X d => ∑' l : LatticeVec d, ∑ j : Fin d,
          fieldCoeff ε W (b 0) t l j * CoordSobolev.iteratedCoordDerivX α
            (fun ζ' : X d => dtMul t (Seps ε (b 0)) j (k - l)
              (xToEuclidean ζ' - t • latticeToEuclidean l)) ζ :=
  iteratedCoordDerivX_shearDot_reg hε W (b 0) t (dtMul t (Seps ε (b 0)))
    (fun j m => contDiff_dtMul_fiber t (Seps ε (b 0)) j m
      (contDiff_Seps_fiber ε (b 0) m (hbreg m))) α k

/-- **Item 8 — the background term's `α`-th velocity moment, identified.**

    ∂_η^α [ (𝓕_ε[b_0]·∇_v f⁰)_0 (k, ·) ] = i^{|α|} · (𝓕_ε[b_0]·(∇_v f⁰)_α)(k, ·) .

Same engine as item 7 (finite `ℓ`-sum, item 6 twice), followed by two identifications inside each
summand: `Limit.iteratedCoordDerivX_shift_fibre` moves the derivative past the shear's translation
`η ↦ η − t·ℓ`, and the landed `Limit.iteratedCoordDerivX_gradV` evaluates it as `i^{|α|}` times
`gradVCoeff f⁰ α`.

`hf0reg` is the same standing `ContDiff` datum item 7 carries, on the equilibrium's fibre; the
landed `iteratedCoordDerivX_gradV` requires it for the same reason.

Faithfulness: exact. -/
theorem gradVComm_of_reg_field {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ) (t : ℝ)
    (b : MixedCoeffField d d) {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0 : IsVelocityMomentFamily f0)
    (hf0reg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => f0 0 m (xToEuclidean ζ)))
    (α : Fin d → ℕ) (k : LatticeVec d) :
    CoordSobolev.iteratedCoordDerivX α
        (fun ζ : X d => regBg ε W t b (gradVCoeff f0 0) k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I ^ (∑ i, α i)
          * regBg ε W t b (gradVCoeff f0 α) k (xToEuclidean ζ) := by
  classical
  -- the `α = 0` background family is the bare velocity gradient `i·η_j·f̂⁰_0`
  have hzero : ∀ (j : Fin d) (m : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      gradVCoeff f0 0 j m η = Complex.I * ((η j : ℝ) : ℂ) * f0 0 m η := by
    intro j m η
    rw [gradVCoeff_apply]
    simp
  have hgreg : ∀ (j : Fin d) (m : LatticeVec d),
      ContDiff ℝ ∞ (fun ζ : X d => gradVCoeff f0 0 j m (xToEuclidean ζ)) := by
    intro j m
    have hproj : ContDiff ℝ ∞ (fun ζ : X d => ((ζ j : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin d => ℝ) j)
    have heq : (fun ζ : X d => gradVCoeff f0 0 j m (xToEuclidean ζ))
        = fun ζ : X d => Complex.I * ((ζ j : ℝ) : ℂ) * f0 0 m (xToEuclidean ζ) := by
      funext ζ
      rw [hzero j m (xToEuclidean ζ)]
      rfl
    rw [heq]
    exact ((contDiff_const (c := Complex.I)).mul hproj).mul (hf0reg m)
  -- push the derivative through the finite shear sum
  have hpush := iteratedCoordDerivX_shearDot_reg hε W b t (gradVCoeff f0 0) hgreg α k
  -- and evaluate each summand
  have hsummand : ∀ (l : LatticeVec d) (j : Fin d) (ζ : X d),
      CoordSobolev.iteratedCoordDerivX α
          (fun ζ' : X d => gradVCoeff f0 0 j (k - l)
            (xToEuclidean ζ' - t • latticeToEuclidean l)) ζ
        = Complex.I ^ (∑ i, α i)
          * gradVCoeff f0 α j (k - l) (xToEuclidean ζ - t • latticeToEuclidean l) := by
    intro l j ζ
    have hbase : (fun z : X d => gradVCoeff f0 0 j (k - l) (xToEuclidean z))
        = fun z : X d => Complex.I * ((xToEuclidean (n := d) z j : ℝ) : ℂ)
            * f0 0 (k - l) (xToEuclidean z) := by
      funext z
      rw [hzero j (k - l) (xToEuclidean z)]
    have hshifted := iteratedCoordDerivX_shift_fibre (G := gradVCoeff f0 0 j (k - l))
      (hgreg j (k - l)) (t • latticeToEuclidean l) α ζ
    rw [hshifted, hbase, congrFun (iteratedCoordDerivX_gradV hf0 (hf0reg) α j (k - l))
      (ζ + euclideanToX (-(t • latticeToEuclidean l)))]
    rw [xToEuclidean_add_euclideanToX]
  rw [regBg]
  rw [hpush]
  funext ζ
  rw [regBg, shearDot_apply]
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsummand l j ζ]
  ring

end

end Limit

end LandauDamping
