import LandauDamping.Limit.EpsilonLimit.Equation
import LandauDamping.Limit.RegCauchy.Nonvacuous
import LandauDamping.Limit.RegCauchy.Energy
import LandauDamping.Limit.GlobalData.AnalyticLicences

/-!
# R8 follow-up — inhabiting `EpsilonLimitSetup` from the constructed scale family

`_formalization/deferrals.yaml#MATH-R8-epsilonlimitsetup-inhabitation` records that no declaration
in this tree *constructs* a `Limit.EpsilonLimitSetup`: every theorem of the epsilon-limit layer
takes one as a hypothesis. This module builds the bridge the register asks for, from the
already-landed regularized existence theory, and in doing so pins down **exactly** what is still
missing.

## What is discharged here, and what is not

Of the ten fields of `Limit.EpsilonLimitSetup`, six are discharged outright by this module:

* `S` — the scale family itself, chosen from
  `Limit.exists_regProfileSolution_globalData13_unconditional` at each positive scale and from
  `Limit.regProfileSolution_of_zeroMode` at the (unused, nonpositive) scales, so that the family is
  **total in `eps`** as the structure demands while every member carries the *same* equilibrium;
* `L` — the difference licence, which is `Limit.regDiffLicense_of_class` at the two class terms;
* `hf0` — the shared equilibrium, because every member is pinned at the given `f⁰`;
* `hT0`, `hconst` — bookkeeping;
* `hdata` — **the `t = 0` Cauchy condition, which is not an estimate at all at this family**: every
  positive-scale member takes the *same* datum `f^in` at every velocity-moment order, so the
  difference the condition measures is identically zero on `positiveScalePairs`.

The remaining class field `C` is carried through `Limit.RegClassResidual`. The constructed
family now retains its local solution/RHS Gevrey envelopes, which derive `henergy` and retained
RHS interval integrability directly.

⚠ **They are asked at the constructed family, not at an arbitrary pinned solution.** Until
2026-09-05 both travelled in as hypotheses quantified over *every* `S : RegProfileSolution P eps W`
satisfying the pinning conditions, which is a strictly stronger thing to ask and — as correction
(8′) of `MATH-R8-epsilonlimitsetup-uniform-regclass` recorded — could never have been discharged
from the landed budget, since that budget holds at the solution the construction *builds*.  Neither
theorem's proof ever used the hypothesis at any other solution.  So the family is now **returned**
by the existential and the two licences are implications *inside* it, at that family:

    ∃ S, (pinnings and local envelopes of S) ∧ ∀ M, (RegClassResidual at S) → ∃ Dset, …

No uniqueness theorem for `eq:reg-profile` is needed for this, and none is claimed: correction
(8″) of the register records that the moment hierarchy agrees for free (it is forced by
`RegProfileSolution.hvel`'s own defining equation) and that the residual difficulty was never
uniqueness but the shape of the quantifier.

## ⚠ Why `C` is not discharged: the epsilon-uniformity of `M`

`EpsilonLimitSetup.C` demands `RegClass P eps W q0 T M C_W gamma N (S eps)` at **one and the same**
`M` for every positive `eps`. That is the epsilon-uniform seam, and the landed existence theory
does not supply it: its own a-priori control is `Limit.barrierHi`, whose rate
`Limit.barrierRate` is `Σ_ε·C_fld·N̄·(1+σ)·ε⁻¹` and whose value therefore grows like `e^{C/ε}` as
`ε → 0`. The epsilon-free budget is P14's, `Limit.global_bound_of_classes`' `Ener_ε ≤ 2K_E ε₀`
(every constant there is built from `C_W`, `κ₀`, `γ_res`, `C_*` and `P` alone, and `C_HL` is
uniform over all bundles by `LandauDamping.global_bound_uniform`).

⚠ **The moment range is no longer the reason, and this paragraph used to say it was.** An earlier
version of this docstring recorded that P14's budget lives on `|α| ≤ ⌊m⌋` while `RegClass.henerTop`,
`hL2Top` and `hfinTop` ask through `|α| ≤ ⌊m⌋ + 1`, and treated that as the blocker.
`Limit.exists_regProfileSolution_globalData13_extraMoment`
(`Limit/GlobalData/SolutionTop.lean`) shows the gap was an artefact of where the construction was
instantiated: the glue theorem's Gevrey conjunct is quantified over an *arbitrary* parameter set,
and reading it at `Limit.extraMomentParameters P` returns the same clauses one moment higher, at the
same weight and the same solution. The two *qualitative* top-range fields `hL2Top` and `hfinTop` are
therefore in hand (`Limit.exists_regProfileSolution_topMoment_L2_fin`, under the
`Limit.pmidAdmissible` side condition; its `Set.Ici 0` time range is now `RegClass`'s own).

⚠ **`RegClassResidual.hbconj` is no longer the reason either, and this paragraph used to say it
was.** It recorded that `hbconj` is verbatim the `hcconj` licence of
`Limit.global_bound_of_classes`, priced by `MATH-P08-conjsym-open` as blocked on a missing Mathlib
conjugation law for the Fourier transform, and concluded that `hres` *cannot* be made
unconditional. That attribution was too pessimistic. `MATH-P08-conjsym-open` is about the
**equivalence** "real a.e. iff conjugate-symmetric transform"; `hbconj` is bare conjugate symmetry
of **one constructed object**, and it propagates from the datum by ODE uniqueness —
`Limit.regProfileRhsZero_conjRefl` makes the order-`0` vector field equivariant for
`Limit.conjRefl`, so the reflected field solves the same Duhamel problem from the same datum, and
`Limit.duhamel_unique_long` identifies the two. That is `Limit.conjSymmetric_of_duhamel`, and
clause 12 of `Limit.exists_regProfileSolution_globalData13_unconditional` now returns it at the
constructed solution, at **every real time** — exactly `hbconj`'s own time range. Both theorems
below therefore *return* the order-`0` conjugate symmetry of the family as a conjunct of their
existential, so the caller who has to prove `hres` at that family already has it, and
`Limit.global_bound_of_classes` no longer carries `hcconj` at all. **`MATH-P08-conjsym-open` itself
is untouched**: nothing beneath clause 12 mentions a Fourier conjugation law.

⚠ **The epsilon-uniformity of `M` and the numerical `RegClass.henerTop` are no longer the reason
either, and the two paragraphs above used to be this module's whole account of what stands.** Both
are now theorems: `Limit.exists_regProfileSolution_numericalFields_of_classes` and
`Limit.exists_regProfileSolution_uniformNumerical_of_classes`
(`Limit/RegLicence/Numerical.lean`) prove all **six** `M`-carrying fields of
`Limit.RegClassResidual` at the single scale-free constant `Limit.regUniformConst`, by running
P14's budget at `Limit.extraMomentParameters P` and reading the running supremum at one time
through `LandauDamping.GlobalData.bddAbove_enerFun`. **This theorem does not consume them**, and
that is a scope decision, not an obstruction: those theorems build their *own* family (from
`Limit.exists_regProfileSolution_uniformNumerical_of_classes`, at
`Limit.extraMomentParameters P`), which is not the family
`Limit.exists_regProfileFamily_of_classes` returns here, and consuming them would import that
theorem's whole hypothesis list. `Limit.exists_regClassFamily_uniform_of_classes`
(`Limit/EpsilonLimit/InstanceUniform.lean`) is the form that does consume them — `hres` replaced by
the two qualitative fields of `Limit.RegClassQual`, neither of which mentions `M` — at the price of
restricting to P14's closure window `(0, ε_max]`. See that module's docstring for why no
`EpsilonLimitSetup` is built from it.

What survives here is therefore `hres` **in this theorem's own shape**: the two qualitative
fields of `Limit.RegClassQual` — `hf0`, `hf0meas`, both about the datum `S.f0` — now asked at the
returned family rather than at an arbitrary pinned solution.  Its other four qualitative fields are
no longer among the survivors: `hL2`, `hL2Top` and `hl1L2` are theorems at the constructed witness,
from the construction's own top-range Gevrey finiteness alone
(`Limit/RegLicence/QualFibre.lean`), and `hint` was **deleted** on 2026-09-05 as redundant at
`α = 0` and unspent anywhere else (`Limit.RegClass.hint_zero_at`,
`Limit/RegLicence/Class.lean`).  Proving what is left there is
`MATH-P15D-regclass-globaldata`'s business.
The `hS3`/`hS3mid` weight and the all-real-time convention are **no longer among the survivors**:
the two `S3` bundles are theorems about `RegClassResidual.hL2`/`hfin`
(`Limit/RegLicence/S3Fibre.lean`), and every non-horizon field of `RegClass` is now stated on
`Set.Ici (0 : ℝ)`. See `MATH-R8-epsilonlimitsetup-uniform-regclass`, whose corrections (2′)–(5′)
carry the full accounting.

## ⚠ `M` is bound inside the existential, not a parameter

`AGENTS.md`'s constant convention — *bind constants outside the object they are uniform in,
`∃ C, … ∧ ∀ x, …`, never `∀ x, ∃ C`* — applies to `M` exactly: the bundle needs **one** `M` good at
every positive scale, and the epsilon-free budget produces one specific value rather than accepting
an arbitrary one. `M` is therefore not a binder of either theorem: it is bound **inside** the
existential, after the family, so the caller chooses it against a family that is already fixed.
`CRem` goes with it: the bundle's `hconst` is discharged at `regRemConst d P q0 M C_W gamma N`
itself, so neither that constant nor its inequality is a binder any more. This is correction (5′) of
the register entry, in the shape correction (8″) gives it.

## Non-degeneracy

`run_acceleration.md` §7 records twice that an inhabitation claim with no pinning conclusion is
satisfied by the all-zero family. Both theorems below therefore return the pinnings: the bundle's
potential and horizon are the given ones, every member of its scale family carries the given
equilibrium, and every *positive*-scale member takes the given datum at `t = 0` at every
velocity-moment order.

## Main results

* `Limit.epsilonLimitSetupOf` — the bundle at a given pinned family, with `hdata` discharged;
* `Limit.exists_epsilonLimitSetup_of_classes` — the bundle from the admissible classes;
* `Limit.exists_epsilonLimitEquationSetup_of_classes` — its equation extension.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set
open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-! ## The `t = 0` Cauchy condition at a family with a common datum -/

/-- **The bundled `hdata` condition is free at a family with a common datum.**

`EpsilonLimitSetup.hdata` measures the `X_low` distance between the initial coefficients of two
positive-scale members. When every positive-scale member starts at one and the same `f^in`, that
distance is *identically zero* on `positiveScalePairs`, so the limit is not an estimate but the
constant-zero net. -/
theorem tendsto_xlowNorm_initial_diff_of_common_datum (P : LDParameters d) (q0 : ℝ)
    {W : LatticeVec d → ℂ} {f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (hinit : ∀ eps : ℝ, 0 < eps → ∀ alpha : Fin d → ℕ, (S eps).a 0 alpha = f_in alpha) :
    Tendsto
      (fun p : ℝ × ℝ => xlowNorm P q0
        (fun alpha => mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) := by
  have hzero : ∀ p : ℝ × ℝ, p ∈ positiveScalePairs →
      xlowNorm P q0
          (fun alpha => mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)) = 0 := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    have hfield : ∀ alpha : Fin d → ℕ,
        mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)
          = (0 : CoeffIndex d d → ℂ) := by
      intro alpha
      rw [hinit p.1 hp1 alpha, hinit p.2 hp2 alpha, sub_self]
      rfl
    refine Finset.sum_eq_zero fun alpha _ => ?_
    simp only [hfield alpha, sobolevNormQ_zero_field]
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (hzero p hp).symm

/-! ## Totalising the family in the scale

`EpsilonLimitSetup.S` is indexed by **every** real scale, and its `hf0` field asks that all of
them — including the nonpositive ones, which no field of the structure otherwise constrains and
which `positiveScalePairs` excludes from every estimate — carry one and the same equilibrium.  The
nonpositive slots are filled by `Limit.regProfileSolution_of_zeroMode` at the *given* equilibrium,
so the shared-equilibrium field is available without touching the construction. -/

/-- At every scale, a regularized profile solution carrying a prescribed spatially homogeneous
equilibrium exists: `Limit.regProfileSolution_of_zeroMode` at the vanishing profile. -/
theorem exists_regProfileSolution_f0 (P : LDParameters d) (eps : ℝ) (W : LatticeVec d → ℂ)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0vel : IsVelocityMomentFamily f0)
    (hf0hom : ∀ (alpha : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ eta : EuclideanSpace ℝ (Fin d), f0 alpha k eta = 0) :
    ∃ D : RegProfileSolution P eps W, D.f0 = f0 := by
  classical
  have hvel : IsVelocityMomentFamily
      (fun _ : Fin d → ℕ => (fun _ _ => (0 : ℂ) : MixedCoeffField d d)) := by
    intro alpha k
    simpa using iteratedCoordDerivX_zero_fun alpha
  have hmeas : ∀ alpha : Fin d → ℕ, AEStronglyMeasurable
      (mixedCoeffUncurry (fun _ _ => (0 : ℂ) : MixedCoeffField d d)) (coeffMeasure d d) :=
    fun _ => aestronglyMeasurable_const
  have hhom : ∀ (alpha : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 → ∀ eta,
      (fun _ _ => (0 : ℂ) : MixedCoeffField d d) k eta = 0 := fun _ _ _ _ => rfl
  obtain ⟨D, _, hD⟩ := regProfileSolution_of_zeroMode P eps W
    (fun _ => (fun _ _ => (0 : ℂ) : MixedCoeffField d d)) f0 hvel hmeas
    (fun alpha => hhom alpha) hf0vel hf0hom
  exact ⟨D, hD⟩

/-- **The scale-indexed family of regularized solutions, from the admissible classes.**

Total in the scale, with a single equilibrium at every scale and, at every *positive* scale, the
given datum at `t = 0` at every velocity-moment order together with the two structural clauses the
class constructor `Limit.regClass_of_globalData` spends (full velocity-moment naming and smooth
order-`0` fibres).  The positive slots are
`Limit.exists_regProfileSolution_globalData13_unconditional`; the nonpositive ones, which no field
of `Limit.EpsilonLimitSetup` constrains, are `Limit.exists_regProfileSolution_f0`.

Faithfulness: **weaker** — inherits
`Limit.exists_regProfileSolution_globalData13_unconditional`'s disclosed departures verbatim. -/
theorem exists_regProfileFamily_of_classes (P : LDParameters d)
    {q0 C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hq0 : q0Admissible P q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0)
    (MD : MomentData d q0 Sf0 Sin f0 f_in) (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∃ S : ∀ eps : ℝ, RegProfileSolution P eps W,
      (∀ eps : ℝ, (S eps).f0 = f0)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ beta : Fin d → ℕ, (S eps).a 0 beta = f_in beta)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d),
            ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta)))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ t : ℝ, IsVelocityMomentFamily ((S eps).a t))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ T : ℝ, ∃ l G : ℝ, lam P 0 < l ∧
            ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
              GevBound l P.s G ((S eps).a t alpha) ∧
                GevBound l P.s G
                  (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
            (eta : EuclideanSpace ℝ (Fin d)),
              (S eps).a t 0 (-k) (-eta) = conj ((S eps).a t 0 k eta)) := by
  classical
  have hposex : ∀ eps : ℝ, 0 < eps → ∃ S : RegProfileSolution P eps W,
      S.f0 = f0 ∧ (∀ beta : Fin d → ℕ, S.a 0 beta = f_in beta)
        ∧ (∀ (t : ℝ) (k : LatticeVec d),
            ContDiff ℝ ∞ (fun zeta : X d => S.a t 0 k (xToEuclidean zeta)))
        ∧ (∀ t : ℝ, IsVelocityMomentFamily (S.a t))
        ∧ (∀ T : ℝ, ∃ l G : ℝ, lam P 0 < l ∧
            ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
              GevBound l P.s G (S.a t alpha) ∧
                GevBound l P.s G (regProfileRhs eps W S.f0 t (S.a t) alpha))
        ∧ (∀ (t : ℝ) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
            S.a t 0 (-k) (-eta) = conj (S.a t 0 k eta)) := by
    intro eps heps
    obtain ⟨S, h1, h2, h3, h4, _, _, _, _, h9, h10, _, h12, _⟩ :=
      exists_regProfileSolution_globalData13_unconditional P heps hq0.1 hCW hgam W hW hWconj MD GD
        EC.hf0hom hf0conj hinconj hNin
    exact ⟨S, h1, h2, h4, h9,
      gevWindowRhs_of_solution P heps hq0.1 hCW hgam hW MD GD S h1 h3 h10, h12⟩
  choose Spos hSposf0 hSposinit hSposareg hSposvel hSposgev hSposconj using hposex
  choose Szero hSzerof0 using
    fun eps : ℝ => exists_regProfileSolution_f0 P eps W EC.hf0vel EC.hf0hom
  refine ⟨fun eps => if heps : 0 < eps then Spos eps heps else Szero eps,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro eps
    by_cases heps : 0 < eps
    · simpa only [dif_pos heps] using hSposf0 eps heps
    · simpa only [dif_neg heps] using hSzerof0 eps
  · intro eps heps beta
    simpa only [dif_pos heps] using hSposinit eps heps beta
  · intro eps heps t k
    simpa only [dif_pos heps] using hSposareg eps heps t k
  · intro eps heps t
    simpa only [dif_pos heps] using hSposvel eps heps t
  · intro eps heps T
    simpa only [dif_pos heps] using hSposgev eps heps T
  · intro eps heps t k eta
    simpa only [dif_pos heps] using hSposconj eps heps t k eta

/-! ## The bundle at a pinned family -/

/-- The epsilon-limit bundle at a scale family whose positive-scale members share one equilibrium
and one initial datum. Only `hdata` is proved here; the analytic licences travel in. -/
def epsilonLimitSetupOf (P : LDParameters d) {q0 T M C_W gamma CRem : ℝ} {N : ℕ}
    {W : LatticeVec d → ℂ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (C : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps))
    (henergy : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegEnergyInput P W q0 T (S eps) (S eps'))
    (hf0 : ∀ eps : ℝ, (S eps).f0 = f0)
    (hinit : ∀ eps : ℝ, 0 < eps → ∀ alpha : Fin d → ℕ, (S eps).a 0 alpha = f_in alpha)
    (hT0 : 0 ≤ T) (hconst : regRemConst d P q0 M C_W gamma N ≤ CRem) :
    EpsilonLimitSetup P where
  q0 := q0
  T := T
  M := M
  C_W := C_W
  gamma := gamma
  CRem := CRem
  N := N
  W := W
  S := S
  C := C
  L := fun eps eps' heps heps' => regDiffLicense_of_class (C eps heps) (C eps' heps')
  hf0 := fun eps eps' => (hf0 eps).trans (hf0 eps').symm
  henergy := henergy
  hT0 := hT0
  hconst := hconst
  hdata := tendsto_xlowNorm_initial_diff_of_common_datum P q0 S hinit

@[simp] theorem epsilonLimitSetupOf_W (P : LDParameters d) {q0 T M C_W gamma CRem : ℝ} {N : ℕ}
    {W : LatticeVec d → ℂ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (C : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps))
    (henergy : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegEnergyInput P W q0 T (S eps) (S eps'))
    (hf0 : ∀ eps : ℝ, (S eps).f0 = f0)
    (hinit : ∀ eps : ℝ, 0 < eps → ∀ alpha : Fin d → ℕ, (S eps).a 0 alpha = f_in alpha)
    (hT0 : 0 ≤ T) (hconst : regRemConst d P q0 M C_W gamma N ≤ CRem) :
    (epsilonLimitSetupOf P S C henergy hf0 hinit hT0 hconst).W = W := rfl

/-! ## The bundle from the admissible classes -/

/-- **`Limit.EpsilonLimitSetup` from the admissible classes, at the constructed scale family.**

The scale family is `Limit.exists_regProfileSolution_globalData13_unconditional`'s solution at each
positive scale — so every member solves `eq:reg-profile` at its own scale, carries the given
equilibrium `f⁰`, and takes the given datum `f^in` at `t = 0` at **every** velocity-moment order —
and `Limit.regProfileSolution_of_zeroMode` at the nonpositive scales, which no field of the
structure constrains.

Six of the bundle's ten fields are discharged, `hdata` among them (see
`Limit.tendsto_xlowNorm_initial_diff_of_common_datum`: at a family with a common datum it is not an
estimate). The residual class slot is an implication inside the existential at the returned
family. The energy input is derived from the class and the retained local envelopes:

    ∃ S, (pinnings and envelopes of S) ∧ ∀ M, (residual at S) → ∃ Dset, …

⚠ This is correction (8″) of `MATH-R8-epsilonlimitsetup-uniform-regclass`, and it is a pure
**hypothesis weakening**: the proof never used either licence at any solution other than the one
`Limit.exists_regProfileFamily_of_classes` builds, so nothing is lost, and the epsilon-free budget
of `Limit/RegLicence/Numerical.lean` — which holds at a constructed solution and not at every
pinned one — is no longer excluded by the shape of the statement. **No uniqueness theorem for
`eq:reg-profile` is used or needed.**

⚠ **The order-`0` conjugate symmetry, the smoothness of the order-`0` fibres and the
velocity-moment naming of the family are returned rather than asked for**: they are clauses 12, 4
and 9 of `Limit.exists_regProfileSolution_globalData13_unconditional`, so whoever discharges the
residual at this family already has them. The residual's constant `M` is bound **inside** the
existential, after the family, per `AGENTS.md`'s constant convention and correction (5′) of the
register entry; `CRem` and its `hconst` are gone with it, the bundle being built at
`regRemConst d P q0 M C_W gamma N` itself.

The pinning conclusions are part of the theorem: without them the statement is satisfied by a
bundle at the all-zero family (`run_acceleration.md` §7). The bundle's own family is pinned to the
returned one coefficientwise, so `Dset` is the bundle at *this* family and not at some other.

Interval and regime: every horizon `T ≥ 0`; `s3Admissible P q0` (`q0Admissible` plus one
Cauchy–Schwarz order of head-room, spent on `RegClass.hS3mid`), `(N : ℝ) = q₀ + 1`, `0 < C_W`,
`γ_W ≥ 1`, `d < 2⌊m⌋`; positive scales only — nothing is asserted at `eps ≤ 0` beyond the shared
equilibrium.

Faithfulness: **weaker** — the family inherits
`Limit.exists_regProfileSolution_globalData13_unconditional`'s disclosed departures verbatim, and
the epsilon-uniform analytic licence `Limit.RegClassResidual` is an antecedent here, not a theorem;
see the module docstring for why the landed a-priori control cannot supply it, and for the fields of
it — `hbconj` among them — that are now supplied rather than assumed. -/
theorem exists_epsilonLimitSetup_of_classes (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m)
    {q0 T C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ} {N : ℕ}
    (hq0 : s3Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (hT0 : 0 ≤ T)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0)
    (MD : MomentData d q0 Sf0 Sin f0 f_in) (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∃ S : ∀ eps : ℝ, RegProfileSolution P eps W,
      (∀ eps : ℝ, (S eps).f0 = f0)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ beta : Fin d → ℕ, (S eps).a 0 beta = f_in beta)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d),
            ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta)))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ t : ℝ, IsVelocityMomentFamily ((S eps).a t))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ T : ℝ, ∃ l G : ℝ, lam P 0 < l ∧
            ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
              GevBound l P.s G ((S eps).a t alpha) ∧
                GevBound l P.s G
                  (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
            (eta : EuclideanSpace ℝ (Fin d)),
              (S eps).a t 0 (-k) (-eta) = conj ((S eps).a t 0 k eta))
        ∧ ∀ M : ℝ,
            (∀ eps : ℝ, 0 < eps → RegClassResidual P eps W q0 T M (S eps)) →
            ∃ Dset : EpsilonLimitSetup P,
              Dset.W = W ∧ Dset.T = T ∧ Dset.q0 = q0 ∧ Dset.C_W = C_W ∧ Dset.M = M
                ∧ (∀ eps : ℝ, (Dset.S eps).f0 = f0)
                ∧ (∀ eps : ℝ, 0 < eps → ∀ alpha : Fin d → ℕ,
                    (Dset.S eps).a 0 alpha = f_in alpha)
                ∧ (∀ (eps t : ℝ) (alpha : Fin d → ℕ),
                    (Dset.S eps).a t alpha = (S eps).a t alpha) := by
  classical
  obtain ⟨Sfam, hSfamf0, hSfaminit, hSfamareg, hSfamvel, hSfamgev, hSfamconj⟩ :=
    exists_regProfileFamily_of_classes P hq0.q0Admissible hCW hgam W hW hWconj EC MD GD
      hf0conj hinconj hNin
  refine ⟨Sfam, hSfamf0, hSfaminit, hSfamareg, hSfamvel, hSfamgev, hSfamconj, ?_⟩
  intro M hres
  have Cfam : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (Sfam eps) := by
    intro eps heps
    have hareg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
        ContDiff ℝ ∞ (fun zeta : X d => (Sfam eps).a t 0 k (xToEuclidean zeta)) :=
      fun t _ k => hSfamareg eps heps t k
    have R := hres eps heps
    exact regClass_of_globalData P heps hq hq0.q0Admissible hN hCW hgam hW hWconj
      (fun t _ => hSfamvel eps heps t) hareg
      (s3RegX_low_of_regClassResidual P R hareg)
      (s3RegX_mid_of_regClassResidual P hq0 R hareg) R
  have hener : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegEnergyInput P W q0 T (Sfam eps) (Sfam eps') := by
    intro eps eps' heps heps'
    exact regEnergyInput_of_gevWindowRhs (Cfam eps heps) (Cfam eps' heps')
      ((hSfamf0 eps).trans (hSfamf0 eps').symm)
      (hSfamgev eps heps) (hSfamgev eps' heps')
  exact ⟨epsilonLimitSetupOf P Sfam Cfam hener hSfamf0 hSfaminit hT0
      (le_refl (regRemConst d P q0 M C_W gamma N)),
    rfl, rfl, rfl, rfl, rfl, hSfamf0, hSfaminit, fun _ _ _ => rfl⟩

/-- **`Limit.EpsilonLimitEquationSetup` at a *given* scale family (R11 Part C).**

The body of `Limit.exists_epsilonLimitEquationSetup_of_classes` with the family hoisted out of the
existential: the six clauses listed as hypotheses are exactly the six that theorem returns about
its own family, so that theorem is this one applied to
`Limit.exists_regProfileFamily_of_classes`' output, and nothing about the construction is used
here.

The point of the hoist is that **a different constructor may supply the family**. R11 Part C needs
the `ε`-limit bundle at the family of
`Limit.exists_uniform_fieldCoeff_bound_of_classes` — the one that also carries P14's bundle and
hence `thm:MV`'s field display — rather than at a fresh `Classical.choose` witness, and the
horizon family of `Limit/EpsilonLimit/GlobalAssembly.lean` has to be built from that *same*
family if the four clauses of `thm:MV` are to be about one solution.

`RegEnergyInput` and the `regProfileRhs` interval integrability are **derived** here, from
`hSgev` and the class, exactly as in `Limit.exists_epsilonLimitEquationSetup_of_classes`; only the
`ε`-uniform `Limit.RegClassResidual` is an antecedent.

Interval and regime: one horizon `T ≥ 0`; every positive scale; the retained range `|α| ≤ ⌊m⌋`.

Faithfulness: exact (a structural hoist; the conclusion is
`Limit.exists_epsilonLimitEquationSetup_of_classes`' inner conclusion verbatim). -/
theorem exists_epsilonLimitEquationSetup_of_family (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m)
    {q0 C_W gamma : ℝ} {N : ℕ}
    (hq0 : s3Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0)
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (hSf0 : ∀ eps : ℝ, (S eps).f0 = f0)
    (hSinit : ∀ eps : ℝ, 0 < eps → ∀ beta : Fin d → ℕ, (S eps).a 0 beta = f_in beta)
    (hSareg : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta)))
    (hSvel : ∀ eps : ℝ, 0 < eps → ∀ t : ℝ, IsVelocityMomentFamily ((S eps).a t))
    (hSgev : ∀ eps : ℝ, 0 < eps → ∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
      ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lwin P.s Gwin ((S eps).a t alpha) ∧
          GevBound lwin P.s Gwin (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha))
    (hSconj : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
        (S eps).a t 0 (-k) (-eta) = conj ((S eps).a t 0 k eta))
    (T : ℝ) (hT0 : 0 ≤ T) (M : ℝ)
    (hres : ∀ eps : ℝ, 0 < eps → RegClassResidual P eps W q0 T M (S eps)) :
    ∃ Dset : EpsilonLimitEquationSetup P,
      Dset.W = W ∧ Dset.T = T ∧ Dset.q0 = q0 ∧ Dset.C_W = C_W ∧ Dset.M = M
        ∧ Dset.gamma = gamma ∧ Dset.N = N
        ∧ (∀ eps : ℝ, (Dset.S eps).f0 = f0)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ alpha : Fin d → ℕ,
            (Dset.S eps).a 0 alpha = f_in alpha)
        ∧ (∀ (eps t : ℝ) (alpha : Fin d → ℕ),
            (Dset.S eps).a t alpha = (S eps).a t alpha)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
            (eta : EuclideanSpace ℝ (Fin d)),
              (Dset.S eps).a t 0 (-k) (-eta) = conj ((Dset.S eps).a t 0 k eta)) := by
  classical
  have Cfam : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps) := by
    intro eps heps
    have hareg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
        ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta)) :=
      fun t _ k => hSareg eps heps t k
    have R := hres eps heps
    exact regClass_of_globalData P heps hq hq0.q0Admissible hN hCW hgam hW hWconj
      (fun t _ => hSvel eps heps t) hareg
      (s3RegX_low_of_regClassResidual P R hareg)
      (s3RegX_mid_of_regClassResidual P hq0 R hareg) R
  have hener : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
      RegEnergyInput P W q0 T (S eps) (S eps') := by
    intro eps eps' heps heps'
    exact regEnergyInput_of_gevWindowRhs (Cfam eps heps) (Cfam eps' heps')
      ((hSf0 eps).trans (hSf0 eps').symm)
      (hSgev eps heps) (hSgev eps' heps')
  refine ⟨{ toEpsilonLimitSetup :=
              epsilonLimitSetupOf P S Cfam hener hSf0 hSinit hT0
                (le_refl (regRemConst d P q0 M C_W gamma N))
            equil := ?_
            rhs_intervalIntegrable := ?_ },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hSf0, hSinit, fun _ _ _ => rfl,
    fun eps heps t k eta => hSconj eps heps t k eta⟩
  · change EquilibriumClass P W C_W ((S 0).f0)
    rw [hSf0 0]
    exact EC
  · intro eps heps t ht alpha halpha k eta
    exact regProfileRhs_intervalIntegrable_of_solution (S eps)
      (hSareg eps heps) (hSgev eps heps) ht.1 halpha k eta

/-- **`Limit.EpsilonLimitEquationSetup` from the admissible classes.**

`Limit.exists_epsilonLimitSetup_of_classes` plus the two fields the equation extension adds:

* `equil` is the given `Limit.EquilibriumClass`, transported along the family's shared equilibrium
  — the constructed family carries the *given* `f⁰` at every scale, including the nonpositive one
  the field reads;
* `rhs_intervalIntegrable` is derived from the constructed solution's smooth retained fibres and
  window-uniform Gevrey envelope.

Everything `Limit.exists_epsilonLimitSetup_of_classes` discloses travels here unchanged; in
particular the epsilon-uniform residual remains an antecedent, now at the returned family rather
than at an arbitrary pinned solution.

Interval and regime: as `Limit.exists_epsilonLimitSetup_of_classes`; `rhs_intervalIntegrable` on
`[0,T]` and the retained range `|α| ≤ ⌊m⌋`.

Faithfulness: **weaker** — as `Limit.exists_epsilonLimitSetup_of_classes`. -/
theorem exists_epsilonLimitEquationSetup_of_classes (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m)
    {q0 C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ} {N : ℕ}
    (hq0 : s3Admissible P q0) (hN : (N : ℝ) = q0 + 1)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0)
    (MD : MomentData d q0 Sf0 Sin f0 f_in) (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∃ S : ∀ eps : ℝ, RegProfileSolution P eps W,
      (∀ eps : ℝ, (S eps).f0 = f0)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ beta : Fin d → ℕ, (S eps).a 0 beta = f_in beta)
        ∧ (∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d),
            ContDiff ℝ ∞ (fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta)))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ t : ℝ, IsVelocityMomentFamily ((S eps).a t))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ T : ℝ, ∃ l G : ℝ, lam P 0 < l ∧
            ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
              GevBound l P.s G ((S eps).a t alpha) ∧
                GevBound l P.s G
                  (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha))
        ∧ (∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
            (eta : EuclideanSpace ℝ (Fin d)),
              (S eps).a t 0 (-k) (-eta) = conj ((S eps).a t 0 k eta))
        ∧ ∀ (T : ℝ), 0 ≤ T → ∀ M : ℝ,
            (∀ eps : ℝ, 0 < eps → RegClassResidual P eps W q0 T M (S eps)) →
            ∃ Dset : EpsilonLimitEquationSetup P,
              Dset.W = W ∧ Dset.T = T ∧ Dset.q0 = q0 ∧ Dset.C_W = C_W ∧ Dset.M = M
                ∧ Dset.gamma = gamma ∧ Dset.N = N
                ∧ (∀ eps : ℝ, (Dset.S eps).f0 = f0)
                ∧ (∀ eps : ℝ, 0 < eps → ∀ alpha : Fin d → ℕ,
                    (Dset.S eps).a 0 alpha = f_in alpha)
                ∧ (∀ (eps t : ℝ) (alpha : Fin d → ℕ),
                    (Dset.S eps).a t alpha = (S eps).a t alpha)
                ∧ (∀ (eps : ℝ), 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
                    (eta : EuclideanSpace ℝ (Fin d)),
                      (Dset.S eps).a t 0 (-k) (-eta) =
                        conj ((Dset.S eps).a t 0 k eta)) := by
  classical
  obtain ⟨Sfam, hSfamf0, hSfaminit, hSfamareg, hSfamvel, hSfamgev, hSfamconj⟩ :=
    exists_regProfileFamily_of_classes P hq0.q0Admissible hCW hgam W hW hWconj EC MD GD
      hf0conj hinconj hNin
  refine ⟨Sfam, hSfamf0, hSfaminit, hSfamareg, hSfamvel, hSfamgev, hSfamconj, ?_⟩
  intro T hT0 M hres
  exact exists_epsilonLimitEquationSetup_of_family P hq hq0 hN hCW hgam W hW hWconj EC
    Sfam hSfamf0 hSfaminit hSfamareg hSfamvel hSfamgev hSfamconj T hT0 M hres

end

end Limit

end LandauDamping
