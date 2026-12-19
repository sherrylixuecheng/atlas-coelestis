import LandauDamping.RegularizedVP.Carrier.Weight

/-!
# The `X_*` carrier -- the Hilbert space, the graph operators, and the two structure identities

The carrier type `Xast d M := Lp ℂ 2 μ_M` with its Hilbert-space instances
(`prop:P00B-Xast-Hilbert`), the graph operators `A_α`, and the two identities that
make the carrier *be* the source's `X_*`:

* `norm_sq_eq_sum_norm_Aalpha_sq` -- `‖x‖²_{X_*} = ∑_{α∈𝒜} ‖A_α x‖²_{L²}` (`eq:P00B-Xast-norm`),
* `inner_eq_sum_inner_Aalpha` -- `⟪x,y⟫_{X_*} = ∑_{α∈𝒜} ⟪A_α x, A_α y⟫_{L²}` (`eq:P00B-Xast-inner`),

together with the operator bound `norm_Aalpha_le` (`‖A_α x‖ ≤ ‖x‖`, i.e. operator
norm at most `1`) and the `Aalpha` linearity API.

## Why completeness is structural, and what that costs

The source proves completeness of `X_*` by hand: `(h_n)` Cauchy in `‖·‖_{X_*}` forces
`(A_α h_n)` Cauchy in `L²` for each of the finitely many `α`, and then closedness of
each `A_α` (`lem:P00B-Aalpha-closed`) identifies the limits. That closedness proof is
a distributional-pairing argument -- the source's own grade-D step.

In the `g`-parametrization the carrier *is* an `Lp` space, so all three instances are
`inferInstanceAs` forwardings from Mathlib (`Lp.instNormedAddCommGroup`,
`L2.innerProductSpace`, `Lp.instCompleteSpace`) and the closedness argument is not
needed at all. `lem:P00B-Aalpha-closed` is therefore recorded `not-formalized` on this
module's page, with the reason -- decision `Q3-A` of the Stage-7 sign-off, tracked as
register entry `LBL-aalpha-closed` (`standing`, so a later label sweep reads it as
settled rather than missing). It is not a gap in the argument: the result it feeds is
proved here by other means.

## What the representation substitution does and does not establish

Proved here: the carrier is a complex Hilbert space, and its norm and inner product
are given by the source's formulas `eq:P00B-Xast-norm` / `eq:P00B-Xast-inner` with
`A_α` read in `g`-coordinates.

*Not* proved here: that `h ↦ m(D)h` is an isometry of the source's
`⋂_{|α|≤M} 𝒟(A_α)` onto this carrier. That statement mentions the Gevrey multiplier
`m(D)`, which Stage 7 never constructs (`DEC-7`, Stage 7.5). The substitution is
licensed by the source itself, which after `eq:P00B-Xast-inner` remarks that "the
downstream requirement (used by Picard--Lindelöf) is exactly that `X_*` be a complete
inner-product space; the precise representation is otherwise immaterial" -- and a
complete inner-product space satisfying both identities is exactly what is delivered.
The affected rows say so; see this module's page.

## Provenance

Ported from `PDE/Kinetic/RegularizedVP/XastSpace.lean` (milestones M004.b `Xast`
onward, M004.c, M004.d) at TestProject tag `phase4-reference` (`d806e17`). Statements
and proofs verbatim; the three instances are **named** rather than anonymous, so that
the fidelity record can cite one (an `alignment:` row needs a declaration name).
-/

open scoped BigOperators

open MeasureTheory

namespace RegularizedVP

/-! ### M004.b -- the carrier type and its Hilbert-space instances -/

/-- The `X_*` carrier: the weighted-`L²` space `L²(μ_M; ℂ)`.

This is the **weighted-`L²` `g`-parametrization**: the carrier element `x` plays the
role of `g = m(D)h = A₀ h`, so the graph-norm `L²` closedness proof is fully bypassed
(completeness is structural, from `Lp.instCompleteSpace`). See the module docstring
and `_formalization/phase4_stage7_regularizedvp.blueprint.md` for the binding
downstream contract. -/
noncomputable def Xast (d M : ℕ) := Lp ℂ 2 (muXast d M)

noncomputable instance instNormedAddCommGroupXast (d M : ℕ) :
    NormedAddCommGroup (Xast d M) :=
  inferInstanceAs (NormedAddCommGroup (Lp ℂ 2 (muXast d M)))

noncomputable instance instInnerProductSpaceXast (d M : ℕ) :
    InnerProductSpace ℂ (Xast d M) :=
  inferInstanceAs (InnerProductSpace ℂ (Lp ℂ 2 (muXast d M)))

/-- **`prop:P00B-Xast-Hilbert`.** The carrier is complete; together with
`instInnerProductSpaceXast` this is the proposition's content, that `X_*` is a complex
Hilbert space (hence a Banach space).

Structural: `Lp ℂ 2 μ` is complete for every measure `μ`, so no Cauchy argument and
no closedness of `A_α` is needed. See the module docstring for what the
representation substitution does and does not establish. -/
instance instCompleteSpaceXast (d M : ℕ) : CompleteSpace (Xast d M) :=
  inferInstanceAs (CompleteSpace (Lp ℂ 2 (muXast d M)))

/-- The real and complex scalar actions on the carrier are compatible.

Not needed to state anything about `X_*` itself, but **required** the moment a
`ℂ`-continuous-linear map out of the carrier has to be read as an `ℝ`-Fréchet
derivative: `ContinuousLinearMap.restrictScalars ℝ` needs
`LinearMap.CompatibleSMul`, which is derived from this. That is exactly what happens
when the physical recovery `physRep` is composed with a real-time curve to discharge
`hGderiv` (`RegularizedVP/EnergyEstimates.lean`).

It is proved rather than forwarded, because Mathlib does not have it for `Lp` either
— nor for a general `ℂ`-normed space. `NormedSpace.complexToReal` is
`NormedSpace.restrictScalars ℝ ℂ`, whose `ℝ`-action is *by definition*
`r • x = algebraMap ℝ ℂ r • x`, so the tower law is `rfl` through
`IsScalarTower.of_algebraMap_smul`. Mathlib carries `IsScalarTower 𝕜 𝕜' E` as an
explicit hypothesis of `HasFDerivAt.restrictScalars` for exactly this reason.

Found missing by the `hGderiv` discharge in slice 5, not by anything in this
module. -/
instance instIsScalarTowerXast (d M : ℕ) : IsScalarTower ℝ ℂ (Xast d M) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-! ### M004.c -- carrier norm / inner product as weighted physical integrals

The two weighted-integral characterizations of the carrier structure. Since the
carrier measure `μ_M = μ_phys.withDensity P_M(·.2)` is a `withDensity` of the
unweighted `μ_phys`, both the squared `L²(μ_M)`-norm and the `L²(μ_M)` inner
product unfold to physical integrals against `μ_phys` with the polynomial weight
`P_M` inserted pointwise.

These are stated for `x : Lp ℂ 2 (muXast d M)` (definitionally `Xast d M`); they
apply verbatim to carrier elements `x : Xast d M` since the carrier instances are
forwarded from `Lp` by `inferInstanceAs`. Statement (i) is the bridge consumed by
M004.d and by the base-domination wrapper in `CarrierBridge`. -/

/-- **M004.c (i).** The squared carrier norm as a weighted physical integral:
`‖x‖² = ∫ p, P_M(p.2) ‖x p‖² ∂μ_phys`.

Proved by first writing `‖x‖²` as the `L²(μ_M)` Bochner integral `∫ ‖x p‖² ∂μ_M`
(via the `L²` inner product `‖x‖² = re⟪x,x⟫ = ∫ re⟪x p, x p⟫ = ∫ ‖x p‖²`), then
transferring the `withDensity` measure to `μ_phys` with
`integral_withDensity_eq_integral_toReal_smul` and discharging the
`(ENNReal.ofReal _).toReal = _` bookkeeping using the weight's nonnegativity. -/
theorem norm_sq_eq_weighted_integral (d M : ℕ) (x : Lp ℂ 2 (muXast d M)) :
    ‖x‖ ^ 2
      = ∫ p, weightPMmix d M p * ‖(x : ZV d → ℂ) p‖ ^ 2 ∂(muPhys d) := by
  -- Step 1: `‖x‖² = ∫ ‖x p‖² ∂μ_M` via the `L²` inner product.
  have hii := L2.integrable_inner (𝕜 := ℂ) x x
  have h2 : (∫ p, RCLike.re (inner ℂ ((x : ZV d → ℂ) p) ((x : ZV d → ℂ) p)) ∂(muXast d M))
      = ∫ p, ‖(x : ZV d → ℂ) p‖ ^ 2 ∂(muXast d M) :=
    integral_congr_ae (Filter.Eventually.of_forall (fun p => inner_self_eq_norm_sq _))
  have hkey : ‖x‖ ^ 2 = ∫ p, ‖(x : ZV d → ℂ) p‖ ^ 2 ∂(muXast d M) := by
    calc ‖x‖ ^ 2 = RCLike.re (inner ℂ x x) := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      _ = ∫ p, ‖(x : ZV d → ℂ) p‖ ^ 2 ∂(muXast d M) := by
          rw [L2.inner_def, ← h2]
          exact (RCLike.reCLM.integral_comp_comm hii).symm
  rw [hkey]
  -- Step 2: transfer the `withDensity` measure to `μ_phys`.
  unfold muXast
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_weightPMmix d M).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
  dsimp only
  rw [ENNReal.toReal_ofReal (weightPMmix_nonneg d M p), smul_eq_mul]

/-- **M004.c (ii).** The carrier inner product as a weighted physical integral:
`⟪x, y⟫_ℂ = ∫ p, P_M(p.2) • (conj (x p) * y p) ∂μ_phys`.

Proved from `L2.inner_def` (`⟪x,y⟫ = ∫ ⟪x p, y p⟫ ∂μ_M`), the pointwise complex
inner product `⟪a,b⟫_ℂ = conj a * b`, and the same `withDensity → μ_phys`
transfer as (i). -/
theorem inner_eq_weighted_integral (d M : ℕ) (x y : Lp ℂ 2 (muXast d M)) :
    (inner ℂ x y : ℂ)
      = ∫ p, weightPMmix d M p •
          (starRingEnd ℂ ((x : ZV d → ℂ) p) * (y : ZV d → ℂ) p) ∂(muPhys d) := by
  rw [L2.inner_def]
  unfold muXast
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_weightPMmix d M).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
  dsimp only
  rw [ENNReal.toReal_ofReal (weightPMmix_nonneg d M p), RCLike.inner_apply, mul_comm]

/-! ### M004.d -- graph operators `A_α : X_* → CylinderL2 d d` and the two identities

In `g`-coordinates the graph operator is multiplication by the *real* velocity
monomial `v^α`, **no Gevrey multiplier `m(D)` appears** (it is absorbed into the
`g ≜ m(D)h` parametrization; see the module docstring).

`Aalpha d M α x` is the `L²(μ_phys)` class of `p ↦ (v^α) • x p`, and after P16a
item 3 that codomain is **literally** `CylinderFourier.CylinderL2 d d` -- which is
what makes the `hF : ‖A_α x‖ = ‖F α‖` idiom of `Gevrey/CarrierDomination.lean` and
`Gevrey/XastBridge/Domination.lean` collapse to `fun _ _ => rfl`
(`hF_of_coeffOfXast` below). Well-definedness
uses the single-monomial domination `(v^α)² ≤ P_M` transported through the
`μ_M = μ_phys.withDensity P_M` identity (M004.c), so the membership integral is
controlled by `‖x‖²_{X_*}`. The contract surface exported here is the pair of
identities `‖x‖²_{X_*} = ∑_{α∈𝒜} ‖A_α x‖²_{L²}` and
`⟪x,y⟫_{X_*} = ∑_{α∈𝒜} ⟪A_α x, A_α y⟫_{L²}`, together with the `Aalpha` API
(`Aalpha_coeFn`, `Aalpha_add`, `Aalpha_smul`, `norm_Aalpha_le`).
-/

/-- The base `μ_phys` is absolutely continuous w.r.t. the carrier measure `μ_M`,
because the polynomial density `P_M` is everywhere positive. This is the reverse
direction of `withDensity_absolutelyContinuous` and is what transports an a.e.
statement from `μ_M` back to `μ_phys`. -/
theorem muPhys_ac_muXast (d M : ℕ) :
    (muPhys d) ≪ muXast d M := by
  unfold muXast
  exact withDensity_absolutelyContinuous'
    (measurable_weightPMmix d M).ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun p =>
      (ENNReal.ofReal_pos.mpr (weightPMmix_pos d M p)).ne')

/-- A carrier element, viewed as a function, is `μ_phys`-a.e.-strongly-measurable
(transport its `μ_M`-measurability across `μ_phys ≪ μ_M`). -/
theorem aestronglyMeasurable_coe_muPhys (d M : ℕ) (x : Lp ℂ 2 (muXast d M)) :
    AEStronglyMeasurable (fun p => (x : ZV d → ℂ) p) (muPhys d) :=
  (Lp.aestronglyMeasurable x).mono_ac (muPhys_ac_muXast d M)

/-- The weighted square `P_M · ‖x‖²` is `μ_phys`-integrable: it is exactly the
`μ_M`-Bochner integrand `‖x‖²`, transported through the `withDensity` identity. -/
theorem integrable_weightPMmix_normSq (d M : ℕ) (x : Lp ℂ 2 (muXast d M)) :
    Integrable (fun p => weightPMmix d M p * ‖(x : ZV d → ℂ) p‖ ^ 2)
      (muPhys d) := by
  have hint : Integrable (fun p => ‖(x : ZV d → ℂ) p‖ ^ 2) (muXast d M) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).1 (Lp.memLp x)
  unfold muXast at hint
  rw [integrable_withDensity_iff (measurable_weightPMmix d M).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hint
  refine hint.congr (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (weightPMmix_nonneg d M p)]; exact mul_comm _ _

/-- Each single-monomial weighted square `(v^α)² · ‖x‖²` is `μ_phys`-integrable,
by domination against `P_M · ‖x‖²` (single-monomial domination, M004.a). -/
theorem integrable_vMonomial_sq_normSq (d M : ℕ) {α : Fin d → ℕ} (hα : α ∈ Aindex d M)
    (x : Lp ℂ 2 (muXast d M)) :
    Integrable (fun p => (vMonomial α p.2) ^ 2 * ‖(x : ZV d → ℂ) p‖ ^ 2)
      (muPhys d) := by
  refine (integrable_weightPMmix_normSq d M x).mono'
    ((((continuous_vMonomial α).comp continuous_snd).pow 2).aestronglyMeasurable.mul
      ((aestronglyMeasurable_coe_muPhys d M x).norm.pow 2)) ?_
  refine Filter.Eventually.of_forall fun p => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (vMonomial_sq_le_weightPM hα p.2) (sq_nonneg _)

/-- **Membership.** For `α ∈ 𝒜`, the function `p ↦ (v^α) • x p` lies in
`L²(μ_phys)`: it is a.e.-strongly-measurable and its squared norm
`(v^α)² ‖x‖²` is `μ_phys`-integrable. -/
theorem memLp_vMonomial_smul (d M : ℕ) {α : Fin d → ℕ} (hα : α ∈ Aindex d M)
    (x : Lp ℂ 2 (muXast d M)) :
    MemLp (fun p => (vMonomial α p.2 : ℂ) • (x : ZV d → ℂ) p) 2
      (muPhys d) := by
  have hAESM : AEStronglyMeasurable
      (fun p : ZV d => (vMonomial α p.2 : ℂ) • (x : ZV d → ℂ) p)
      (muPhys d) :=
    (Complex.continuous_ofReal.comp
        ((continuous_vMonomial α).comp continuous_snd)).aestronglyMeasurable.smul
      (aestronglyMeasurable_coe_muPhys d M x)
  refine (memLp_two_iff_integrable_sq_norm hAESM).2 ?_
  refine (integrable_vMonomial_sq_normSq d M hα x).congr
    (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The graph operator `A_α`.** Sends a carrier element `x` (playing the role of
`g = m(D)h`) to the `L²(μ_phys)` class of `p ↦ (v^α) • x p`. For `α ∉ 𝒜` it is the
junk value `0` (the membership fact is only available on `𝒜`); all downstream uses
supply `α ∈ 𝒜`. Note `A₀` is the inclusion `L²(μ_M) ↪ L²(μ_phys)` since
`vMonomial 0 = 1`. -/
noncomputable def Aalpha (d M : ℕ) (α : Fin d → ℕ) (x : Lp ℂ 2 (muXast d M)) :
    CylinderFourier.CylinderL2 d d :=
  if hα : α ∈ Aindex d M then (memLp_vMonomial_smul d M hα x).toLp _ else 0

/-- For `α ∈ 𝒜`, `A_α x` is represented by the pointwise product `(v^α) • x`. -/
theorem Aalpha_coeFn (d M : ℕ) {α : Fin d → ℕ} (hα : α ∈ Aindex d M)
    (x : Lp ℂ 2 (muXast d M)) :
    (Aalpha d M α x : ZV d → ℂ)
      =ᵐ[muPhys d] fun p => (vMonomial α p.2 : ℂ) • (x : ZV d → ℂ) p := by
  rw [Aalpha, dif_pos hα]
  exact MemLp.coeFn_toLp _

/-- Generic `L²` fact: the squared norm of an `Lp ℂ 2 ν` element is the Bochner
integral of its pointwise squared norm. (The `withDensity`-free core of M004.c (i).) -/
theorem Lp_two_sq_norm_eq_integral {d : ℕ} (ν : Measure (ZV d)) (w : Lp ℂ 2 ν) :
    ‖w‖ ^ 2 = ∫ p, ‖(w : ZV d → ℂ) p‖ ^ 2 ∂ν := by
  have hii := L2.integrable_inner (𝕜 := ℂ) w w
  have h2 : (∫ p, RCLike.re (inner ℂ ((w : ZV d → ℂ) p) ((w : ZV d → ℂ) p)) ∂ν)
      = ∫ p, ‖(w : ZV d → ℂ) p‖ ^ 2 ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall (fun p => inner_self_eq_norm_sq _))
  calc ‖w‖ ^ 2 = RCLike.re (inner ℂ w w) := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    _ = ∫ p, ‖(w : ZV d → ℂ) p‖ ^ 2 ∂ν := by
        rw [L2.inner_def, ← h2]
        exact (RCLike.reCLM.integral_comp_comm hii).symm

/-- Per-`α` norm identity: `‖A_α x‖² = ∫ (v^α)² ‖x‖² ∂μ_phys`. -/
theorem norm_Aalpha_sq_eq_integral (d M : ℕ) {α : Fin d → ℕ} (hα : α ∈ Aindex d M)
    (x : Lp ℂ 2 (muXast d M)) :
    ‖Aalpha d M α x‖ ^ 2
      = ∫ p, (vMonomial α p.2) ^ 2 * ‖(x : ZV d → ℂ) p‖ ^ 2 ∂(muPhys d) := by
  rw [Lp_two_sq_norm_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Aalpha_coeFn d M hα x] with p hp
  rw [hp, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **`eq:P00B-Xast-norm`: squared-norm decomposition.**
`‖x‖²_{X_*} = ∑_{α∈𝒜} ‖A_α x‖²_{L²}`.
Splits the M004.c weighted integral via `P_M = ∑_α (v^α)²` and commutes the finite
sum with the Bochner integral (each summand integrable by domination). -/
theorem norm_sq_eq_sum_norm_Aalpha_sq (d M : ℕ) (x : Lp ℂ 2 (muXast d M)) :
    ‖x‖ ^ 2 = ∑ α ∈ Aindex d M, ‖Aalpha d M α x‖ ^ 2 := by
  have hsum : (fun p => weightPMmix d M p * ‖(x : ZV d → ℂ) p‖ ^ 2)
      = fun p => ∑ α ∈ Aindex d M, (vMonomial α p.2) ^ 2 * ‖(x : ZV d → ℂ) p‖ ^ 2 := by
    funext p
    simp only [weightPMmix, weightPM, Finset.sum_mul]
  rw [norm_sq_eq_weighted_integral, hsum,
    integral_finsetSum (Aindex d M) (fun α hα => integrable_vMonomial_sq_normSq d M hα x)]
  exact Finset.sum_congr rfl (fun α hα => (norm_Aalpha_sq_eq_integral d M hα x).symm)

/-- **Operator bound `‖A_α x‖ ≤ ‖x‖`** (operator norm ≤ 1) for `α ∈ 𝒜`: each summand
of the squared-norm decomposition is ≤ the total.

At `α = 0` this is the *second* inequality of `eq:P00B-base-domination`; the first
(`‖h‖_{L²} ≤ ‖A₀h‖`) mentions the physical norm and is assembled in
`RegularizedVP/CarrierBridge.lean` over the bundle's physical-recovery field. -/
theorem norm_Aalpha_le (d M : ℕ) {α : Fin d → ℕ} (hα : α ∈ Aindex d M)
    (x : Lp ℂ 2 (muXast d M)) :
    ‖Aalpha d M α x‖ ≤ ‖x‖ := by
  have hle : ‖Aalpha d M α x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum_norm_Aalpha_sq d M x]
    exact Finset.single_le_sum (f := fun α => ‖Aalpha d M α x‖ ^ 2)
      (fun β _ => sq_nonneg _) hα
  calc ‖Aalpha d M α x‖ = Real.sqrt (‖Aalpha d M α x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)

/-- **`eq:P00B-Xast-inner`: inner-product decomposition.**
`⟪x, y⟫_{X_*} = ∑_{α∈𝒜} ⟪A_α x, A_α y⟫_{L²}`. -/
theorem inner_eq_sum_inner_Aalpha (d M : ℕ) (x y : Lp ℂ 2 (muXast d M)) :
    (inner ℂ x y : ℂ)
      = ∑ α ∈ Aindex d M, (inner ℂ (Aalpha d M α x) (Aalpha d M α y) : ℂ) := by
  -- pointwise rewrite of each `L²(μ_phys)` inner integrand
  have key : ∀ α ∈ Aindex d M,
      (fun p => (inner ℂ ((Aalpha d M α x : ZV d → ℂ) p)
          ((Aalpha d M α y : ZV d → ℂ) p) : ℂ))
        =ᵐ[muPhys d] fun p => (vMonomial α p.2 : ℂ) ^ 2 *
          (starRingEnd ℂ ((x : ZV d → ℂ) p) * (y : ZV d → ℂ) p) := by
    intro α hα
    filter_upwards [Aalpha_coeFn d M hα x, Aalpha_coeFn d M hα y] with p hpx hpy
    rw [hpx, hpy, RCLike.inner_apply]
    simp only [smul_eq_mul]
    rw [map_mul, Complex.conj_ofReal]
    ring
  have hαint : ∀ α ∈ Aindex d M,
      (inner ℂ (Aalpha d M α x) (Aalpha d M α y) : ℂ)
        = ∫ p, (vMonomial α p.2 : ℂ) ^ 2 *
            (starRingEnd ℂ ((x : ZV d → ℂ) p) * (y : ZV d → ℂ) p)
            ∂(muPhys d) := fun α hα => by
    rw [L2.inner_def]; exact integral_congr_ae (key α hα)
  have hαintegr : ∀ α ∈ Aindex d M, Integrable
      (fun p => (vMonomial α p.2 : ℂ) ^ 2 *
        (starRingEnd ℂ ((x : ZV d → ℂ) p) * (y : ZV d → ℂ) p)) (muPhys d) :=
    fun α hα => (L2.integrable_inner (𝕜 := ℂ) (Aalpha d M α x) (Aalpha d M α y)).congr (key α hα)
  symm
  calc ∑ α ∈ Aindex d M, (inner ℂ (Aalpha d M α x) (Aalpha d M α y) : ℂ)
      = ∑ α ∈ Aindex d M, ∫ p, (vMonomial α p.2 : ℂ) ^ 2 *
          (starRingEnd ℂ ((x : ZV d → ℂ) p) * (y : ZV d → ℂ) p)
          ∂(muPhys d) := Finset.sum_congr rfl hαint
    _ = ∫ p, ∑ α ∈ Aindex d M, (vMonomial α p.2 : ℂ) ^ 2 *
          (starRingEnd ℂ ((x : ZV d → ℂ) p) * (y : ZV d → ℂ) p)
          ∂(muPhys d) := (integral_finsetSum _ hαintegr).symm
    _ = ∫ p, (weightPMmix d M p : ℂ) *
          (starRingEnd ℂ ((x : ZV d → ℂ) p) * (y : ZV d → ℂ) p)
          ∂(muPhys d) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        dsimp only
        rw [← Finset.sum_mul]
        congr 1
        simp only [weightPMmix, weightPM]; push_cast; rfl
    _ = ∫ p, weightPMmix d M p •
          (starRingEnd ℂ ((x : ZV d → ℂ) p) * (y : ZV d → ℂ) p)
          ∂(muPhys d) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        dsimp only
        rw [Complex.real_smul]
    _ = (inner ℂ x y : ℂ) := (inner_eq_weighted_integral d M x y).symm

/-- Two `Lp ℂ 2 ν` elements with a.e.-equal representatives are equal. -/
theorem Lp_ext_of_coeFn {d : ℕ} {ν : Measure (ZV d)} {a b : Lp ℂ 2 ν}
    (h : (a : ZV d → ℂ) =ᵐ[ν] (b : ZV d → ℂ)) : a = b := by
  rw [← Lp.toLp_coeFn a (Lp.memLp a), ← Lp.toLp_coeFn b (Lp.memLp b)]
  exact MemLp.toLp_congr _ _ h

/-- `A_α` is additive (ℂ-linearity, part 1). -/
theorem Aalpha_add (d M : ℕ) (α : Fin d → ℕ) (x y : Lp ℂ 2 (muXast d M)) :
    Aalpha d M α (x + y) = Aalpha d M α x + Aalpha d M α y := by
  by_cases hα : α ∈ Aindex d M
  · refine Lp_ext_of_coeFn ?_
    filter_upwards [Aalpha_coeFn d M hα (x + y),
      Lp.coeFn_add (Aalpha d M α x) (Aalpha d M α y),
      Aalpha_coeFn d M hα x, Aalpha_coeFn d M hα y,
      (Lp.coeFn_add x y).filter_mono (muPhys_ac_muXast d M).ae_le]
      with p h1 h2 h3 h4 h5
    simp only [h1, h2, Pi.add_apply, h3, h4, h5, smul_add]
  · simp [Aalpha, dif_neg hα]

/-- `A_α` commutes with scalar multiplication (ℂ-linearity, part 2). -/
theorem Aalpha_smul (d M : ℕ) (α : Fin d → ℕ) (c : ℂ) (x : Lp ℂ 2 (muXast d M)) :
    Aalpha d M α (c • x) = c • Aalpha d M α x := by
  by_cases hα : α ∈ Aindex d M
  · refine Lp_ext_of_coeFn ?_
    filter_upwards [Aalpha_coeFn d M hα (c • x), Lp.coeFn_smul c (Aalpha d M α x),
      Aalpha_coeFn d M hα x,
      (Lp.coeFn_smul c x).filter_mono (muPhys_ac_muXast d M).ae_le] with p h1 h2 h3 h4
    simp only [Pi.smul_apply] at h2 h4
    rw [h1, h4, h2, h3, smul_comm]
  · simp [Aalpha, dif_neg hα]

end RegularizedVP
