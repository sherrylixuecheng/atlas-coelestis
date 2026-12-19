import Mathlib
import LandauDamping.Base.MultiIndex
import AnalysisBase.HarmonicAnalysis.Cylinder.MixedL2

/-!
# The `X_*` carrier -- velocity weight and base measure

The pure real-analysis / measure layer under the `X_*` carrier of the regularized
Vlasov-Poisson continuation argument (packet `P00B`): the velocity multi-index set
`𝒜`, the velocity monomials `v^α`, the polynomial weight
`P_M(v) = ∑_{|α|≤M} v^{2α}`, the mixed phase space `ZV d`, the unweighted base
measure `μ_phys = cylinderMeasure d d`, and the weighted base measure
`μ_M = μ_phys.withDensity P_M(·.2)` whose `L²` is the carrier.

Nothing here mentions the carrier type, an operator, or a hypothesis bundle: every
declaration is a statement about a polynomial and a measure. The carrier itself,
the graph operators `A_α` and the two `X_*` structure identities are
`LandauDamping/RegularizedVP/Carrier/Graph.lean`.

## Representation choice -- the `g`-parametrization, and where it is recorded

The source realizes `X_*` as `⋂_{|α|≤M} 𝒟(A_α)` with the graph inner product
(`eq:P00B-Xast-carrier`, `eq:P00B-Xast-inner`), where
`A_α h = v^α e^{r_*⟨∇⟩^{s_*}} h`. This development instead uses the **weighted-`L²`
`g`-parametrization**: the carrier element `x` plays the role of `g = m(D)h = A₀h`,
so the Gevrey multiplier is absorbed into carrier coordinates and `A_α` becomes
multiplication by the *real* monomial `v^α`. That substitution is why this module
needs only `Mathlib`: no Fourier multiplier is constructed anywhere in Stage 7.

The full justification, the alternatives rejected, and the binding downstream
contract are in `_formalization/phase4_stage7_regularizedvp.blueprint.md` (§0(f),
§9) -- which is also where `Q1-C` and the `DEC-7`/Stage-7.5 split are recorded. The
one-line version: `‖h‖²_{X_*} = ∑_α ∫ v^{2α}|g|² = ∫ P_M(v)|g|²`, so `h ↦ m(D)h`
is an isometry of `X_*` onto `L²(μ_M)` and `P_M` is exactly the density that makes
it one.

**Consequence for the parameters.** The source's `X_*` depends on `(M, s_*, r_*)`;
the carrier here depends on `(d, M)` only. `s_*` and `r_*` are absent from Stage 7
entirely, because they live in the absorbed multiplier. Every label whose statement
mentions the multiplier is recorded accordingly on the module pages.

## Migration note -- `Aindex` is re-pointed, not re-defined

The source defines `Aindex` locally, with the docstring reason "kept local to this
pure layer so that the carrier module does not depend on the `FieldTrace`
infrastructure" -- the pattern it is copying is `FieldTrace.multiIndexLeDeg`. In
this repo that reason has already been discharged: Stage 4 moved exactly that
declaration out from behind the field-trace name into `LandauDamping.Base.MultiIndex`,
a `Mathlib`-only module whose page records it as a D1 promotion candidate. Its body
and its membership lemma are character-for-character the source's `Aindex` /
`mem_Aindex`, so this module re-points onto them rather than carrying a second copy
of a `Finset` the repo already has. `Aindex` survives as the packet-facing spelling
of the source's `𝒜`, which keeps every downstream statement verbatim.

## Provenance

Ported from `PDE/Kinetic/RegularizedVP/XastSpace.lean` (milestones M004.a, M004.b
through `muXast`) at TestProject tag `phase4-reference` (`d806e17`). Statements and
proofs verbatim except for the `Aindex` re-pointing above.

Velocity space convention: `EuclideanSpace ℝ (Fin d)`, matching the
`FieldTrace`/`FiberSobolev` mixed convention already used throughout this repo.
-/

open scoped BigOperators

open MeasureTheory

namespace RegularizedVP

/-! ### M004.a -- the multi-index set, the monomials, and the polynomial weight -/

/-- The finite velocity index set `𝒜 := {α : Fin d → ℕ | ∑ i, α i ≤ M}`,
the multi-indices of total degree at most `M`.

This is `MultiIndex.multiIndexLeDeg d M` under the packet's name for it; see the
module docstring for why it is re-pointed rather than re-defined. Downstream
consumers only ever use `mem_Aindex` and `zero_mem_Aindex` and never unfold
either layer. -/
noncomputable def Aindex (d M : ℕ) : Finset (Fin d → ℕ) :=
  MultiIndex.multiIndexLeDeg d M

theorem mem_Aindex {d M : ℕ} {α : Fin d → ℕ} :
    α ∈ Aindex d M ↔ ∑ i, α i ≤ M :=
  MultiIndex.mem_multiIndexLeDeg

/-- The zero multi-index has degree `0 ≤ M`, hence lies in `𝒜`. -/
theorem zero_mem_Aindex (d M : ℕ) : (0 : Fin d → ℕ) ∈ Aindex d M := by
  rw [mem_Aindex]
  simp

/-- The real velocity monomial `v^α = ∏ i, (v i) ^ (α i)`.

The dimension binder is written out: this repo builds with `autoImplicit := false`,
so the source's auto-bound `d` does not elaborate here. `{d : ℕ}` reproduces the
signature the source actually got. -/
noncomputable def vMonomial {d : ℕ} (α : Fin d → ℕ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i, (v i) ^ (α i)

/-- The zero multi-index gives the constant monomial `1`. -/
@[simp] theorem vMonomial_zero {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vMonomial (0 : Fin d → ℕ) v = 1 := by
  unfold vMonomial
  simp

/-- The polynomial velocity weight `P_M(v) = ∑_{|α|≤M} v^{2α} = ∑_{α∈𝒜} (v^α)²`. -/
noncomputable def weightPM (d M : ℕ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ α ∈ Aindex d M, (vMonomial α v) ^ 2

/-- Each velocity monomial `v ↦ v^α` is continuous (finite product of continuous
coordinate powers). -/
theorem continuous_vMonomial {d : ℕ} (α : Fin d → ℕ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin d) => vMonomial α v) := by
  unfold vMonomial
  apply continuous_finsetProd
  intro i _
  exact (PiLp.continuous_apply 2 (fun _ => ℝ) i).pow (α i)

/-- (i) The polynomial weight is continuous. -/
theorem continuous_weightPM (d M : ℕ) : Continuous (weightPM d M) := by
  unfold weightPM
  apply continuous_finsetSum
  intro α _
  exact (continuous_vMonomial α).pow 2

/-- (i) The polynomial weight is measurable. -/
theorem measurable_weightPM (d M : ℕ) : Measurable (weightPM d M) :=
  (continuous_weightPM d M).measurable

/-- (iii) Single-monomial domination: each summand `(v^α)²` is bounded by the
full weight, for every `α ∈ 𝒜`. (One nonnegative summand ≤ the nonnegative
sum.) This is the inequality that makes `A_α` well defined and bounded by `1`. -/
theorem vMonomial_sq_le_weightPM {d M : ℕ} {α : Fin d → ℕ} (hα : α ∈ Aindex d M)
    (v : EuclideanSpace ℝ (Fin d)) : (vMonomial α v) ^ 2 ≤ weightPM d M v := by
  unfold weightPM
  exact Finset.single_le_sum (f := fun β => (vMonomial β v) ^ 2)
    (fun β _ => sq_nonneg _) hα

/-- (ii) The weight is bounded below by `1`: the `α = 0` summand equals `1` and
all summands are nonnegative. -/
theorem one_le_weightPM (d M : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    1 ≤ weightPM d M v := by
  have h0 : (vMonomial (0 : Fin d → ℕ) v) ^ 2 = 1 := by
    rw [vMonomial_zero]; norm_num
  calc (1 : ℝ) = (vMonomial (0 : Fin d → ℕ) v) ^ 2 := h0.symm
    _ ≤ weightPM d M v := vMonomial_sq_le_weightPM (zero_mem_Aindex d M) v

/-- (ii) Hence the weight is strictly positive. -/
theorem weightPM_pos (d M : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    0 < weightPM d M v :=
  zero_lt_one.trans_le (one_le_weightPM d M v)

/-- The weight is nonnegative (immediate from positivity). -/
theorem weightPM_nonneg (d M : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ weightPM d M v :=
  (weightPM_pos d M v).le

/-! ### M004.b -- the mixed base space and the weighted measure `μ_M`

`weightPM` is an opaque positive real once the port is done: `positivity` cannot
see inside a `Finset.sum` of squares over an index set defined by a `biUnion`. Use
`one_le_weightPM` / `weightPM_pos` / `weightPM_nonneg` (and their `mix` versions)
rather than calling `positivity` on the weight -- the same discipline the Stage-5
lattice-norm bounds needed. -/

/-- The **binding** phase-space base type: the position torus `𝕋^d` (via
`UnitAddTorus (Fin d)`) times the velocity space `EuclideanSpace ℝ (Fin d)`,
matching the P00A `FieldTrace`/`FiberSobolev` mixed convention.

Restated (P16a item 1) as `CylinderFourier.Cylinder d d`, which is the *same*
`abbrev` — `Cylinder d n := UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin n)` — so
this is a re-pointing, not a redefinition. `ZV` survives as the packet-facing name.
Pointing at the base repo's spelling is what lets the physical carrier below be
*literally* `CylinderFourier.CylinderL2 d d`; see `muPhys`. -/
abbrev ZV (d : ℕ) := CylinderFourier.Cylinder d d

/-- The polynomial velocity weight lifted to the mixed space, depending only on
the velocity coordinate `p.2`. -/
noncomputable def weightPMmix (d M : ℕ) (p : ZV d) : ℝ := weightPM d M p.2

/-- The weight is strictly positive on the mixed space (inherited from `weightPM`). -/
theorem weightPMmix_pos (d M : ℕ) (p : ZV d) : 0 < weightPMmix d M p :=
  weightPM_pos d M p.2

/-- The mixed weight is nonnegative (immediate from positivity). -/
theorem weightPMmix_nonneg (d M : ℕ) (p : ZV d) : 0 ≤ weightPMmix d M p :=
  (weightPMmix_pos d M p).le

/-- The mixed weight is measurable (composite of `measurable_weightPM` with the
velocity projection). -/
theorem measurable_weightPMmix (d M : ℕ) : Measurable (weightPMmix d M) :=
  (measurable_weightPM d M).comp measurable_snd

/-! ### P16a item 1 -- the unweighted base measure, over `cylinderMeasure`

`MATH-torus-instance` (now closed) recorded the trap this paragraph removes. The
position factor `UnitAddTorus (Fin d)` carries **two** competing `MeasureSpace`
paths: Mathlib's `AddCircle.measureSpace 1`, which a bare `volume` resolves to, and
`CylinderFourier`'s deliberate `scoped instance : MeasureSpace UnitAddCircle :=
⟨haarAddCircle⟩`. The two `Lp` types then differ by an instance argument even though
`ZV d` and `Cylinder d d` are the same `abbrev`, and no term-level bridge to the
field-trace layer typechecks.

The base measure is therefore pinned to `CylinderFourier.cylinderMeasure d d`, which
is *instance-free by construction* (`Measure.pi haarAddCircle` ⊗ Lebesgue -- see
`CylinderFourier.cylinderMeasure_eq_pi_prod`), so nothing here depends on which
`MeasureSpace UnitAddCircle` is in scope and this module deliberately does **not**
`open scoped CylinderFourier`. Decision `D2` of
`_formalization/p16_regularized_bundle_instantiation.blueprint.md`; the rejected
alternative was to open the scoped instance in each of four files, which makes the
meaning of `volume` depend on an `open` line. -/

/-- The **unweighted** base measure on the mixed phase space: `CylinderFourier`'s
cylinder reference measure, i.e. mass-`1` Haar on `𝕋^d` tensored with Lebesgue on
`ℝ^d`. This is the measure `eq:P00-parseval` normalizes against, and the one the
physical norm `‖h‖_{L²_{z,v}}` of `eq:P00B-base-domination` is taken in.

An `abbrev`, so `Lp ℂ 2 (muPhys d)` **is** `CylinderFourier.CylinderL2 d d` and the
graph operators land in the field-trace layer's own `L²` space with no transport. -/
noncomputable abbrev muPhys (d : ℕ) : Measure (ZV d) :=
  CylinderFourier.cylinderMeasure d d

/-- The polynomial-weighted base measure `μ_M = μ_phys.withDensity P_M(·.2)` on
the mixed phase space `ZV d`. This is the measure whose `L²` is the carrier.

Strict positivity of the density is what makes the `withDensity` reversible in the
sense that matters downstream: `μ_phys ≪ μ_M` as well as `μ_M ≪ μ_phys`, so an
a.e. statement transports in both directions (`muPhys_ac_muXast`, in
`Carrier/Graph.lean`). -/
noncomputable def muXast (d M : ℕ) : Measure (ZV d) :=
  (muPhys d).withDensity (fun p => ENNReal.ofReal (weightPMmix d M p))

end RegularizedVP
