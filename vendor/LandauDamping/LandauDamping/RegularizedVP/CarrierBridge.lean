import LandauDamping.RegularizedVP.Carrier.Graph

/-!
# The physical carrier, and two-sided base-norm domination (L1)

The physical space `H_phys d = L²(volume)` on the mixed phase space, and
`lem:P00B-base-domination` (L1) over an abstract **physical recovery** map.

## What the physical recovery is, and why it is a parameter here

The source's `X_*` consists of physical functions `h`, and `eq:P00B-base-domination`
compares three norms:

    ‖h‖_{L²_{z,v}}  ≤  ‖A₀h‖_{L²_{z,v}}  ≤  ‖h‖_{X_*} .

In the `g`-parametrization the carrier element is `g = m(D)h`, so the leftmost
quantity is not directly available: recovering `h = m(D)⁻¹g` needs the Gevrey
multiplier, which Stage 7 does not construct. Stage-7 sign-off decision **`Q1-C`**
therefore carries the recovery as *data*: a continuous linear map
`physRep : Xast d M →L[ℂ] H_phys d` together with the domination hypothesis
`‖physRep x‖ ≤ ‖Aalpha d M 0 x‖`. Slice 3 makes those two into fields of
`ImportedRegularizedEstimates`; this module states L1 over them as plain
arguments, so that the bridge does not have to wait for the bundle.

The migration source *proves* the domination (its `physicalOf` is built from a
concrete multiplier calculus and `physicalOf_two_sided` is a theorem), so this is a
weakening introduced by the migration and not inherited from P00B. It is recorded as
such on this module's page, and building the recovery for real is Stage 7.5
(register entry `DEC-7`), at which point the row flips.

## What bundling it as a CLM buys

Two things a bare function could not state:

* `opNorm_physRep_le_one` — the recovery has operator norm at most `1`. This is the
  final clause of `lem:P00B-base-domination` ("the embedding `X_* ↪ L²_{z,v}` is
  continuous with operator norm at most `1`"), and it is not expressible about an
  unbundled map at all. The migration source, whose `physicalOf` is a bare function,
  cannot say it either — so on this one clause the migration is *stronger* than its
  source.
* Continuity and linearity are available to every later consumer without
  re-deriving them, which is what discharges `hGderiv` in slice 5 and `hL2ceil` in
  slice 6.

## Provenance

`H_phys` is `BoxTorusMixedL2Iso.H_phys`; `base_norm_domination` is
`PDE/Kinetic/RegularizedVP/BaseNormDomination.lean`, at TestProject tag
`phase4-reference` (`d806e17`), re-stated over the abstract recovery in place of the
concrete `BoxTorusMixedL2Iso.physicalOf`. The source's placement note (its L1 lives
outside `XastSpace.lean` to avoid an import cycle) does not transfer: here there is
no cycle to avoid, and the module exists because the physical *space* is a new
object at this point in the chain.
-/

open MeasureTheory

namespace RegularizedVP

/-- The **physical** carrier: `L²(ℂ)` over the mixed phase space `ZV d = 𝕋^d × ℝ^d`
with the unweighted base measure `μ_phys = cylinderMeasure d d`. This is the space the
source's `‖h‖_{L²_{z,v}}` is measured in, and the codomain of the physical recovery.

Distinct from the carrier `Xast d M = L²(μ_M)`, which weights by `P_M`; the two agree
as sets of a.e.-classes only when `M = 0`. It is also **not** a mixed-Fourier box
space -- the migration source carries a linear isometry `J` between this space and its
box carrier `L2zv d`, and Stage 7 needs neither.

**P16a item 2.** Restated as `CylinderFourier.CylinderL2 d d` itself, rather than as
`Lp ℂ 2 volume` at Mathlib's `AddCircle.measureSpace 1`. The two spellings used to
differ by a `MeasureSpace UnitAddCircle` instance argument, which is the whole content
of the (now closed) register entry `MATH-torus-instance`: no term-level bridge from the
carrier to the `FieldTrace`/`FiberSobolev` layer typechecked, and
`Gevrey/CarrierDomination.lean`'s `cylinderL2_eq_physical` is kept there as a warning
that `rfl` succeeds while comparing the *other* space. After this restatement
`hPhys_eq_cylinderL2` is `rfl` about the space the graph operators actually land in. -/
noncomputable abbrev H_phys (d : ℕ) :=
  CylinderFourier.CylinderL2 d d

/-- **P16a item 2.** The physical carrier **is** the base repo's mixed cylinder `L²`.

`rfl`, and — unlike `Gevrey/CarrierDomination.lean`'s `cylinderL2_eq_physical` — `rfl`
about the space `Aalpha` and `physRep` actually take values in. This is the
identification `MATH-torus-instance` was open for. -/
theorem hPhys_eq_cylinderL2 (d : ℕ) : H_phys d = CylinderFourier.CylinderL2 d d := rfl

/-- The real and complex scalar actions on the physical carrier are compatible.

The companion of `instIsScalarTowerXast`, and needed for the same reason: reading the
`ℂ`-linear `physRep` as an `ℝ`-Fréchet derivative goes through
`ContinuousLinearMap.restrictScalars ℝ`, which needs `LinearMap.CompatibleSMul` on
**both** the domain and the codomain. Mathlib has this for neither `Lp` nor a general
`ℂ`-normed space; the tower law is `rfl`, since `NormedSpace.complexToReal` defines
`r • x` as `algebraMap ℝ ℂ r • x`.

Deliberately scoped to this carrier rather than declared for every `ℂ`-normed space:
a global instance would collide with types that already carry an independent
`ℝ`-module structure. -/
instance instIsScalarTowerHphys (d : ℕ) : IsScalarTower ℝ ℂ (H_phys d) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- **L1 -- base-norm domination (two-sided) and positive-definiteness**
(`lem:P00B-base-domination`, `eq:P00B-base-domination`).

For every carrier element `h`:

* `(2S)` the physical norm is dominated by the `α = 0` graph-operator norm, which is
  in turn dominated by the carrier norm:
  `‖physRep h‖ ≤ ‖Aalpha d M 0 h‖ ≤ ‖h‖`;
* `(PD)` the carrier norm is positive-definite: `‖h‖ = 0 → h = 0`.

Both inequalities are exact, with constant `1`. The left one is the hypothesis
`hdom` (the physical recovery is data, see the module docstring); the right one is
`norm_Aalpha_le` at `α = 0`, which is where `zero_mem_Aindex` -- the source's "since
`M ≥ 0` we have `0 ∈ 𝒜`" -- is used. Positive-definiteness is the carrier's own
`norm_eq_zero`, and needs no hypothesis at all: in the `g`-parametrization it is a
property of an `Lp` space, whereas the source has to route it through the physical
norm. -/
theorem base_norm_domination (d M : ℕ) (physRep : Xast d M →L[ℂ] H_phys d)
    (hdom : ∀ x : Xast d M, ‖physRep x‖ ≤ ‖Aalpha d M 0 x‖) (h : Xast d M) :
    (‖physRep h‖ ≤ ‖Aalpha d M 0 h‖ ∧ ‖Aalpha d M 0 h‖ ≤ ‖h‖) ∧
      (‖h‖ = 0 → h = 0) :=
  ⟨⟨hdom h, norm_Aalpha_le d M (zero_mem_Aindex d M) h⟩, fun hz => norm_eq_zero.mp hz⟩

/-- **The embedding has operator norm at most `1`** -- the final clause of
`lem:P00B-base-domination`.

Chaining the two inequalities of `base_norm_domination` gives `‖physRep x‖ ≤ ‖x‖`
for every `x`, and `1` is a nonnegative bound, so `opNorm_le_bound` applies.

This is the clause that is only statable because `Q1-C` bundles the recovery as a
continuous linear map: an operator norm presupposes an operator. -/
theorem opNorm_physRep_le_one (d M : ℕ) (physRep : Xast d M →L[ℂ] H_phys d)
    (hdom : ∀ x : Xast d M, ‖physRep x‖ ≤ ‖Aalpha d M 0 x‖) :
    ‖physRep‖ ≤ 1 := by
  refine physRep.opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul]
  exact (hdom x).trans (norm_Aalpha_le d M (zero_mem_Aindex d M) x)

/-- The pointwise form of the previous lemma, `‖physRep x‖ ≤ ‖x‖`: the physical norm
is dominated by the carrier norm directly, with the middle quantity eliminated. The
shape most downstream `L²`-energy arguments want. -/
theorem norm_physRep_le (d M : ℕ) (physRep : Xast d M →L[ℂ] H_phys d)
    (hdom : ∀ x : Xast d M, ‖physRep x‖ ≤ ‖Aalpha d M 0 x‖) (x : Xast d M) :
    ‖physRep x‖ ≤ ‖x‖ :=
  (hdom x).trans (norm_Aalpha_le d M (zero_mem_Aindex d M) x)

end RegularizedVP
