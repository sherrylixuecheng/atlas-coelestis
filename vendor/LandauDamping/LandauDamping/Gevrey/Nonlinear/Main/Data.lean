import Mathlib
import LandauDamping.Gevrey.Nonlinear.Algebraic
import LandauDamping.Gevrey.Nonlinear.DtBridge
import LandauDamping.Gevrey.Nonlinear.Main.Functionals

/-!
# P08 slice 11e — the datum bundle `thm:P08-main` is conditional on

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, §8.5.

`thm:P08-main` estimates `∑_{|α| ≤ m} 𝒯_α` for the profile `f_ε(t)` of `ass:P08-R`.  Four landed
theorems bound the four terms of `prop:P08-decomp`, and each of them takes its data as a list of
**hypotheses**: the naming equations `u_γ = v^γ f`, `w_γ = v^γ g`, `g = S_ε f`, the coefficient
relations `IsMultCoeff`/`IsWeightCoeff`/`IsDtCoeff`, `ass:P08-S` as `ProfileSliceRegular`, the four
drift gates of `lem:P08-drift`, and the descent map of `eq:P08-topgone`.  **Nothing in either
repository exhibits all of them at one profile** — that is `MATH-P08-decomp-nonvacuity` — so
`thm:P08-main` is landed as a statement about any datum meeting them, and this module is where the
list is written down once instead of five times.

## What `MainData` is, and what it is not

`MainData` is `decomposition_composed`'s hypothesis bundle (item 69), instantiated at
`σ := σ + 1` and at `E := fieldSymbol W ρ`, **plus** the extra hypotheses that
`abs_inner_commutator_le` (item 66), `abs_V_le` (item 72) and `abs_Sout_le`/`abs_Sin_le`
(item 73) need at the same data, **less** two hypothesis classes that are discharged here:

* **H6, the `𝒟ₜ` bundle.**  Item 66 wants `IsDtCoeff t w Dtw` — a statement about
  `srcCoeffIntegral` — while item 69 characterizes `𝒟ₜ` *pointwise through the lift*.  Those are
  different objects, and `isDtCoeff_of_shiftedVelocityDeriv` (`DtBridge.lean`) is the bridge.  The
  cost is one `DtBridgeRegular` per multi-index on each of `w_γ` and `B w_γ`, which is `ass:P08-S`
  again — so this is a discharge, not a relabelling.  `MainData.isDtCoeff_ww` and
  `MainData.isDtCoeff_BW` below.
* **H9, `hdivfree`.**  `shiftedDivergence_realTransport_eq_zero` (`Cancellation.lean`, item 50)
  gives it from componentwise differentiability of the field alone, once `F` is known to be the
  free-transport pullback `𝓕_ε(t,z,v) = E_ε(t, z + t·v)` of `def:P08-field`.  `MainData.divfree`
  below; the two hypotheses it spends are `hFpull` and `hEdiff`, and `hFpull` **is**
  `def:P08-field`.

Everything else — H1, H3, H4, H7, H8, H10 — is carried unchanged.  H2 and H5 are `ass:P08-R`(Rb)
and `ass:P08-S`, which the source assumes too, so carrying them is faithful rather than weaker.

⚠️ **The bundle is satisfiable by the all-zero datum.**  A witness that closes
`MATH-P08-decomp-nonvacuity` must therefore carry an explicit nondegeneracy conclusion — and one
does, as of 2026-08-09: `Nonlinear.Witness.witnessMainData` is a term of this structure and
`Nonlinear.Witness.witness_nondegenerate` is the nondegeneracy, eleven conjuncts at every
multi-index, the load-bearing one being `BLw α ≠ LBW α`.  Read those two declarations
(`Gevrey/Nonlinear/Witness.lean`) for what a closing witness carries; the plan behind them is
`_formalization/p08_stageBC_witness.blueprint.md`.

*(Until 2026-08-09 this paragraph sent the reader to
`_formalization/p08_decomp_witness.blueprint.md` instead.  That blueprint's design held
`σ = lam = 0`, was **declined at the human gate** for exactly that reason, and is superseded by
the Stage B+C blueprint; the witness that landed is free in both parameters.)*

## The `E = F` identification — this is where `4c576d0`'s promise is kept

`decomposition_composed` binds the coefficient field `E` (which defines `L` in Step 4) and the
drift field `F` of Step 5 **independently**, so its `calC Bwα BLwα LBwα` is
`⟪B w_α, B L_E w_α − L_F B w_α⟫`, a genuine commutator only when the two fields agree
(finding F-A, recorded on `eq:P08-Cdef`'s alignment row).  `MainData` ties them:

* `Efield : X d → (Fin d → ℝ)` is the real field on the box, and `hEfield` says its complexification
  is `fieldOfCoeff (fieldSymbol W ρ)` read through `boxToTorus`;
* `hFpull` says `Fdrift` is its free-transport pullback, which is `def:P08-field`;
* `E` is instantiated at `fieldSymbol W ρ`, the same field.

`hEfield` is what forces `E_ε(t,·)` to be **real**, and that is why `hWre`/`hWev` appear on
`thm:P08-main` — `skewIntegrand`'s field has codomain `Fin d → ℝ` by type.  Register:
`MATH-P08-Wreal`, whose trigger names exactly this second consumer.  Defining `Efield` from
`fieldSymbol W ρ` by taking real parts instead would require `lem:P08-real`(ii) as a theorem, i.e.
the conjugate-symmetry-to-realness step of `MATH-P08-conjsym-open`; gate G74-F declined it.

## Why one flat structure and not two

The approved blueprint splits this into a per-`α` `DecompWitness` and an outer `MainData`.  A flat
bundle whose fields are **families over multi-indices** is used here instead, because every object
`lem:P08-S` needs at `β` is the same object item 69 needs at `α − β`: `w_β`, `L w_β`, `B L w_β`,
`𝒟ₜ w_β`, `𝓕_j w_{β−e_j}` and `v^β L g` are one family each, read at a shifted index.  The two-layer
shape would duplicate all of them.  This also makes the sharing *stronger* than the per-`α` shape:
one `f`, one `g = S_ε f`, one `L g`, one lift `G`, one descent map, for every `α` at once — which
is what the source has.  Only the symbol images `T_{∂^β σ_ε}(·)` are genuinely two-index, and they
are carried as two-index families.

## Regime

Every `d`, `m`, `ε`, `σ`, `lam`, `s`, `t`.  The structure asserts no inequality and no positivity;
`thm:P08-main`'s side conditions live on the theorem, not here.  **No `LDParameters`.**

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `ass:P08-R`, `ass:P08-S`, `def:P08-Seps`,
`def:P08-field`, `prop:P08-decomp`, `lem:P08-annih`.
-/

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier FieldTrace MultiIndex Geometry CoordSobolev RegularizedVP
open LandauDamping.Background SchwartzMap
open scoped ComplexConjugate ContDiff SchwartzMap

noncomputable section

variable {d : ℕ}

/-! ## Two index facts the bundle is read through -/

/-- `Finset.Iic α` sits inside `multiIndexLeDeg d m` whenever `α` does: the total degree is
monotone.  This is what lets `MainData`'s hypotheses be stated once over `multiIndexLeDeg d m` and
consumed by `decomposition_composed`, which quantifies over `Finset.Iic α`. -/
theorem mem_multiIndexLeDeg_of_mem_Iic {m : ℕ} {α γ : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d m) (hγ : γ ∈ Finset.Iic α) : γ ∈ multiIndexLeDeg d m := by
  rw [mem_multiIndexLeDeg] at hα ⊢
  exact le_trans (Finset.sum_le_sum fun j _ => mem_Iic_pi.mp hγ j) hα

/-- Truncated `ℕ` subtraction does not raise the total degree, so every `α − β` and every
`α − e_j` stays in `multiIndexLeDeg d m`.  No hypothesis `β ≤ α` is needed. -/
theorem mem_multiIndexLeDeg_sub {m : ℕ} {α : Fin d → ℕ} (β : Fin d → ℕ)
    (hα : α ∈ multiIndexLeDeg d m) : (α - β : Fin d → ℕ) ∈ multiIndexLeDeg d m := by
  rw [mem_multiIndexLeDeg] at hα ⊢
  exact le_trans (Finset.sum_le_sum fun j _ => Nat.sub_le (α j) (β j)) hα

/-- **`𝒟ₜ` of the velocity-weighted lift, in the two spellings that must meet.**

`decomposition_composed` states its `𝒟ₜ w_α` hypothesis at
`fun z v' => v^α(v') · (dtLift G)(z, v')`, while `isDtCoeff_of_shiftedVelocityDeriv` wants
`dtLift G'` for a single torus-level representative `G'`.  Taking `G' = v^γ·G` makes them the same
function, by `rfl`.  Stated rather than left implicit, because it is the only place the H6
discharge touches the shape of item 69's hypothesis. -/
theorem dtLift_velocityMonomial_mul (γ : Fin d → ℕ)
    (G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    dtLift (fun x v => velocityMonomial γ v * G x v)
      = fun z v' => velocityMonomial γ (toEuclid d v') * dtLift G z v' := rfl

/-! ## The bundle -/

/-- **`thm:P08-main`'s datum bundle** — `prop:P08-decomp`'s hypotheses at `σ + 1` and
`E = fieldSymbol W ρ`, together with everything `cor:P08-maincomm`, `lem:P08-V` and `lem:P08-S`
add, less H6 and H9.  See the module docstring for the class-by-class disposition.

Read the field groups as: the profiles and their names (`ass:P08-R`(Rb), `def:P08-Seps`), the
coefficient relations (H1, H3, H4, `IsWeightCoeff`), the regularity gates (H5 = `ass:P08-S`), the
`𝒟ₜ` data (H6, discharged below into `IsDtCoeff`), the transport field (`def:P08-field`, and the
`E = F` identification), and the descent gates of `lem:P08-drift` (H7, H8, H10). -/
structure MainData (d m : ℕ) (ε σ lam s t : ℝ) : Type where
  /-- The profile `f_ε(t)` of `ass:P08-R`. -/
  f : CylinderL2 d d
  /-- `g = S_ε f_ε(t)`, the regularized profile of `def:P08-Seps`. -/
  g : CylinderL2 d d
  /-- `L g = 𝓕_ε(t)·𝒟ₜ g`, the transport image. -/
  Lg : CylinderL2 d d
  /-- `S_ε L g`. -/
  SepsLg : CylinderL2 d d
  /-- The interaction Fourier coefficients `Ŵ` of `ass:P08-W`. -/
  W : (Fin d → ℤ) → ℂ
  /-- The density coefficients `ρ̂` of `eq:P08-rhoE`. -/
  rho : (Fin d → ℤ) → ℂ
  /-- The **real** force field `E_ε(t,·)` on the `2π`-box. -/
  Efield : X d → (Fin d → ℝ)
  /-- The drift field of `lem:P08-drift`, on the box, in `skewIntegrand`'s shape. -/
  Fdrift : X d → X d → (Fin d → ℝ)
  /-- The descent map of `eq:P08-topgone`. -/
  descend : (X d → X d → ℂ) → CylinderL2 d d
  /-- The torus-level representative of `g`. -/
  G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ
  /-- The torus-level representative of `B w_γ`. -/
  GB : (Fin d → ℕ) → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ
  /-- `𝒟ₜ g` at the lift level. -/
  Dt : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ
  /-- `𝒟ₜ w_γ` at the lift level. -/
  DtwLift : (Fin d → ℕ) → Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ
  /-- `𝒟ₜ B w_γ` at the lift level. -/
  DtBLift : (Fin d → ℕ) → Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ
  /-- The position leg of the `𝒟ₜ` bridge at `w_γ` (`DtBridgeRegular`'s `Dz`). -/
  Dzw : (Fin d → ℕ) → Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ
  /-- The position leg of the `𝒟ₜ` bridge at `B w_γ`. -/
  DzB : (Fin d → ℕ) → Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ
  /-- The Schwartz fibres of `w_γ` (`DtBridgeRegular`'s `b`). -/
  bw : (Fin d → ℕ) → (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)
  /-- The Schwartz fibres of `B w_γ`. -/
  bB : (Fin d → ℕ) → (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)
  /-- `𝒟ₜ g` as an `L²` family. -/
  Dtg : Fin d → CylinderL2 d d
  /-- `u_γ = v^γ f_ε(t)`. -/
  uu : (Fin d → ℕ) → CylinderL2 d d
  /-- `B u_γ`. -/
  Buu : (Fin d → ℕ) → CylinderL2 d d
  /-- `S_ε u_γ`. -/
  Sepsu : (Fin d → ℕ) → CylinderL2 d d
  /-- `B S_ε u_γ`. -/
  BSepsu : (Fin d → ℕ) → CylinderL2 d d
  /-- `w_γ = v^γ g`. -/
  ww : (Fin d → ℕ) → CylinderL2 d d
  /-- `B w_γ`. -/
  BW : (Fin d → ℕ) → CylinderL2 d d
  /-- `L w_γ`. -/
  Lw : (Fin d → ℕ) → CylinderL2 d d
  /-- `B L w_γ`. -/
  BLw : (Fin d → ℕ) → CylinderL2 d d
  /-- `L B w_γ`, the other half of the commutator. -/
  LBW : (Fin d → ℕ) → CylinderL2 d d
  /-- `𝒟ₜ w_γ` as an `L²` family. -/
  DtwEl : (Fin d → ℕ) → Fin d → CylinderL2 d d
  /-- `𝒟ₜ B w_γ` as an `L²` family. -/
  DtBW : (Fin d → ℕ) → Fin d → CylinderL2 d d
  /-- `𝓕_{ε,j} w_{γ−e_j}`. -/
  Fw : (Fin d → ℕ) → Fin d → CylinderL2 d d
  /-- `B(𝓕_{ε,j} w_{γ−e_j})`. -/
  BFw : (Fin d → ℕ) → Fin d → CylinderL2 d d
  /-- `v^γ L g`. -/
  vaLg : (Fin d → ℕ) → CylinderL2 d d
  /-- `B(v^γ L g)`. -/
  BvaLg : (Fin d → ℕ) → CylinderL2 d d
  /-- `S_ε B(v^γ L g)`. -/
  SepsBvaLg : (Fin d → ℕ) → CylinderL2 d d
  /-- `v^γ S_ε L g`. -/
  vaSepsLg : (Fin d → ℕ) → CylinderL2 d d
  /-- `B(v^γ S_ε L g)` — the second slot of `𝒯_γ`. -/
  BvaSepsLg : (Fin d → ℕ) → CylinderL2 d d
  /-- `T_{∂^β_η σ_ε}(v^γ L g)`, the `𝒮ᵒᵘᵗ` symbol image. -/
  Tout : (Fin d → ℕ) → (Fin d → ℕ) → CylinderL2 d d
  /-- `B T_{∂^β_η σ_ε}(v^γ L g)`. -/
  ToutB : (Fin d → ℕ) → (Fin d → ℕ) → CylinderL2 d d
  /-- `T_{∂^β_η σ_ε} u_γ`, the `𝒮ⁱⁿ` symbol image. -/
  Tin : (Fin d → ℕ) → (Fin d → ℕ) → CylinderL2 d d
  /-- `B T_{∂^β_η σ_ε} u_γ`. -/
  TinB : (Fin d → ℕ) → (Fin d → ℕ) → CylinderL2 d d
  /-- `T_{∂^β_η σ_ε}(B L w_γ)` — the symbol **after** the weight, as `lem:P08-S`'s cores read it. -/
  TBLw : (Fin d → ℕ) → (Fin d → ℕ) → CylinderL2 d d
  /-- `T_{∂^β_η σ_ε}(B 𝓕_{ε,j} w_{γ−e_j})`. -/
  TBFw : (Fin d → ℕ) → (Fin d → ℕ) → Fin d → CylinderL2 d d
  /-- The `C^∞` lift of `B w_γ` that the descent gates of `lem:P08-drift` are stated at. -/
  ulift : (Fin d → ℕ) → X d → X d → ℂ
  -- ▸ H2 = `ass:P08-R`(Rb): velocity moments and measurability
  /-- `ass:P08-R`(Rb) at `f_ε(t)`. -/
  hmomf : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
    Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff f k v‖)
  /-- Measurability of `f_ε(t)`'s fibres. -/
  hmeasf : ∀ k : Fin d → ℤ,
    AEStronglyMeasurable (fiberCoeff f k) (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- `ass:P08-R`(Rb) at `g = S_ε f`. -/
  hmomg : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
    Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff g k v‖)
  /-- Measurability of `g`'s fibres. -/
  hmeasg : ∀ k : Fin d → ℤ,
    AEStronglyMeasurable (fiberCoeff g k) (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- `ass:P08-R`(Rb) at `L g`. -/
  hmomLg : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
    Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff Lg k v‖)
  /-- Measurability of `L g`'s fibres. -/
  hmeasLg : ∀ k : Fin d → ℤ,
    AEStronglyMeasurable (fiberCoeff Lg k) (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- `ass:P08-R`(Rb) at `S_ε L g`. -/
  hmomSepsLg : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
    Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff SepsLg k v‖)
  /-- Measurability of `S_ε L g`'s fibres. -/
  hmeasSepsLg : ∀ k : Fin d → ℤ,
    AEStronglyMeasurable (fiberCoeff SepsLg k) (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- Summability of the field modes, `eq:P08-rhoE`. -/
  hE : Summable fun l : Fin d → ℤ => ‖fieldSymbol W rho l‖
  /-- `‖Aρ_ε(t)‖ < ∞`, in the form `streamNormA` is built from. -/
  hrho : Summable fun k : Fin d → ℤ =>
    (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖rho k‖) ^ 2
  /-- `𝖤(t) < ∞`, fibrewise (§4's decision, in `abs_inner_commutator_le`'s idiom). -/
  hmemE : ∀ β ∈ multiIndexLeDeg d m, ∀ k, MemLp (energyFamily σ lam s f β k) 2
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- `𝖤(t) < ∞`, summably. -/
  hsumE : ∀ β ∈ multiIndexLeDeg d m,
    Summable fun k => fiberL2 (energyFamily σ lam s f β) k ^ 2
  /-- `𝖣(t) < ∞`, fibrewise. -/
  hmemD : ∀ β ∈ multiIndexLeDeg d m, ∀ k, MemLp (dissipFamily σ lam s f β k) 2
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- `𝖣(t) < ∞`, summably. -/
  hsumD : ∀ β ∈ multiIndexLeDeg d m,
    Summable fun k => fiberL2 (dissipFamily σ lam s f β) k ^ 2
  -- ▸ H3 = the naming equations
  /-- `u_γ = v^γ f_ε(t)`. -/
  hu : ∀ γ ∈ multiIndexLeDeg d m, (uu γ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
    fun p => velocityMonomial γ p.2 * (f : Cylinder d d → ℂ) p
  /-- `w_γ = v^γ g`. -/
  hw : ∀ γ ∈ multiIndexLeDeg d m, (ww γ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
    fun p => velocityMonomial γ p.2 * (g : Cylinder d d → ℂ) p
  /-- `v^γ L g`. -/
  hvaLg : ∀ γ ∈ multiIndexLeDeg d m, (vaLg γ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
    fun p => velocityMonomial γ p.2 * (Lg : Cylinder d d → ℂ) p
  /-- `v^γ S_ε L g`. -/
  hvaSepsLg : ∀ γ ∈ multiIndexLeDeg d m,
    (vaSepsLg γ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial γ p.2 * (SepsLg : Cylinder d d → ℂ) p
  /-- `G` represents `g` on the cylinder. -/
  hg : (g : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p => G p.1 p.2
  /-- `GB γ` represents `B w_γ` on the cylinder. -/
  hgB : ∀ γ ∈ multiIndexLeDeg d m,
    (BW γ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p => GB γ p.1 p.2
  /-- `L g = ∑_j 𝓕_{ε,j}(t, z+tv)·𝒟ₜ_j g`, `eq:P08-abbrev` (which is where `L := 𝓕_ε(t)·𝒟ₜ` is
  defined) read componentwise through `def:P08-field` (which defines `𝒟ₜ` and
  `𝓕_ε(t,z,v) := E_ε(t, z+tv)`).

  *Citation repair, 2026-08-09: this line cited `def:P08-L`, which resolves to no label in
  `IntakeTex/` — the only `P08-L` labels there are `rem:P08-L1` and `lem:P08-L2`, and neither is
  the definition of `L`.  Introduced by `d1ad95e`.  The componentwise spelling
  `L = ∑_j 𝓕_j(∂_{v_j} − t∂_{z_j})` also appears at `P08_energy_nonlinear_commutator_pedantic.tex`
  line 1253, inside the proof of `lem:P08-drift` and therefore unlabelled.* -/
  hLg : (Lg : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
    ∑ j, fieldOfCoeff (fieldSymbol W rho) (p.1 + torusShift (t • p.2)) j
      * (Dtg j : Cylinder d d → ℂ) p
  /-- `L w_γ = ∑_j 𝓕_{ε,j}(t, z+tv)·𝒟ₜ_j w_γ`. -/
  hLw : ∀ γ ∈ multiIndexLeDeg d m, (Lw γ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
    ∑ j, fieldOfCoeff (fieldSymbol W rho) (p.1 + torusShift (t • p.2)) j
      * (DtwEl γ j : Cylinder d d → ℂ) p
  /-- `L B w_γ = ∑_j 𝓕_{ε,j}(t, z+tv)·𝒟ₜ_j B w_γ`.  **This is the compatibility between item 69's
  descent characterization of `L B w_α` and item 66's field-product one** — the two are hypotheses
  about the *same* element `LBW γ`, which is what "`E = F`" means operationally. -/
  hLBWfield : ∀ γ ∈ multiIndexLeDeg d m,
    (LBW γ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff (fieldSymbol W rho) (p.1 + torusShift (t • p.2)) j
        * (DtBW γ j : Cylinder d d → ℂ) p
  /-- `𝓕_{ε,j} w_{γ−e_j}`. -/
  hFw : ∀ γ ∈ multiIndexLeDeg d m, ∀ j,
    (Fw γ j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      fieldOfCoeff (fieldSymbol W rho) (p.1 + torusShift (t • p.2)) j
        * (ww (γ - Pi.single j 1) : Cylinder d d → ℂ) p
  -- ▸ H1/H4 = the multiplier relations of `def:P08-Seps` and `eq:P08-sigma-deriv`
  /-- `def:P08-Seps` at `(f, g)`. -/
  hSepsfg : IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) f g
  /-- `def:P08-Seps` at `(L g, S_ε L g)`. -/
  hSepsLg : IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) Lg SepsLg
  /-- `def:P08-Seps` at `(u_γ, S_ε u_γ)`. -/
  hSepsu : ∀ γ ∈ multiIndexLeDeg d m,
    IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) (uu γ) (Sepsu γ)
  /-- `def:P08-Seps` at `(B v^γ L g, S_ε B v^γ L g)`. -/
  hSepsBvaLg : ∀ γ ∈ multiIndexLeDeg d m,
    IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) (BvaLg γ) (SepsBvaLg γ)
  /-- `def:P08-Seps` on the left slot, `S_ε B u_γ = B S_ε u_γ`. -/
  hSepsLeft : ∀ γ ∈ multiIndexLeDeg d m,
    IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) (Buu γ) (BSepsu γ)
  /-- `T_{∂^β_η σ_ε}` at `v^γ L g`. -/
  hTout : ∀ β ∈ multiIndexLeDeg d m, ∀ γ ∈ multiIndexLeDeg d m,
    IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) (vaLg γ) (Tout β γ)
  /-- `T_{∂^β_η σ_ε}` at `u_γ`. -/
  hTin : ∀ β ∈ multiIndexLeDeg d m, ∀ γ ∈ multiIndexLeDeg d m,
    IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) (uu γ) (Tin β γ)
  /-- `T_{∂^β_η σ_ε}` at `B L w_γ`. -/
  hTBLw : ∀ β ∈ multiIndexLeDeg d m, ∀ γ ∈ multiIndexLeDeg d m,
    IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) (BLw γ) (TBLw β γ)
  /-- `T_{∂^β_η σ_ε}` at `B 𝓕_{ε,j} w_{γ−e_j}`. -/
  hTBFw : ∀ β ∈ multiIndexLeDeg d m, ∀ γ ∈ multiIndexLeDeg d m, ∀ j,
    IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) (BFw γ j) (TBFw β γ j)
  -- ▸ the Sobolev-Gevrey weight, at `sigma + 1` (item 66's slot)
  /-- `B u_γ`. -/
  hBuu : ∀ γ ∈ multiIndexLeDeg d m, IsWeightCoeff (σ + 1) lam s (uu γ) (Buu γ)
  /-- `B S_ε u_γ`. -/
  hBSepsu : ∀ γ ∈ multiIndexLeDeg d m, IsWeightCoeff (σ + 1) lam s (Sepsu γ) (BSepsu γ)
  /-- `B w_γ`. -/
  hBW : ∀ γ ∈ multiIndexLeDeg d m, IsWeightCoeff (σ + 1) lam s (ww γ) (BW γ)
  /-- `B L w_γ`. -/
  hBLw : ∀ γ ∈ multiIndexLeDeg d m, IsWeightCoeff (σ + 1) lam s (Lw γ) (BLw γ)
  /-- `B 𝓕_{ε,j} w_{γ−e_j}`. -/
  hBFw : ∀ γ ∈ multiIndexLeDeg d m, ∀ j,
    IsWeightCoeff (σ + 1) lam s (Fw γ j) (BFw γ j)
  /-- `B v^γ L g`. -/
  hBvaLg : ∀ γ ∈ multiIndexLeDeg d m, IsWeightCoeff (σ + 1) lam s (vaLg γ) (BvaLg γ)
  /-- `B v^γ S_ε L g`. -/
  hBvaSepsLg : ∀ γ ∈ multiIndexLeDeg d m,
    IsWeightCoeff (σ + 1) lam s (vaSepsLg γ) (BvaSepsLg γ)
  /-- `B T_{∂^β_η σ_ε}(v^γ L g)`. -/
  hToutB : ∀ β ∈ multiIndexLeDeg d m, ∀ γ ∈ multiIndexLeDeg d m,
    IsWeightCoeff (σ + 1) lam s (Tout β γ) (ToutB β γ)
  /-- `B T_{∂^β_η σ_ε} u_γ`. -/
  hTinB : ∀ β ∈ multiIndexLeDeg d m, ∀ γ ∈ multiIndexLeDeg d m,
    IsWeightCoeff (σ + 1) lam s (Tin β γ) (TinB β γ)
  -- ▸ H5 = `ass:P08-S`, as `ProfileSliceRegular`
  /-- `ass:P08-S` at `u_γ`'s weighting. -/
  hregBuu : ∀ γ ∈ multiIndexLeDeg d m, ProfileSliceRegular d (Buu γ)
  /-- `ass:P08-S` at `S_ε u_γ`. -/
  hregSepsu : ∀ γ ∈ multiIndexLeDeg d m, ProfileSliceRegular d (Sepsu γ)
  /-- `ass:P08-S` at `B S_ε u_γ`. -/
  hregBSepsu : ∀ γ ∈ multiIndexLeDeg d m, ProfileSliceRegular d (BSepsu γ)
  /-- `ass:P08-S` at `w_γ`. -/
  hregww : ∀ γ ∈ multiIndexLeDeg d m, ProfileSliceRegular d (ww γ)
  /-- `ass:P08-S` at `B w_γ`. -/
  hregBW : ∀ γ ∈ multiIndexLeDeg d m, ProfileSliceRegular d (BW γ)
  /-- `ass:P08-S` at `L w_γ`. -/
  hregLw : ∀ γ ∈ multiIndexLeDeg d m, ProfileSliceRegular d (Lw γ)
  /-- `ass:P08-S` at `B L w_γ`. -/
  hregBLw : ∀ γ ∈ multiIndexLeDeg d m, ProfileSliceRegular d (BLw γ)
  /-- `ass:P08-S` at `L B w_γ`. -/
  hregLBW : ∀ γ ∈ multiIndexLeDeg d m, ProfileSliceRegular d (LBW γ)
  /-- `ass:P08-S` at `𝒟ₜ w_γ`. -/
  hregDtwEl : ∀ γ ∈ multiIndexLeDeg d m, ∀ j, ProfileSliceRegular d (DtwEl γ j)
  /-- `ass:P08-S` at `𝒟ₜ B w_γ`. -/
  hregDtBW : ∀ γ ∈ multiIndexLeDeg d m, ∀ j, ProfileSliceRegular d (DtBW γ j)
  /-- `ass:P08-S` at `𝓕_{ε,j} w_{γ−e_j}`. -/
  hregFw : ∀ γ ∈ multiIndexLeDeg d m, ∀ j, ProfileSliceRegular d (Fw γ j)
  /-- `ass:P08-S` at `B 𝓕_{ε,j} w_{γ−e_j}`. -/
  hregBFw : ∀ γ ∈ multiIndexLeDeg d m, ∀ j, ProfileSliceRegular d (BFw γ j)
  /-- `ass:P08-S` at `v^γ L g`. -/
  hregvaLg : ∀ γ ∈ multiIndexLeDeg d m, ProfileSliceRegular d (vaLg γ)
  /-- `ass:P08-S` at `B v^γ L g`. -/
  hregBvaLg : ∀ γ ∈ multiIndexLeDeg d m, ProfileSliceRegular d (BvaLg γ)
  /-- `ass:P08-S` at `S_ε B v^γ L g`. -/
  hregSepsBvaLg : ∀ γ ∈ multiIndexLeDeg d m, ProfileSliceRegular d (SepsBvaLg γ)
  /-- `ass:P08-S` at `v^γ S_ε L g`. -/
  hregvaSepsLg : ∀ γ ∈ multiIndexLeDeg d m, ProfileSliceRegular d (vaSepsLg γ)
  /-- `ass:P08-S` at `B v^γ S_ε L g`. -/
  hregBvaSepsLg : ∀ γ ∈ multiIndexLeDeg d m, ProfileSliceRegular d (BvaSepsLg γ)
  /-- `ass:P08-S` at `T_{∂^β σ_ε}(v^γ L g)`. -/
  hregTout : ∀ β ∈ multiIndexLeDeg d m, ∀ γ ∈ multiIndexLeDeg d m,
    ProfileSliceRegular d (Tout β γ)
  /-- `ass:P08-S` at `B T_{∂^β σ_ε}(v^γ L g)`. -/
  hregToutB : ∀ β ∈ multiIndexLeDeg d m, ∀ γ ∈ multiIndexLeDeg d m,
    ProfileSliceRegular d (ToutB β γ)
  /-- `ass:P08-S` at `T_{∂^β σ_ε} u_γ`. -/
  hregTin : ∀ β ∈ multiIndexLeDeg d m, ∀ γ ∈ multiIndexLeDeg d m,
    ProfileSliceRegular d (Tin β γ)
  /-- `ass:P08-S` at `B T_{∂^β σ_ε} u_γ`. -/
  hregTinB : ∀ β ∈ multiIndexLeDeg d m, ∀ γ ∈ multiIndexLeDeg d m,
    ProfileSliceRegular d (TinB β γ)
  /-- `ass:P08-S` at `T_{∂^β σ_ε}(B L w_γ)`. -/
  hregTBLw : ∀ β ∈ multiIndexLeDeg d m, ∀ γ ∈ multiIndexLeDeg d m,
    ProfileSliceRegular d (TBLw β γ)
  /-- `ass:P08-S` at `T_{∂^β σ_ε}(B 𝓕_{ε,j} w_{γ−e_j})`. -/
  hregTBFw : ∀ β ∈ multiIndexLeDeg d m, ∀ γ ∈ multiIndexLeDeg d m, ∀ j,
    ProfileSliceRegular d (TBFw β γ j)
  -- ▸ measurability of the mixed coefficients
  /-- Measurability of `u_γ`'s mixed coefficients. -/
  hmeasu : ∀ γ ∈ multiIndexLeDeg d m, ∀ k, Measurable (srcCoeffIntegral d d (uu γ) k)
  /-- Measurability of `w_γ`'s mixed coefficients. -/
  hmeasw : ∀ γ ∈ multiIndexLeDeg d m, ∀ k, Measurable (srcCoeffIntegral d d (ww γ) k)
  -- ▸ H6 = the `𝒟ₜ` bundle, discharged below into `IsDtCoeff`
  /-- `g`'s lift is `C^1`, which is what `𝒟ₜ` is taken of. -/
  hGsmooth : ContDiff ℝ 1 (fun p : X d × X d => dtLift G p.1 p.2)
  /-- `𝒟ₜ g` on the box. -/
  hDt : ∀ (j : Fin d) (y : X d) (v : EuclideanSpace ℝ (Fin d)),
    Dt j (Internal.TorusBox.boxToTorus y) v
      = shiftedVelocityDeriv t (dtLift G) y ((toEuclid d).symm v) j
  /-- `𝒟ₜ w_γ` on the box, at the velocity-weighted lift. -/
  hDtwLift : ∀ γ ∈ multiIndexLeDeg d m, ∀ (j : Fin d) (y : X d)
      (v : EuclideanSpace ℝ (Fin d)),
    DtwLift γ j (Internal.TorusBox.boxToTorus y) v
      = shiftedVelocityDeriv t
          (fun z v' => velocityMonomial γ (toEuclid d v') * dtLift G z v')
          y ((toEuclid d).symm v) j
  /-- `𝒟ₜ B w_γ` on the box. -/
  hDtBLift : ∀ γ ∈ multiIndexLeDeg d m, ∀ (j : Fin d) (y : X d)
      (v : EuclideanSpace ℝ (Fin d)),
    DtBLift γ j (Internal.TorusBox.boxToTorus y) v
      = shiftedVelocityDeriv t (dtLift (GB γ)) y ((toEuclid d).symm v) j
  /-- `𝒟ₜ g`'s `L²` family represents its lift. -/
  hDtg : ∀ j, (Dtg j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p => Dt j p.1 p.2
  /-- `𝒟ₜ w_γ`'s `L²` family represents its lift. -/
  hDtwEl : ∀ γ ∈ multiIndexLeDeg d m, ∀ j,
    (DtwEl γ j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p => DtwLift γ j p.1 p.2
  /-- `𝒟ₜ B w_γ`'s `L²` family represents its lift. -/
  hDtBW : ∀ γ ∈ multiIndexLeDeg d m, ∀ j,
    (DtBW γ j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p => DtBLift γ j p.1 p.2
  /-- The `𝒟ₜ`-bridge regularity bundle at `w_γ`; this is `ass:P08-S` reified. -/
  hbridgew : ∀ γ ∈ multiIndexLeDeg d m,
    DtBridgeRegular d (fun x v => velocityMonomial γ v * G x v) (Dzw γ) (bw γ)
  /-- The `𝒟ₜ`-bridge regularity bundle at `B w_γ`. -/
  hbridgeB : ∀ γ ∈ multiIndexLeDeg d m, DtBridgeRegular d (GB γ) (DzB γ) (bB γ)
  -- ▸ `def:P08-field` and the `E = F` identification
  /-- **`def:P08-field`.**  The drift field is the free-transport pullback of `E_ε(t,·)`. -/
  hFpull : ∀ (z v : X d) (j : Fin d), Fdrift z v j = Efield (z + t • v) j
  /-- **The `E = F` identification.**  `E_ε(t,·)` on the box is the coefficient field that defines
  `L`, read through `boxToTorus`.  Unsatisfiable unless `Ê_ε(t,·)` is real, which is why
  `thm:P08-main` threads `hWre`/`hWev`: `MATH-P08-Wreal`. -/
  hEfield : ∀ (x : X d) (j : Fin d), ((Efield x j : ℝ) : ℂ)
    = fieldOfCoeff (fieldSymbol W rho) (Internal.TorusBox.boxToTorus x) j
  /-- `lem:P08-annih`'s own hypothesis: componentwise differentiability of the field. -/
  hEdiff : ∀ j : Fin d, Differentiable ℝ (fun x : X d => Efield x j)
  -- ▸ H7, H8, H10 = `lem:P08-drift`'s gates and the descent identifications
  /-- `descend` realizes `B w_γ`. -/
  hBw : ∀ γ ∈ multiIndexLeDeg d m, descend (ulift γ) = BW γ
  /-- `descend` realizes `L B w_γ` from the skew integrand. -/
  hLBw : ∀ γ ∈ multiIndexLeDeg d m,
    descend (skewIntegrand t Fdrift (ulift γ)) = LBW γ
  /-- Smoothness of the lift. -/
  hulift : ∀ γ ∈ multiIndexLeDeg d m, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (ulift γ))
  /-- Smoothness of the drift field. -/
  hFsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : X d × X d => Fdrift p.1 p.2)
  /-- `lem:P08-drift` gate: `2π`-periodicity of the lift (`MATH-P08-drift-period-cover`). -/
  hper : ∀ γ ∈ multiIndexLeDeg d m, ZPeriodicLift (2 * Real.pi) (ulift γ)
  /-- `lem:P08-drift` gate: the `v`-decay flux vanishes. -/
  hdecay : ∀ γ ∈ multiIndexLeDeg d m, VDecayFlux t Fdrift (ulift γ)
  /-- `lem:P08-drift` gate: the shifted-divergence integration by parts. -/
  hIBP : ∀ γ ∈ multiIndexLeDeg d m, ShiftedDivIBP (2 * Real.pi) t Fdrift (ulift γ)
  /-- `lem:P08-drift` gate: the descent is an `L²` transport. -/
  htransport : ∀ γ ∈ multiIndexLeDeg d m,
    LiftL2Transport (2 * Real.pi) descend (ulift γ) (skewIntegrand t Fdrift (ulift γ))
  /-- H7 = `hureal`: the lift is real a.e. (`MATH-P08-conjsym-open`). -/
  hureal : ∀ γ ∈ multiIndexLeDeg d m,
    ∀ᵐ p ∂(volume : Measure (X d × X d)), (Function.uncurry (ulift γ) p).im = 0
  /-- The descent commutes with multiplication by `i`. -/
  hdescendI : ∀ γ ∈ multiIndexLeDeg d m,
    descend (fun z v => Complex.I * skewIntegrand t Fdrift (ulift γ) z v)
      = Complex.I • descend (skewIntegrand t Fdrift (ulift γ))
  /-- The `i`-twisted transport gate. -/
  htransportI : ∀ γ ∈ multiIndexLeDeg d m,
    LiftL2Transport (2 * Real.pi) descend (ulift γ)
      (fun z v => Complex.I * skewIntegrand t Fdrift (ulift γ) z v)

namespace MainData

variable {m : ℕ} {ε σ lam s t : ℝ}

/-! ## `def:P08-Seps` in item 37's spelling -/

/-- `hSepsfg` read on `Background.srcFourier` of the fibres, which is the spelling
`lem:P08-vSeps-norm` (item 37) takes.  The two are the same statement:
`srcCoeffIntegral_eq_srcFourier_fiberCoeff`. -/
theorem seps_fibre (D : MainData d m ε σ lam s t) (k : Fin d → ℤ)
    (ζ : EuclideanSpace ℝ (Fin d)) :
    Background.srcFourier (fiberCoeff D.g k) ζ
      = ((sepsSymbol ε k ζ : ℝ) : ℂ) * Background.srcFourier (fiberCoeff D.f k) ζ := by
  have h := D.hSepsfg k ζ
  rwa [srcCoeffIntegral_eq_srcFourier_fiberCoeff, srcCoeffIntegral_eq_srcFourier_fiberCoeff] at h

/-! ## H6 — the `𝒟ₜ` bundle discharged into `IsDtCoeff` -/

/-- The velocity-weighted lift represents `w_γ`: `hw` composed with `hg`.  This is the
representative identification `isDtCoeff_of_shiftedVelocityDeriv` asks for. -/
theorem rep_ww (D : MainData d m ε σ lam s t) {γ : Fin d → ℕ}
    (hγ : γ ∈ multiIndexLeDeg d m) :
    (D.ww γ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => (fun x v => velocityMonomial γ v * D.G x v) p.1 p.2 := by
  filter_upwards [D.hw γ hγ, D.hg] with p h1 h2
  rw [h1, h2]

/-- **H6, discharged at `w_γ`.**  `isDtCoeff_of_shiftedVelocityDeriv` turns item 69's pointwise
`𝒟ₜ` characterization into the `srcCoeffIntegral` statement `cor:P08-maincomm` and `lem:P08-S`
consume.  `MATH-P08-Dt-carrier-seam` was closed by that bridge; this is its first consumer. -/
theorem isDtCoeff_ww (D : MainData d m ε σ lam s t) {γ : Fin d → ℕ}
    (hγ : γ ∈ multiIndexLeDeg d m) : IsDtCoeff t (D.ww γ) (D.DtwEl γ) :=
  isDtCoeff_of_shiftedVelocityDeriv t (D.ww γ) (D.DtwEl γ)
    (fun x v => velocityMonomial γ v * D.G x v) (D.Dzw γ) (D.bw γ) (D.DtwLift γ)
    (D.hbridgew γ hγ) (D.rep_ww hγ) (D.hDtwLift γ hγ) (D.hDtwEl γ hγ)

/-- **H6, discharged at `B w_γ`.**  The second `IsDtCoeff` that `cor:P08-maincomm` needs, from the
bridge bundle at `B w_γ`'s own representative. -/
theorem isDtCoeff_BW (D : MainData d m ε σ lam s t) {γ : Fin d → ℕ}
    (hγ : γ ∈ multiIndexLeDeg d m) : IsDtCoeff t (D.BW γ) (D.DtBW γ) :=
  isDtCoeff_of_shiftedVelocityDeriv t (D.BW γ) (D.DtBW γ) (D.GB γ) (D.DzB γ) (D.bB γ)
    (D.DtBLift γ) (D.hbridgeB γ hγ) (D.hgB γ hγ) (D.hDtBLift γ hγ) (D.hDtBW γ hγ)

/-! ## H9 — `hdivfree` discharged by `lem:P08-annih` -/

/-- **H9, discharged.**  `lem:P08-annih` (`eq:P08-divfree`, item 50) at the packet's own field:
`𝒟ₜ·𝓕_ε = 0` because `𝓕_ε` is the free-transport pullback of a differentiable real field.

The two hypotheses spent are `hFpull` — which **is** `def:P08-field` — and `hEdiff`, which is
`lem:P08-annih`'s own hypothesis and is `MATH-P08-fieldC1-open` carried honestly.  Nothing else
about the field is used, which is `rem:P08-kinematics`. -/
theorem divfree (D : MainData d m ε σ lam s t) (z v : X d) :
    shiftedDivergence t (fun z' v' j => ((D.Fdrift z' v' j : ℝ) : ℂ)) z v = 0 := by
  have hfun : (fun (z' : X d) (v' : X d) (j : Fin d) => ((D.Fdrift z' v' j : ℝ) : ℂ))
      = fun (z' : X d) (v' : X d) (j : Fin d) => ((D.Efield (z' + t • v') j : ℝ) : ℂ) := by
    funext z' v' j
    rw [D.hFpull z' v' j]
  rw [hfun]
  exact shiftedDivergence_realTransport_eq_zero D.hEdiff t z v

end MainData

end

end LandauDamping.Nonlinear
