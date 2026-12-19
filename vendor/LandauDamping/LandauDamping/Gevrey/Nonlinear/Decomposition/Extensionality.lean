import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Extensionality
import LandauDamping.Gevrey.Nonlinear.Commutator
import LandauDamping.Gevrey.Nonlinear.DtBridge
import LandauDamping.Gevrey.Nonlinear.VelocityExpansion

/-!
# P08 slice 10 — coefficient extensionality on the cylinder, and the two multiplier facts it buys

The infrastructure layer of `prop:P08-decomp`
(`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, `sec:P08-decomp`).  Nothing here is
`prop:P08-decomp` itself; what is here is the reason the proposition can be proved as an identity
between **`CylinderL2` elements** rather than between integrals.

## Why extensionality is the whole trick

Items 34/35 (`eq:P08-vSeps`, `eq:P08-vSeps-comm`) and item 67 (`eq:P08-leibniz`) all conclude
*coefficient* identities: an equation between `srcCoeffIntegral`s, one mode and one frequency at a
time.  The source's Steps 1, 3 and 4 then pair those identities against `B u_α`, which naively
requires exchanging a `∑'_k ∫_η` with a finite `β`-sum — i.e. Fubini and a summability side
condition at every step.

`cylinderL2_ext_of_srcCoeffIntegral` removes all of that: two elements of `CylinderL2 d d` with the
same mixed coefficients at every `(k, η)` **are the same element**.  So each step becomes an
equation in `CylinderL2 d d`, and the pairings then come apart by `inner_sub_left`,
`inner_sum_right` and `inner_smul_left`, which are algebra.  **No `∫ ∑ = ∑ ∫`, no Fubini and no
summability hypothesis appears anywhere in slice 10 as a consequence.**

The mechanism is the balanced source-normalized Plancherel identity at `n = d`
(`plancherel_sourceNormalized_of_dim_eq`, whose dilation constant is `1` there): if every mode's
coefficient slice of `A - B` vanishes a.e., every mode's `L²_η` mass vanishes, hence
`boxNorm d d (A - B) = 0`, hence `A = B`.

## The regularity-free half of that layer is now `AnalysisBase`'s

**Until 2026-08-10 this module also declared `cylinderL2_ext_of_srcCoeff_ae`, `srcCoeff_finset_sum`,
`coeFn_finset_sum_smul`, `cylinderL2_ext_finset_sum_smul_ae` and
`cylinderL2_ext_sub_finset_sum_smul_ae`**, in the `CylinderFourier` namespace, and the section below
described the promotion of "everything in this file except `srcCoeffIntegral_velocityMul`" as owed.
Those five are now `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Extensionality.lean`,
unchanged and under the same names, imported above; register `PROM-P08-selfadjoint`, partially
delivered.

**The other four `CylinderFourier` declarations stayed, and the reason is a hypothesis, not a
namespace.**  `cylinderL2_ext_of_srcCoeffIntegral`, `cylinderL2_eq_finset_sum_smul`,
`cylinderL2_eq_sub_finset_sum_smul` and `inner_multiplier_real_symm` each hypothesize
`ProfileSliceRegular` (`ass:P08-S` reified, `Gevrey/Nonlinear/Interface.lean`), which `AnalysisBase`
does not have and which no promotion entry names.  Moving them would mean either promoting that
bundle too — it has ten consumers here and its docstring is P08 provenance — or weakening the
hypothesis to the single field they spend, which is a *statement* edit a promotion may not make.  So
the split is: extensionality that needs no regularity went, extensionality that needs `ass:P08-S`
stayed.

## `IsMultCoeff` does not redefine `IsWeightCoeff`

`IsWeightCoeff σ lam s w Bw` (`Gevrey/Nonlinear/Commutator.lean`) is *definitionally*
`IsMultCoeff (fun k η => (B(t,·) : ℂ)) w Bw`, and `isWeightCoeff_iff_isMultCoeff` is `Iff.rfl`.  So
items 65/66 keep the name they carry and nothing about them changes; `IsMultCoeff` only names the
same shape at the other symbols slice 10 needs (`σ_ε` and its frequency derivatives `∂^β_η σ_ε`).

⚠️ `IsDtCoeff` is the **componentwise** analogue (a family indexed by `j : Fin d`, with the symbol
`i(η − tk)_j`) and is *not* an `IsMultCoeff`.  It is deliberately left alone.

## Step 2 of `prop:P08-decomp` is proved here, and it is the first such proof

`inner_multiplier_real_symm` is the tex's Step 2 — "`S_ε` is self-adjoint, and it commutes with
`B`" — in the form *a Fourier multiplier with a **real** symbol is self-adjoint*.  It follows from
`plancherel_inner_sourceNormalized` and nothing else: no integrability, no summability, and no part
of item 68.

⚠️ **This supersedes an assumed structure field.**  `RegularizedVP.Field`'s `Seps_selfAdjoint`
(`RegularizedVP/Field.lean`) is a *hypothesis* of a structure, stated on `H_phys d`, and it is what
`l2_skew_cancellation` consumes.  The two live on different carriers and the field is not to be
deleted — Stage-7 ports depend on it — but a reader will find two objects making the same claim with
different status.  The relationship is recorded as `PROM-P08-selfadjoint` in
`_formalization/deferrals.yaml`.

⚠️ **The supersession was examined on 2026-08-10 and deliberately not acted on.**  Until that date
this section, and the register entry, said the promotion target was "nothing in this file except
`srcCoeffIntegral_velocityMul` carries Landau-damping content, and the rest belongs beside
`AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Coefficient.lean`".  Removing the assumed
field is **not available**, and the obstruction is sharper than "different carriers":
`RegularizedVP.Field.SepsPhys` is an *arbitrary function field* `H_phys d → H_phys d`, with no
definitional tie to a Fourier multiplier at all, so `inner_multiplier_real_symm` cannot discharge
`Seps_selfAdjoint` for it under any hypothesis.  Discharging it would first require defining
`SepsPhys` as the multiplier and bridging `H_phys d` to `CylinderL2 d d` — a construction, not a
bookkeeping edit.  The field stays, and this theorem remains the first *proof* of the statement on
its own carrier.

**UPDATED at the P16a landing (2026-08-21): half of that obstruction is gone, and the entry is
still open.**  The carrier half is discharged — `H_phys d` **is** `CylinderL2 d d` now, by `rfl`
(`RegularizedVP.hPhys_eq_cylinderL2`), because P16a item 1 pinned the carrier's base measure to
`CylinderFourier.cylinderMeasure d d` and closed `MATH-torus-instance`.  So the sentence above
about bridging two `Lp` types no longer describes anything.  What remains is the part that was
always the sharper obstruction: `SepsPhys` is an arbitrary function, so there is nothing to apply
`inner_multiplier_real_symm` *to*.  Defining `SepsPhys` as `SepsXast`'s physical avatar is P16b
item 28, and only then does `PROM-P08-selfadjoint`'s promotion condition fire.

## The one genuinely Landau-damping lemma

`srcCoeffIntegral_velocityMul` is the bridge `Gevrey/Nonlinear/VelocityWeight.lean` records as
missing ("nothing here commutes `v_j` past `fiberCoeff`").  It is supplied in the direction the
free-variable idiom makes available: the `L²` realization `G` of `v^γ F` is *named* by the caller
and tied to `F` by an a.e. equation, so no `MemLp` obligation is incurred here.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `prop:P08-decomp` Step 2 (`def:P08-Seps`,
the self-adjointness clause), and the coefficient-side plumbing `eq:P08-vSeps`/`eq:P08-vSeps-comm`
consume.
-/

namespace CylinderFourier

open MeasureTheory LandauDamping.Nonlinear
open scoped ComplexConjugate

noncomputable section

variable {d n : ℕ}

/-- **Coefficient extensionality, pointwise form** — the shape `prop:P08-decomp` uses.

`srcCoeffIntegral` is the *total* pointwise companion of the `Lp`-based `srcCoeff`, and
`coeFn_srcCoeff_eq_srcCoeffIntegral` identifies them a.e. per mode as soon as the mode's fibre is
integrable.  `ProfileSliceRegular` (`ass:P08-S` reified) supplies exactly that.

Regime: every `d`; the two regularity hypotheses are used only to pass from the pointwise
`srcCoeffIntegral` statement to the a.e. `srcCoeff` statement `cylinderL2_ext_of_srcCoeff_ae`
consumes.  No Landau-damping content. -/
theorem cylinderL2_ext_of_srcCoeffIntegral (A B : CylinderL2 d d)
    (hregA : ProfileSliceRegular d A) (hregB : ProfileSliceRegular d B)
    (h : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      srcCoeffIntegral d d A k η = srcCoeffIntegral d d B k η) :
    A = B := by
  refine cylinderL2_ext_of_srcCoeff_ae A B fun k => ?_
  filter_upwards [coeFn_srcCoeff_eq_srcCoeffIntegral d d A k (hregA.coeff_integrable k),
    coeFn_srcCoeff_eq_srcCoeffIntegral d d B k (hregB.coeff_integrable k)] with η h1 h2
  rw [h1, h2, h k η]

/-- **Extensionality against a finite linear combination** — the shape Steps 1 and 3 of
`prop:P08-decomp` need.  If every mixed coefficient of `A` is the corresponding finite combination
of the mixed coefficients of the `G i`, then `A` **is** that combination as an element.

Note which regularity is and is not required: `ass:P08-S` is asked of `A` and of each `G i`, and of
the sum **not at all** — the sum's coefficients are reached through `srcCoeff_finset_sum`, which is
a.e. linearity and needs no hypothesis.  That asymmetry is what keeps the `β`-sums of Steps 1 and 3
hypothesis-free.

Regime: every `d`, every index type and finite index set, every scalar family. -/
theorem cylinderL2_eq_finset_sum_smul {ι : Type*} (A : CylinderL2 d d) (s : Finset ι)
    (c : ι → ℂ) (G : ι → CylinderL2 d d)
    (hregA : ProfileSliceRegular d A) (hregG : ∀ i ∈ s, ProfileSliceRegular d (G i))
    (h : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      srcCoeffIntegral d d A k η = ∑ i ∈ s, c i * srcCoeffIntegral d d (G i) k η) :
    A = ∑ i ∈ s, c i • G i := by
  refine cylinderL2_ext_of_srcCoeff_ae A (∑ i ∈ s, c i • G i) fun k => ?_
  have hG : ∀ᵐ η : EuclideanSpace ℝ (Fin d) ∂(volume : Measure _), ∀ i ∈ s,
      srcCoeff d d (G i) (k, η) = srcCoeffIntegral d d (G i) k η :=
    (Filter.eventually_all_finset s).mpr fun i hi =>
      coeFn_srcCoeff_eq_srcCoeffIntegral d d (G i) k ((hregG i hi).coeff_integrable k)
  filter_upwards [coeFn_srcCoeff_eq_srcCoeffIntegral d d A k (hregA.coeff_integrable k),
    ae_slice_of_ae_coeffMeasure (srcCoeff_finset_sum s c G) k, hG] with η h1 h2 h3
  rw [h1, h2, h k η]
  exact Finset.sum_congr rfl fun i hi => by rw [h3 i hi]

/-- **Extensionality against `B` minus a finite linear combination** — the shape Step 3 of
`prop:P08-decomp` needs, where the punctured `β`-sum sits on the right of a subtraction.

Same asymmetry as `cylinderL2_eq_finset_sum_smul`: `ass:P08-S` on `A`, on `B` and on each `G i`,
and nothing on the sum.

Regime: every `d`, every index type and finite index set, every scalar family. -/
theorem cylinderL2_eq_sub_finset_sum_smul {ι : Type*} (A B : CylinderL2 d d) (s : Finset ι)
    (c : ι → ℂ) (G : ι → CylinderL2 d d)
    (hregA : ProfileSliceRegular d A) (hregB : ProfileSliceRegular d B)
    (hregG : ∀ i ∈ s, ProfileSliceRegular d (G i))
    (h : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      srcCoeffIntegral d d A k η
        = srcCoeffIntegral d d B k η - ∑ i ∈ s, c i * srcCoeffIntegral d d (G i) k η) :
    A = B - ∑ i ∈ s, c i • G i := by
  refine cylinderL2_ext_of_srcCoeff_ae A (B - ∑ i ∈ s, c i • G i) fun k => ?_
  have hG : ∀ᵐ η : EuclideanSpace ℝ (Fin d) ∂(volume : Measure _), ∀ i ∈ s,
      srcCoeff d d (G i) (k, η) = srcCoeffIntegral d d (G i) k η :=
    (Filter.eventually_all_finset s).mpr fun i hi =>
      coeFn_srcCoeff_eq_srcCoeffIntegral d d (G i) k ((hregG i hi).coeff_integrable k)
  filter_upwards [coeFn_srcCoeff_eq_srcCoeffIntegral d d A k (hregA.coeff_integrable k),
    coeFn_srcCoeff_eq_srcCoeffIntegral d d B k (hregB.coeff_integrable k),
    ae_slice_of_ae_coeffMeasure (srcCoeff_sub B (∑ i ∈ s, c i • G i)) k,
    ae_slice_of_ae_coeffMeasure (srcCoeff_finset_sum s c G) k, hG] with η h1 h2 h3 h4 h5
  rw [h1, h3]
  simp only [Pi.sub_apply]
  rw [h2, h4, h k η]
  refine congrArg _ (Finset.sum_congr rfl fun i hi => by rw [h5 i hi])

/-! ## Step 2 of `prop:P08-decomp` — a real-symbol multiplier is self-adjoint -/

/-- **`prop:P08-decomp` Step 2 (`def:P08-Seps`, the self-adjointness clause).**  A Fourier
multiplier with a **real** symbol is self-adjoint on `CylinderL2 d d`:

    ⟪A, T_μ C₀⟫ = ⟪T_μ A, C₀⟫ .

The tex's Step 2 asserts this for `S_ε` and adds "and `S_ε` commutes with `B`".  Stated at an
arbitrary real symbol `μ` it is *stronger* than the source's clause, and it also gives the
commutation for free: `B` and `S_ε` are both real symbols and scalars commute
(`LandauDamping.Nonlinear.isMultCoeff_comm`).

**Where the realness is spent, and nowhere else:** both pairings go to `∑'_k ∫_η conj(â)·ĉ` by
`plancherel_inner_sourceNormalized`, and the two integrands agree pointwise a.e. because
`conj(â)·(μ ĉ₀) = conj(μ â)·ĉ₀` needs exactly `conj (μ : ℂ) = μ`, i.e. `Complex.conj_ofReal`.  A
complex symbol would give `conj μ` on one side and `μ` on the other.

Regime: every `d`, every real symbol `μ` (no bound, no measurability, no smoothness), and any four
profiles satisfying `ass:P08-S`.  **No integrability and no summability beyond
`ProfileSliceRegular`**, because `plancherel_inner_sourceNormalized` is unconditional. -/
theorem inner_multiplier_real_symm
    (μ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (A A' C C₀ : CylinderL2 d d)
    (hregA : ProfileSliceRegular d A) (hregA' : ProfileSliceRegular d A')
    (hregC : ProfileSliceRegular d C) (hregC₀ : ProfileSliceRegular d C₀)
    (hC : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      srcCoeffIntegral d d C k η = ((μ k η : ℝ) : ℂ) * srcCoeffIntegral d d C₀ k η)
    (hA' : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      srcCoeffIntegral d d A' k η = ((μ k η : ℝ) : ℂ) * srcCoeffIntegral d d A k η) :
    (inner ℂ A C : ℂ) = (inner ℂ A' C₀ : ℂ) := by
  have hpl1 := plancherel_inner_sourceNormalized (d := d) (n := d) A C
  have hpl2 := plancherel_inner_sourceNormalized (d := d) (n := d) A' C₀
  have hsum : (∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin d),
        conj (srcCoeff d d A (k, η)) * srcCoeff d d C (k, η))
      = ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin d),
        conj (srcCoeff d d A' (k, η)) * srcCoeff d d C₀ (k, η) := by
    refine tsum_congr fun k => ?_
    refine integral_congr_ae ?_
    filter_upwards [coeFn_srcCoeff_eq_srcCoeffIntegral d d A k (hregA.coeff_integrable k),
      coeFn_srcCoeff_eq_srcCoeffIntegral d d A' k (hregA'.coeff_integrable k),
      coeFn_srcCoeff_eq_srcCoeffIntegral d d C k (hregC.coeff_integrable k),
      coeFn_srcCoeff_eq_srcCoeffIntegral d d C₀ k (hregC₀.coeff_integrable k)]
      with η hA hA'' hCc hC0
    rw [hA, hA'', hCc, hC0, hC k η, hA' k η, map_mul, Complex.conj_ofReal]
    ring
  rw [hpl1, hpl2] at hsum
  have h2pi : ((((2 * Real.pi) ^ d : ℝ)) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
    exact_mod_cast ne_of_gt hpos
  exact mul_left_cancel₀ h2pi hsum

end

end CylinderFourier

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier

noncomputable section

variable {d : ℕ}

/-! ## `IsMultCoeff` — the coefficient-side form of "`Th` is `T_μ h`" -/

/-- **`Th` is the `μ`-multiplier image of `h`, on the coefficient side.**  The same shape as
`IsWeightCoeff` (which is this at `μ = B(t,·)`, definitionally) and as `IsDtCoeff` (which is *not*
an instance — it is componentwise); everything in slice 10 is pointwise in `(k, η)`.

⚠️ **This is the packet's oldest open obligation, and `prop:P08-decomp` doubles its instance
count.** `S_ε` exists in this repository only as a coefficient symbol (`FieldTrace.Seps`);
`Gevrey/Nonlinear/SepsWitness.lean` builds the fibre pair but leaves an undischargeable
`Integrable (fiberCoeff Ψ k)`.  So `IsMultCoeff (σ_ε) h (S_ε h)` is carried as a hypothesis
wherever it is needed, never constructed.  Register: `MATH-P08-Seps-fibre-L1`,
`MATH-P08-Seps-witness`, and `MATH-P08-decomp-nonvacuity` for the joint exhibition problem. -/
def IsMultCoeff (μ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (h Th : CylinderL2 d d) : Prop :=
  ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
    srcCoeffIntegral d d Th k η = μ k η * srcCoeffIntegral d d h k η

/-- `IsWeightCoeff` **is** `IsMultCoeff` at the Sobolev–Gevrey symbol, definitionally.  Recorded as
an `Iff.rfl` so that items 65/66 keep the name they carry and no statement of theirs changes. -/
theorem isWeightCoeff_iff_isMultCoeff (σ lam s : ℝ) (w Bw : CylinderL2 d d) :
    IsWeightCoeff σ lam s w Bw
      ↔ IsMultCoeff (fun k η => ((sobolevGevreyWeight σ lam s k η : ℝ) : ℂ)) w Bw :=
  Iff.rfl

/-- **The multiplier image is unique** (given `ass:P08-S` on both candidates).  This is
`cylinderL2_ext_of_srcCoeffIntegral` in the shape slice 10 uses it, and it is what makes "`T_μ h`"
a well-defined phrase in a development where `T_μ` has no operator form.

Regime: every `d`, every symbol `μ` (real or complex), every `h`. -/
theorem IsMultCoeff.unique {μ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {h A B : CylinderL2 d d} (h₁ : IsMultCoeff μ h A) (h₂ : IsMultCoeff μ h B)
    (hregA : ProfileSliceRegular d A) (hregB : ProfileSliceRegular d B) :
    A = B :=
  cylinderL2_ext_of_srcCoeffIntegral A B hregA hregB fun k η => by rw [h₁ k η, h₂ k η]

/-- **Two multipliers commute**, on the coefficient side: if `Su = T_μ u`, `Bu = T_ν u` and
`BSu = T_ν (T_μ u)`, then `BSu = T_μ (T_ν u)` as well.

This is the tex's "`S_ε` commutes with `B`" clause of `prop:P08-decomp` Step 2, **proved** rather
than absorbed into a naming convention — the `velocityMul_transport_leibniz_filter` precedent.  The
content is `mul_comm` on the coefficients: both symbols are scalars.

Regime: every `d`, every pair of symbols. -/
theorem isMultCoeff_comm {μ ν : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {u Su Bu BSu : CylinderL2 d d}
    (hS : IsMultCoeff μ u Su) (hB : IsMultCoeff ν u Bu) (hBS : IsMultCoeff ν Su BSu) :
    IsMultCoeff μ Bu BSu := by
  intro k η
  rw [hBS k η, hS k η, hB k η]
  ring

/-- **A multiplier is linear on a finite combination.**  The unsigned companion of
`IsMultCoeff.sub_finset_sum_smul`; it is what applies `B(t, X)` to Step 1 of `prop:P08-decomp`,
where the `β`-sum is not punctured.

Regime and route: identical to `IsMultCoeff.sub_finset_sum_smul`, whose docstring explains why
`ass:P08-S` appears at all. -/
theorem IsMultCoeff.finset_sum_smul {ι : Type*}
    {μ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {A MA : CylinderL2 d d} {s : Finset ι} {c : ι → ℂ} {G MG : ι → CylinderL2 d d}
    (hA : A = ∑ i ∈ s, c i • G i)
    (hMA : IsMultCoeff μ A MA) (hMG : ∀ i ∈ s, IsMultCoeff μ (G i) (MG i))
    (hregA : ProfileSliceRegular d A) (hregG : ∀ i ∈ s, ProfileSliceRegular d (G i))
    (hregMA : ProfileSliceRegular d MA) (hregMG : ∀ i ∈ s, ProfileSliceRegular d (MG i)) :
    MA = ∑ i ∈ s, c i • MG i := by
  refine cylinderL2_ext_finset_sum_smul_ae MA s c MG fun k => ?_
  have hGco : ∀ᵐ η : EuclideanSpace ℝ (Fin d) ∂(volume : Measure _), ∀ i ∈ s,
      srcCoeff d d (G i) (k, η) = srcCoeffIntegral d d (G i) k η :=
    (Filter.eventually_all_finset s).mpr fun i hi =>
      coeFn_srcCoeff_eq_srcCoeffIntegral d d (G i) k ((hregG i hi).coeff_integrable k)
  have hMGco : ∀ᵐ η : EuclideanSpace ℝ (Fin d) ∂(volume : Measure _), ∀ i ∈ s,
      srcCoeff d d (MG i) (k, η) = srcCoeffIntegral d d (MG i) k η :=
    (Filter.eventually_all_finset s).mpr fun i hi =>
      coeFn_srcCoeff_eq_srcCoeffIntegral d d (MG i) k ((hregMG i hi).coeff_integrable k)
  filter_upwards [coeFn_srcCoeff_eq_srcCoeffIntegral d d MA k (hregMA.coeff_integrable k),
    coeFn_srcCoeff_eq_srcCoeffIntegral d d A k (hregA.coeff_integrable k),
    ae_slice_of_ae_coeffMeasure (srcCoeff_finset_sum s c G) k,
    hGco, hMGco] with η e1 e2 e3 e4 e5
  have hkey : srcCoeffIntegral d d A k η
      = ∑ i ∈ s, c i * srcCoeffIntegral d d (G i) k η := by
    rw [← e2, hA, e3]
    exact Finset.sum_congr rfl fun i hi => by rw [e4 i hi]
  have hRHS : (∑ i ∈ s, c i * srcCoeff d d (MG i) (k, η))
      = μ k η * ∑ i ∈ s, c i * srcCoeffIntegral d d (G i) k η := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [e5 i hi, hMG i hi k η]
    ring
  rw [e1, hMA k η, hkey, hRHS]

/-- **A multiplier is linear on a finite signed combination.**  If `A = B − ∑ c_i G_i` as elements
of `CylinderL2 d d` and `T_μ` is applied to each of `A`, `B` and the `G_i` (in the coefficient-side
sense of `IsMultCoeff`), then the images satisfy the same identity.

**Why this is not `map_sub`/`map_sum`:** `T_μ` has no operator form in this repository — it exists
only as the relation `IsMultCoeff`, whose two sides are `srcCoeffIntegral`s, i.e. *pointwise*
statements about a total Bochner integral.  Passing from the element identity `hA` to a pointwise
coefficient identity is exactly what needs `ass:P08-S`, because `srcCoeffIntegral` is additive only
where the fibres are integrable.  The route taken instead stays a.e. throughout
(`cylinderL2_ext_sub_finset_sum_smul_ae`), and `ProfileSliceRegular` is spent only on the
`srcCoeff ↔ srcCoeffIntegral` bridges.

This is what applies `B(t, X)` to `eq:P08-leibniz` in `eq:P08-vaLg` (blueprint item 71).

Regime: every `d`, every symbol `μ`, every finite index set; `ass:P08-S` on all six families, which
is `MATH-P08-decomp-nonvacuity`'s H5. -/
theorem IsMultCoeff.sub_finset_sum_smul {ι : Type*}
    {μ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    {A B MA MB : CylinderL2 d d} {s : Finset ι} {c : ι → ℂ} {G MG : ι → CylinderL2 d d}
    (hA : A = B - ∑ i ∈ s, c i • G i)
    (hMA : IsMultCoeff μ A MA) (hMB : IsMultCoeff μ B MB)
    (hMG : ∀ i ∈ s, IsMultCoeff μ (G i) (MG i))
    (hregA : ProfileSliceRegular d A) (hregB : ProfileSliceRegular d B)
    (hregG : ∀ i ∈ s, ProfileSliceRegular d (G i))
    (hregMA : ProfileSliceRegular d MA) (hregMB : ProfileSliceRegular d MB)
    (hregMG : ∀ i ∈ s, ProfileSliceRegular d (MG i)) :
    MA = MB - ∑ i ∈ s, c i • MG i := by
  refine cylinderL2_ext_sub_finset_sum_smul_ae MA MB s c MG fun k => ?_
  have hGco : ∀ᵐ η : EuclideanSpace ℝ (Fin d) ∂(volume : Measure _), ∀ i ∈ s,
      srcCoeff d d (G i) (k, η) = srcCoeffIntegral d d (G i) k η :=
    (Filter.eventually_all_finset s).mpr fun i hi =>
      coeFn_srcCoeff_eq_srcCoeffIntegral d d (G i) k ((hregG i hi).coeff_integrable k)
  have hMGco : ∀ᵐ η : EuclideanSpace ℝ (Fin d) ∂(volume : Measure _), ∀ i ∈ s,
      srcCoeff d d (MG i) (k, η) = srcCoeffIntegral d d (MG i) k η :=
    (Filter.eventually_all_finset s).mpr fun i hi =>
      coeFn_srcCoeff_eq_srcCoeffIntegral d d (MG i) k ((hregMG i hi).coeff_integrable k)
  filter_upwards [coeFn_srcCoeff_eq_srcCoeffIntegral d d MA k (hregMA.coeff_integrable k),
    coeFn_srcCoeff_eq_srcCoeffIntegral d d MB k (hregMB.coeff_integrable k),
    coeFn_srcCoeff_eq_srcCoeffIntegral d d A k (hregA.coeff_integrable k),
    coeFn_srcCoeff_eq_srcCoeffIntegral d d B k (hregB.coeff_integrable k),
    ae_slice_of_ae_coeffMeasure (srcCoeff_sub B (∑ i ∈ s, c i • G i)) k,
    ae_slice_of_ae_coeffMeasure (srcCoeff_finset_sum s c G) k,
    hGco, hMGco] with η e1 e2 e3 e4 e5 e6 e7 e8
  have hkey : srcCoeffIntegral d d A k η
      = srcCoeffIntegral d d B k η - ∑ i ∈ s, c i * srcCoeffIntegral d d (G i) k η := by
    rw [← e3, hA, e5]
    simp only [Pi.sub_apply]
    rw [e6, e4]
    exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [e7 i hi])
  have hRHS : (srcCoeff d d MB (k, η) - ∑ i ∈ s, c i * srcCoeff d d (MG i) (k, η))
      = μ k η * (srcCoeffIntegral d d B k η
          - ∑ i ∈ s, c i * srcCoeffIntegral d d (G i) k η) := by
    rw [e2, hMB k η, mul_sub, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
    rw [e8 i hi, hMG i hi k η]
    ring
  rw [e1, hMA k η, hkey, hRHS]

/-! ## The one bridge `VelocityWeight.lean` records as missing -/

/-- **`v^γ` past `fiberCoeff`.**  If `G` is an `L²` realization of `v^γ F` — named by the caller and
tied to `F` by an a.e. equation on `cylinderMeasure d d` — then the `k`-th torus-Fourier fibre of
`G` is `v^γ` times that of `F`.

The velocity monomial does not depend on the position variable, so it is a **constant** for the
torus integral and `mFourierCoeff_const_mul` takes it out; `ae_slice_of_ae_cylinderMeasure` is what
turns the cylinder-a.e. hypothesis into a per-velocity torus-a.e. one.

Regime: every `d`, every multi-index `γ`, every pair `(F, G)` satisfying the naming equation.  No
integrability and no measurability hypothesis — `mFourierCoeff` sees only a.e.-classes. -/
theorem fiberCoeff_velocityMul (γ : Fin d → ℕ) (F G : CylinderL2 d d)
    (hG : (G : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial γ p.2 * (F : Cylinder d d → ℂ) p) (k : Fin d → ℤ) :
    fiberCoeff G k =ᵐ[volume] fun v => velocityMonomial γ v * fiberCoeff F k v := by
  filter_upwards [ae_slice_of_ae_cylinderMeasure hG] with v hv
  rw [fiberCoeff, mFourierCoeff_congr_ae hv k, mFourierCoeff_const_mul]
  rfl

/-- **The seam `Gevrey/Nonlinear/VelocityWeight.lean` names as missing, supplied.**  The mixed
coefficient of an `L²` realization `G` of `v^γ F` is the source's `\widehat{v^γ f}` of the fibre of
`F`:

    \widehat{v^γ F}(k, ·) = srcFourierVelocityMul γ (fiberCoeff F k) .

That docstring says "nothing here commutes `v_j` past `fiberCoeff`", and states the obstruction as
`v_j · F` having to be `L²`.  The obstruction is dissolved rather than discharged: `G` is a *free
variable* of type `CylinderL2 d d` tied to `F` by `hG`, so the `MemLp` obligation stays with the
caller (where item 68 puts it) and nothing here proves one.  **This is the only declaration in this
module with Landau-damping content**, and it is what lets items 34/35 be read at
`φ = fiberCoeff Lg k` on the cylinder with no transport.

Regime: every `d`, `γ`, `k`; no regularity of `F` or `G` beyond the naming equation. -/
theorem srcCoeffIntegral_velocityMul (γ : Fin d → ℕ) (F G : CylinderL2 d d)
    (hG : (G : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial γ p.2 * (F : Cylinder d d → ℂ) p) (k : Fin d → ℤ) :
    srcCoeffIntegral d d G k = srcFourierVelocityMul γ (fiberCoeff F k) := by
  funext η
  rw [srcCoeffIntegral_eq_srcFourier_fiberCoeff, srcFourierVelocityMul_apply]
  exact srcFourier_congr_ae (fiberCoeff_velocityMul γ F G hG k) η

end

end LandauDamping.Nonlinear
