import Mathlib
import LandauDamping.Gevrey.Nonlinear.Cancellation
import LandauDamping.Gevrey.Nonlinear.Decomposition

/-!
# P08 slice 10 — the five steps of `prop:P08-decomp`

`sec:P08-decomp` of `IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex` (tex 1663–1830).  The
capstone identity `eq:P08-decomp` is assembled in `Gevrey/Nonlinear/Algebraic.lean`; what is here
are the five things it is assembled from, each stated as its own theorem so that the capstone's
proof is five rewrites.

| tex | here |
|---|---|
| Step 1, `eq:P08-step1` / `lem:P08-vSeps` at `γ = α` | `velocityMul_Seps_expand_elt` |
| Step 2, `def:P08-Seps`'s self-adjointness clause | `inner_Seps_symm` |
| Step 3, `eq:P08-step3` / `eq:P08-vSeps-comm` at `γ = α` | `Seps_velocityMul_expand_elt` |
| Step 4, `eq:P08-vaLg` (tex 1743–1748) | `B_velocityMul_Lg_eq`, `_filter` |
| Step 5, `eq:P08-topgone` (tex 1750–1752) | `inner_Bw_BLw_eq_commutator` |

## Steps 1, 3 and 4 are **element** identities, and that is the design

The repository's items 34/35 (`eq:P08-vSeps`, `eq:P08-vSeps-comm`) and 67 (`eq:P08-leibniz`) all
conclude identities of *coefficients* or of *pointwise values on the lift*.  Each step below lifts
its identity to an equality in `CylinderL2 d d` through
`Decomposition/Extensionality.lean`, and only the capstone pairs.  That is what removes every
Fubini and every summability side condition from `prop:P08-decomp`: `inner_sub_left`,
`inner_sum_right`, `inner_smul_left` are algebra, whereas `∑'_k ∫_η` against a finite `β`-sum is
not.

## Step 5 lands here, **before** the capstone, not after it

`eq:P08-topgone` is stated by the source as a "moreover" clause of `prop:P08-decomp` but is
*proved inside Step 5* and then used.  It is an **input** to `eq:P08-decomp`, not a corollary of it;
landing it afterwards would force Step 5 to be re-derived inside the capstone.

It is `lem:P08-drift`(ii) (item 57) at `H = CylinderL2 d d`, available by unification because
`Gevrey/Nonlinear/Cancellation.lean` and `RegularizedVP/SkewCancellation.lean` are stated over an
abstract complex inner-product space.  **No measure seam is crossed**: nothing here transports
`cylinderMeasure` to `volume`, and `MATH-torus-instance` is untouched.

## What is assumed rather than proved

Slice 10 is where the packet's standing obligations come due together.  Every hypothesis below is
one of the following, and `MATH-P08-decomp-nonvacuity` records the joint exhibition problem:

* `IsMultCoeff σ_ε` — `S_ε` exists only as a coefficient symbol (`MATH-P08-Seps-fibre-L1`,
  `MATH-P08-Seps-witness`);
* the naming equations `hvaLg`, `hu`, `hw`, `hFw`, `hLg`, `hLwγ` — to *name* `v^γ h` or `𝓕_j h` as
  a `CylinderL2` element you must already know it is `L²`, which is item 68's conclusion and
  therefore circular here;
* `IsMultCoeff (∂^β σ_ε)` for each `T_{∂^βσ_ε}` — the bounded-multiplier construction applies to
  `σ_ε` (which is `≤ 1`) and **not** to its derivatives;
* `ProfileSliceRegular` — `ass:P08-S` reified;
* the `𝒟ₜ` bundle `hDt`, `hDtw` — `MATH-P08-Seps-dtbundle`, which the register itself calls
  faithful because `ass:P08-S` literally assumes `𝒟ₜ S_ε f_ε` is Schwartz in `v`;
* `hureal` and the four gates of item 57 — `MATH-P08-conjsym-open`,
  `MATH-P08-drift-imaginary-gate`, `MATH-P08-fieldC1-open`.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `prop:P08-decomp`'s proof, tex 1734–1810
(`eq:P08-step1`, `eq:P08-vaLg`, `eq:P08-topgone`, `eq:P08-step3`, `eq:P08-step4`),
`lem:P08-vSeps`, `eq:P08-vSeps-comm`, `lem:P08-leibniz`, `lem:P08-drift`(ii).
-/

namespace LandauDamping.Nonlinear

open Geometry MeasureTheory CoordSobolev CylinderFourier FieldTrace MultiIndex RegularizedVP
open LandauDamping.Background
open scoped ComplexConjugate ContDiff

noncomputable section

variable {d : ℕ}

/-! ## The symbol family `∂^β_η σ_ε` -/

/-- **`∂^β_η σ_ε(k, ·)`**, the symbol of the multiplier `T_{∂^β_ησ_ε}` that `eq:P08-vSeps` produces.

At `β = 0` it is `σ_ε` itself (`sepsDerivSymbol_zero`), so `S_ε` is the `β = 0` member of the
family and Step 2 is `inner_multiplier_real_symm` at `μ = sepsDerivSymbol ε 0`.

It is **real-valued**, which is the whole reason Step 2 works; see `inner_multiplier_real_symm`.

Regime: every `d`, every `ε` (no sign hypothesis — `σ_ε` depends on `ε` only through `ε²`), every
multi-index `β`. -/
def sepsDerivSymbol (ε : ℝ) (β : Fin d → ℕ) :
    (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun k η => euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η

theorem sepsDerivSymbol_apply (ε : ℝ) (β : Fin d → ℕ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    sepsDerivSymbol ε β k η
      = euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η :=
  rfl

/-- The `β = 0` member of the family **is** `σ_ε`, so `S_ε = T_{∂^0_ησ_ε}` with no separate
convention. -/
@[simp]
theorem sepsDerivSymbol_zero (ε : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    sepsDerivSymbol ε (fun _ => 0) k η = sepsSymbol ε k η := by
  rw [sepsDerivSymbol_apply, euclidCoordDerivFamily_zero]

/-! ## Step 1 — `eq:P08-step1`, the element half -/

/-- **Step 1 of `prop:P08-decomp` (`lem:P08-vSeps` at `γ = α`, `h = Lg`; tex 1761–1765).**  As an
identity of `CylinderL2 d d` **elements**:

    v^α S_ε(Lg) = ∑_{β ≤ α} C(α,β) i^{|β|} T_{∂^β_ησ_ε}(v^{α-β} Lg).

The `β = 0` summand is `S_ε(v^α Lg)` (`multiChoose_self_zero`, `sepsDerivSymbol_zero`), which is the
tex's first term; the rest is the tex's punctured sum `∑_{0 ≠ β ≤ α}`.

The mathematics is item 34 (`srcFourierVelocityMul_sepsSymbol_expand`), read on the cylinder: the
mixed coefficient of an `L²` realization of `v^γ F` **is**
`srcFourierVelocityMul γ (fiberCoeff F k)` (`srcCoeffIntegral_velocityMul`), so item 34's
fibrewise hypothesis `hSeps` **is** the cylinder-level `IsMultCoeff σ_ε Lg SepsLg` with no
transport at all.  Coefficient extensionality then upgrades the
per-`(k, η)` identity to the element identity.

**Regularity is asked of the named objects, never of the sum**: `ass:P08-S` on `vaSepsLg` and on
each `Tout β`, and nothing on `∑ β, …` — `srcCoeff_finset_sum` is an unconditional a.e. law.

Regime: every `d`, every `ε` (no sign condition), every multi-index `α`.  The velocity-moment
hypotheses are the repository's disclosed form of the source's `⟨v⟩^{|α|}u ∈ L¹`, at **every** order
`p ≤ |α|`, unchanged from items 34/35; the source's Step 1 invokes them in prose ("(S) makes `g`
Schwartz in `v`").  `hSeps` is `def:P08-Seps` and is **assumed** — `MATH-P08-Seps-fibre-L1`. -/
theorem velocityMul_Seps_expand_elt {ε : ℝ} (α : Fin d → ℕ)
    (Lg SepsLg vaSepsLg : CylinderL2 d d)
    (vaLg Tout : (Fin d → ℕ) → CylinderL2 d d)
    (hvaSepsLg : (vaSepsLg : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial α p.2 * (SepsLg : Cylinder d d → ℂ) p)
    (hvaLg : ∀ γ ∈ Finset.Iic α, (vaLg γ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial γ p.2 * (Lg : Cylinder d d → ℂ) p)
    (hTout : ∀ β ∈ Finset.Iic α,
      IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) (vaLg (α - β)) (Tout β))
    (hregvaSepsLg : ProfileSliceRegular d vaSepsLg)
    (hregTout : ∀ β ∈ Finset.Iic α, ProfileSliceRegular d (Tout β))
    (hmomLg : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ ∑ j, α j →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff Lg k v‖))
    (hmeasLg : ∀ k : Fin d → ℤ,
      AEStronglyMeasurable (fiberCoeff Lg k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hmomSepsLg : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ ∑ j, α j →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff SepsLg k v‖))
    (hmeasSepsLg : ∀ k : Fin d → ℤ,
      AEStronglyMeasurable (fiberCoeff SepsLg k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSeps : IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) Lg SepsLg) :
    vaSepsLg = ∑ β ∈ Finset.Iic α,
      ((multiChoose α β : ℂ) * Complex.I ^ (∑ j, β j)) • Tout β := by
  refine cylinderL2_eq_finset_sum_smul vaSepsLg (Finset.Iic α)
    (fun β => (multiChoose α β : ℂ) * Complex.I ^ (∑ j, β j)) Tout hregvaSepsLg hregTout ?_
  intro k η
  have hsub : ∀ β : Fin d → ℕ, (α - β) ∈ Finset.Iic α := fun β =>
    mem_Iic_pi.mpr fun j => by
      simp only [Pi.sub_apply]
      exact Nat.sub_le (α j) (β j)
  have hSeps' : ∀ ζ : EuclideanSpace ℝ (Fin d),
      Background.srcFourier (fiberCoeff SepsLg k) ζ
        = ((sepsSymbol ε k ζ : ℝ) : ℂ) * Background.srcFourier (fiberCoeff Lg k) ζ := by
    intro ζ
    rw [← srcCoeffIntegral_eq_srcFourier_fiberCoeff, ← srcCoeffIntegral_eq_srcFourier_fiberCoeff]
    exact hSeps k ζ
  rw [srcCoeffIntegral_velocityMul α SepsLg vaSepsLg hvaSepsLg k,
    srcFourierVelocityMul_sepsSymbol_expand ε k α (hmomLg k) (hmeasLg k)
      (hmomSepsLg k) (hmeasSepsLg k) hSeps' η]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [hTout β hβ k η,
    srcCoeffIntegral_velocityMul (α - β) Lg (vaLg (α - β)) (hvaLg (α - β) (hsub β)) k]
  simp only [sepsDerivSymbol]
  ring

/-! ## Step 2 — `S_ε` is self-adjoint and commutes with `B` -/

/-- **Step 2 of `prop:P08-decomp` (tex 1774–1784).**  `S_ε` moves across the pairing:

    ⟪B u_α, S_ε B(v^α Lg)⟫ = ⟪B S_ε u_α, B(v^α Lg)⟫ .

This is `inner_multiplier_real_symm` at `μ = σ_ε`, i.e. self-adjointness of a Fourier multiplier
with a **real** symbol, and it is one line.

⚠️ **`BSepsuα` is `B S_ε u_α` and equally `S_ε B u_α`.**  The tex's "and `S_ε` commutes with `B`" is
not a separate fact here: `hSepsLeft` is stated *on `Buα`*, and `sobolevGevreyWeight` and
`sepsSymbol` are both scalars, so `IsMultCoeff σ_ε (B u) (B S_ε u)` and
`IsWeightCoeff (S_ε u) (B S_ε u)` are interderivable — that is
`Decomposition/Extensionality.lean`'s `isMultCoeff_comm`, which records the commutation as a
theorem rather than absorbing it into a naming convention.

Regime: every `d`, every `ε`, four profiles satisfying `ass:P08-S`.  **No integrability and no
summability**: `plancherel_inner_sourceNormalized` is unconditional. -/
theorem inner_Seps_symm {ε : ℝ}
    (Buα BSepsuα SepsBvaLg BvaLg : CylinderL2 d d)
    (hregBuα : ProfileSliceRegular d Buα) (hregBSepsuα : ProfileSliceRegular d BSepsuα)
    (hregSepsBvaLg : ProfileSliceRegular d SepsBvaLg) (hregBvaLg : ProfileSliceRegular d BvaLg)
    (hSepsRight : IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) BvaLg SepsBvaLg)
    (hSepsLeft : IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) Buα BSepsuα) :
    (inner ℂ Buα SepsBvaLg : ℂ) = (inner ℂ BSepsuα BvaLg : ℂ) :=
  inner_multiplier_real_symm (fun k η => sepsSymbol ε k η) Buα BSepsuα SepsBvaLg BvaLg
    hregBuα hregBSepsuα hregSepsBvaLg hregBvaLg hSepsRight hSepsLeft

/-! ## Step 3 — `eq:P08-step3`, the element half -/

/-- **Step 3 of `prop:P08-decomp` (`eq:P08-vSeps-comm` at `γ = α`, `h = f`; tex 1789–1792).**  As an
identity of `CylinderL2 d d` **elements**:

    S_ε(v^α f) = v^α (S_ε f) − ∑_{0 ≠ β ≤ α} C(α,β) i^{|β|} T_{∂^β_ησ_ε}(v^{α-β} f).

Here `g = S_ε f`, `u γ = v^γ f`, `w α = v^α g`, and the punctured index set is item 35's own
spelling `(Finset.Iic α).erase 0`.  Identical in structure to `velocityMul_Seps_expand_elt` with
item 35 in place of item 34.

Regime: as Step 1, at `f` and `g = S_ε f`.  `hSeps` and `hSepsuα` are two separate instances of
`def:P08-Seps` and both are **assumed** — `MATH-P08-Seps-fibre-L1`; `prop:P08-decomp` doubles the
packet's instance count of that obligation. -/
theorem Seps_velocityMul_expand_elt {ε : ℝ} (α : Fin d → ℕ)
    (f g Sepsuα : CylinderL2 d d) (u w Tin : (Fin d → ℕ) → CylinderL2 d d)
    (hSepsuα : IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) (u α) Sepsuα)
    (hu : ∀ γ ∈ Finset.Iic α, (u γ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial γ p.2 * (f : Cylinder d d → ℂ) p)
    (hwα : (w α : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial α p.2 * (g : Cylinder d d → ℂ) p)
    (hTin : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0),
      IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) (u (α - β)) (Tin β))
    (hregSepsuα : ProfileSliceRegular d Sepsuα) (hregwα : ProfileSliceRegular d (w α))
    (hregTin : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ProfileSliceRegular d (Tin β))
    (hmomf : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ ∑ j, α j →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff f k v‖))
    (hmeasf : ∀ k : Fin d → ℤ,
      AEStronglyMeasurable (fiberCoeff f k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hmomg : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ ∑ j, α j →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff g k v‖))
    (hmeasg : ∀ k : Fin d → ℤ,
      AEStronglyMeasurable (fiberCoeff g k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSeps : IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) f g) :
    Sepsuα = w α - ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
      ((multiChoose α β : ℂ) * Complex.I ^ (∑ j, β j)) • Tin β := by
  classical
  refine cylinderL2_eq_sub_finset_sum_smul Sepsuα (w α) ((Finset.Iic α).erase (fun _ => 0))
    (fun β => (multiChoose α β : ℂ) * Complex.I ^ (∑ j, β j)) Tin hregSepsuα hregwα hregTin ?_
  intro k η
  have hαmem : α ∈ Finset.Iic α := mem_Iic_pi.mpr fun _ => le_rfl
  have hsub : ∀ β : Fin d → ℕ, (α - β) ∈ Finset.Iic α := fun β =>
    mem_Iic_pi.mpr fun j => by
      simp only [Pi.sub_apply]
      exact Nat.sub_le (α j) (β j)
  have hSeps' : ∀ ζ : EuclideanSpace ℝ (Fin d),
      Background.srcFourier (fiberCoeff g k) ζ
        = ((sepsSymbol ε k ζ : ℝ) : ℂ) * Background.srcFourier (fiberCoeff f k) ζ := by
    intro ζ
    rw [← srcCoeffIntegral_eq_srcFourier_fiberCoeff, ← srcCoeffIntegral_eq_srcFourier_fiberCoeff]
    exact hSeps k ζ
  rw [hSepsuα k η, srcCoeffIntegral_velocityMul α f (u α) (hu α hαmem) k,
    sepsSymbol_mul_srcFourierVelocityMul ε k α (hmomf k) (hmeasf k) (hmomg k) (hmeasg k)
      hSeps' η, srcCoeffIntegral_velocityMul α g (w α) hwα k]
  refine congrArg _ (Finset.sum_congr rfl fun β hβ => ?_)
  rw [hTin β hβ k η,
    srcCoeffIntegral_velocityMul (α - β) f (u (α - β)) (hu (α - β) (hsub β)) k]
  simp only [sepsDerivSymbol]
  ring

/-! ## Step 4 — `eq:P08-vaLg` -/

/-- **`eq:P08-leibniz` as an identity of `CylinderL2 d d` elements** (tex 1681–1702, read on the
cylinder):

    v^γ (L g) = L (v^γ g) − ∑_j γ_j 𝓕_{ε,j} (v^{γ-e_j} g),   L = 𝓕_ε(t)·𝒟ₜ.

Item 67 (`shiftedVelocityDeriv_velocityMonomial_mul`) is the engine and it is applied
**componentwise**, so the field factor `𝓕_{ε,j}` is never differentiated — `rem:P08-kinematics` —
and **carries no regularity hypothesis at all**.  The field is spelled
`fieldOfCoeff E (x + torusShift (t·v)) j`, the same shape items 65/66 consume, so this composes with
`cor:P08-maincomm` by unification.

Everything is done at the level of `Lp` representatives: the a.e. identities reduce the goal to a
pointwise identity on the lift, `surjective_boxToTorus` supplies the box point, and
`MeasureTheory.Lp.ext` closes.  **No coefficient, no Fourier transform and no regularity of any
element appears** — that is why this half of Step 4 is hypothesis-light.

Regime: every `d`, `γ`, `t ∈ ℝ` (no sign condition), every field coefficient family `E` (no
summability), and any lift `G` whose `dtLift` is `C¹` on the phase space.  `ContDiff ℝ 1` is the
source's own hypothesis on `h` and is **essential**: `shiftedVelocityDeriv` is total and
junk-tolerant, so `eq:P08-leibniz` is false without it (`Gevrey/Nonlinear/Decomposition.lean`'s
module docstring works the counterexample).  The `𝒟ₜ` bundle `hDt`/`hDtw` is
`MATH-P08-Seps-dtbundle`. -/
theorem velocityMul_transport_leibniz_elt (γ : Fin d → ℕ) (t : ℝ)
    (g Lg vγLg Lwγ : CylinderL2 d d)
    (w Fw Dtg Dtwγ : Fin d → CylinderL2 d d)
    (G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (E : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d))
    (Dt Dtw : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hGsmooth : ContDiff ℝ 1 (fun p : X d × X d => dtLift G p.1 p.2))
    (hg : (g : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p => G p.1 p.2)
    (hDt : ∀ (j : Fin d) (y : X d) (v : EuclideanSpace ℝ (Fin d)),
      Dt j (Internal.TorusBox.boxToTorus y) v
        = shiftedVelocityDeriv t (dtLift G) y ((toEuclid d).symm v) j)
    (hDtw : ∀ (j : Fin d) (y : X d) (v : EuclideanSpace ℝ (Fin d)),
      Dtw j (Internal.TorusBox.boxToTorus y) v
        = shiftedVelocityDeriv t
            (fun z v' => velocityMonomial γ (toEuclid d v') * dtLift G z v')
            y ((toEuclid d).symm v) j)
    (hDtg : ∀ j, (Dtg j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p => Dt j p.1 p.2)
    (hDtwγ : ∀ j, (Dtwγ j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p => Dtw j p.1 p.2)
    (hLg : (Lg : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff E (p.1 + torusShift (t • p.2)) j * (Dtg j : Cylinder d d → ℂ) p)
    (hLwγ : (Lwγ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff E (p.1 + torusShift (t • p.2)) j * (Dtwγ j : Cylinder d d → ℂ) p)
    (hvγLg : (vγLg : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      velocityMonomial γ p.2 * (Lg : Cylinder d d → ℂ) p)
    (hFw : ∀ j, (Fw j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      fieldOfCoeff E (p.1 + torusShift (t • p.2)) j * (w j : Cylinder d d → ℂ) p)
    (hw : ∀ j, (w j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      velocityMonomial (γ - Pi.single j 1) p.2 * (g : Cylinder d d → ℂ) p) :
    vγLg = Lwγ - ∑ j : Fin d, (γ j : ℂ) • Fw j := by
  classical
  -- Slotwise differentiability of the lift, as `eq:P08-leibniz`'s engine wants it.
  have hd : Differentiable ℝ (fun p : X d × X d => dtLift G p.1 p.2) :=
    hGsmooth.differentiable (by simp)
  have hvdiff : ∀ z : X d, Differentiable ℝ (fun v : X d => dtLift G z v) := fun z =>
    hd.comp ((differentiable_const z).prodMk differentiable_id)
  have hzdiff : ∀ v : X d, Differentiable ℝ (fun y : X d => dtLift G y v) := fun v =>
    hd.comp (differentiable_id.prodMk (differentiable_const v))
  -- The `Fin d`-indexed a.e. families, gathered into single a.e. statements.
  have hDtgAll : ∀ᵐ p ∂(cylinderMeasure d d), ∀ j ∈ (Finset.univ : Finset (Fin d)),
      (Dtg j : Cylinder d d → ℂ) p = Dt j p.1 p.2 :=
    (Filter.eventually_all_finset _).mpr fun j _ => hDtg j
  have hDtwγAll : ∀ᵐ p ∂(cylinderMeasure d d), ∀ j ∈ (Finset.univ : Finset (Fin d)),
      (Dtwγ j : Cylinder d d → ℂ) p = Dtw j p.1 p.2 :=
    (Filter.eventually_all_finset _).mpr fun j _ => hDtwγ j
  have hFwAll : ∀ᵐ p ∂(cylinderMeasure d d), ∀ j ∈ (Finset.univ : Finset (Fin d)),
      (Fw j : Cylinder d d → ℂ) p
        = fieldOfCoeff E (p.1 + torusShift (t • p.2)) j * (w j : Cylinder d d → ℂ) p :=
    (Filter.eventually_all_finset _).mpr fun j _ => hFw j
  have hwAll : ∀ᵐ p ∂(cylinderMeasure d d), ∀ j ∈ (Finset.univ : Finset (Fin d)),
      (w j : Cylinder d d → ℂ) p
        = velocityMonomial (γ - Pi.single j 1) p.2 * (g : Cylinder d d → ℂ) p :=
    (Filter.eventually_all_finset _).mpr fun j _ => hw j
  refine Lp.ext ?_
  filter_upwards [hvγLg, hLg, hLwγ, hg, hDtgAll, hDtwγAll, hFwAll, hwAll,
    Lp.coeFn_sub Lwγ (∑ j : Fin d, (γ j : ℂ) • Fw j),
    coeFn_finset_sum_smul (Finset.univ : Finset (Fin d)) (fun j => (γ j : ℂ)) Fw]
    with p e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  obtain ⟨y, hy⟩ := surjective_boxToTorus (d := d) p.1
  set v : EuclideanSpace ℝ (Fin d) := p.2 with hv
  set x : X d := (toEuclid d).symm v with hx
  have hxv : toEuclid d x = v := (toEuclid d).apply_symm_apply v
  have hGyx : dtLift G y x = G p.1 v := by
    rw [dtLift, hy, hxv]
  -- Item 67's engine, one axis at a time; the field factor is untouched.
  have hstep : ∀ j : Fin d,
      Dtw j p.1 v = velocityMonomial γ v * Dt j p.1 v
        + (γ j : ℂ) * velocityMonomial (γ - Pi.single j 1) v * G p.1 v := by
    intro j
    rw [← hy, hDt j y v, hDtw j y v,
      shiftedVelocityDeriv_velocityMonomial_mul γ t hvdiff hzdiff y x j, hxv, hy, hGyx]
  rw [e1, e2, e9]
  simp only [Pi.sub_apply]
  rw [e10, e3]
  have hL : velocityMonomial γ v
        * ∑ j : Fin d, fieldOfCoeff E (p.1 + torusShift (t • v)) j * (Dtg j : Cylinder d d → ℂ) p
      = (∑ j : Fin d, fieldOfCoeff E (p.1 + torusShift (t • v)) j
            * (Dtwγ j : Cylinder d d → ℂ) p)
        - ∑ j : Fin d, (γ j : ℂ) * (Fw j : Cylinder d d → ℂ) p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e5 j (Finset.mem_univ j), e6 j (Finset.mem_univ j), e7 j (Finset.mem_univ j),
      e8 j (Finset.mem_univ j), e4, hstep j]
    ring
  exact hL

/-- **Step 4 of `prop:P08-decomp` — `eq:P08-vaLg`** (tex 1743–1748), after applying the weight
`B(t, X)`:

    B(v^γ L g) = B(L w_γ) − ∑_j γ_j B(𝓕_{ε,j} w_{γ-e_j}),   w_γ = v^γ g.

`velocityMul_transport_leibniz_elt` is the identity before `B`; `IsMultCoeff.sub_finset_sum_smul`
applies the multiplier to it.  `B` is spelled `sobolevGevreyWeight σ lam s`, not `Gevrey.symbolB`,
for slice 1's reason: `symbolB` is stated over `LDParameters`, which bundles `m > d/2`, and
`rem:P08-unused` forbids importing that into this packet.

**Exactly `d` terms, all at one order below `|γ|`** (`rem:P08-moment-drop`, correction C8).  The tex
writes `∑_{j : γ_j ≥ 1}`; `B_velocityMul_Lg_eq_filter` proves the two spellings agree, so the
fidelity claim is a theorem and not a docstring assertion.

Regime: every `d`, `γ`, `t`, `(σ, lam, s)`, every field family `E`.  `ass:P08-S` is asked of the six
named elements, which is `MATH-P08-decomp-nonvacuity`'s H5; the field carries **no** regularity. -/
theorem B_velocityMul_Lg_eq {σ lam s : ℝ} (γ : Fin d → ℕ) (t : ℝ)
    (g Lg vγLg Lwγ BvγLg BLwγ : CylinderL2 d d)
    (w Fw Dtg Dtwγ BFw : Fin d → CylinderL2 d d)
    (G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (E : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d))
    (Dt Dtw : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hGsmooth : ContDiff ℝ 1 (fun p : X d × X d => dtLift G p.1 p.2))
    (hg : (g : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p => G p.1 p.2)
    (hDt : ∀ (j : Fin d) (y : X d) (v : EuclideanSpace ℝ (Fin d)),
      Dt j (Internal.TorusBox.boxToTorus y) v
        = shiftedVelocityDeriv t (dtLift G) y ((toEuclid d).symm v) j)
    (hDtw : ∀ (j : Fin d) (y : X d) (v : EuclideanSpace ℝ (Fin d)),
      Dtw j (Internal.TorusBox.boxToTorus y) v
        = shiftedVelocityDeriv t
            (fun z v' => velocityMonomial γ (toEuclid d v') * dtLift G z v')
            y ((toEuclid d).symm v) j)
    (hDtg : ∀ j, (Dtg j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p => Dt j p.1 p.2)
    (hDtwγ : ∀ j, (Dtwγ j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p => Dtw j p.1 p.2)
    (hLg : (Lg : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff E (p.1 + torusShift (t • p.2)) j * (Dtg j : Cylinder d d → ℂ) p)
    (hLwγ : (Lwγ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff E (p.1 + torusShift (t • p.2)) j * (Dtwγ j : Cylinder d d → ℂ) p)
    (hvγLg : (vγLg : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      velocityMonomial γ p.2 * (Lg : Cylinder d d → ℂ) p)
    (hFw : ∀ j, (Fw j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      fieldOfCoeff E (p.1 + torusShift (t • p.2)) j * (w j : Cylinder d d → ℂ) p)
    (hw : ∀ j, (w j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      velocityMonomial (γ - Pi.single j 1) p.2 * (g : Cylinder d d → ℂ) p)
    (hBvγLg : IsWeightCoeff σ lam s vγLg BvγLg) (hBLwγ : IsWeightCoeff σ lam s Lwγ BLwγ)
    (hBFw : ∀ j, IsWeightCoeff σ lam s (Fw j) (BFw j))
    (hregvγLg : ProfileSliceRegular d vγLg) (hregLwγ : ProfileSliceRegular d Lwγ)
    (hregFw : ∀ j, ProfileSliceRegular d (Fw j))
    (hregBvγLg : ProfileSliceRegular d BvγLg) (hregBLwγ : ProfileSliceRegular d BLwγ)
    (hregBFw : ∀ j, ProfileSliceRegular d (BFw j)) :
    BvγLg = BLwγ - ∑ j : Fin d, (γ j : ℂ) • BFw j :=
  IsMultCoeff.sub_finset_sum_smul
    (velocityMul_transport_leibniz_elt γ t g Lg vγLg Lwγ w Fw Dtg Dtwγ G E Dt Dtw
      hGsmooth hg hDt hDtw hDtg hDtwγ hLg hLwγ hvγLg hFw hw)
    hBvγLg hBLwγ (fun j _ => hBFw j) hregvγLg hregLwγ (fun j _ => hregFw j)
    hregBvγLg hregBLwγ (fun j _ => hregBFw j)

/-- The tex's own spelling of `eq:P08-vaLg`, with the sum restricted to `{j : γ_j ≥ 1}`.

It is the *same element*: on the complement `γ_j = 0`, so the scalar `(γ j : ℂ)` is `0` and the
summand is `0 • BFw j = 0`, regardless of the junk value truncated `ℕ` subtraction gives
`v^{γ - e_j}`.  Recorded so that the fidelity claim "the two spellings agree" is proved rather than
asserted — the `velocityMul_transport_leibniz_filter` precedent.

Regime: every `d`, `γ`, and any elements satisfying the unfiltered identity. -/
theorem B_velocityMul_Lg_eq_filter (γ : Fin d → ℕ) (BvγLg BLwγ : CylinderL2 d d)
    (BFw : Fin d → CylinderL2 d d)
    (h : BvγLg = BLwγ - ∑ j : Fin d, (γ j : ℂ) • BFw j) :
    BvγLg = BLwγ - ∑ j ∈ Finset.univ.filter (fun j : Fin d => 1 ≤ γ j), (γ j : ℂ) • BFw j := by
  classical
  rw [h]
  refine congrArg _ (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_).symm
  have hγ : γ j = 0 := by
    by_contra hne
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.one_le_iff_ne_zero.mpr hne⟩)
  rw [hγ]
  simp

/-! ## Step 5 — `eq:P08-topgone` -/

set_option linter.unusedVariables false in
/-- **Step 5 of `prop:P08-decomp` — `eq:P08-topgone`** (tex 1750–1752):

    ⟪B w_α, B L w_α⟫ = ⟪B w_α, [B, L] w_α⟫ ,

i.e. the top-order transport term `⟪B w_α, L B w_α⟫` drops out of the pairing.

`inner_sub_right` splits the right-hand side; the subtracted term vanishes by `lem:P08-drift`(ii)
(item 57) at `H = CylinderL2 d d`, which is available **by unification** because the
skew-cancellation layer is stated over an abstract complex inner-product space.  Nothing here
transports `cylinderMeasure` to `volume`.

**This is an input to `eq:P08-decomp`, not a corollary of it** — the source proves it inside Step 5
and then uses it (module docstring).

⚠️ **`hureal` is the disclosed weakening.**  Real-valuedness of `B v^α S_ε f_ε(t)` is carried as a
hypothesis *on the lift* `u`, rather than derived from real-valuedness of `f_ε`, because the
equivalence between a.e. real-valuedness and conjugate symmetry of the mixed transform is not
formalized (`MATH-P08-conjsym-open`).  Item 52 would not supply it either: it speaks about a
`CylinderL2` class w.r.t. `cylinderMeasure`, while item 57 wants realness of the lift on
`X d × X d` w.r.t. `volume`, and the descent between the two is formalized nowhere.

⚠️ `hdescendI` and `htransportI` are `MATH-P08-drift-imaginary-gate` inherited unchanged;
`hdivfree` is `lem:P08-annih` (item 50), itself carrying a `C¹` hypothesis on the field
(`MATH-P08-fieldC1-open`); and `hBw`/`hLBw` — that the descent map hits `B w_α` and `L B w_α` —
were the **new** obligation `MATH-P08-decomp-nonvacuity` recorded as H10.

⚠️ **Correction, 2026-08-09.**  That last clause read "*since nothing in either repository
constructs a map from Euclidean lifts to `CylinderL2` and identifies its image*".  It is now
false.  `Nonlinear.Witness.descend` (`Gevrey/Nonlinear/Witness/Descent.lean`) is such a map — it
sends a lift to the unique `CylinderL2` class the lift is a box-lift of, and `descend_eq` /
`Witness.IsBoxLift.unique` are the identification of its image — and
`Nonlinear.Witness.witnessMainData` discharges `hBw` and `hLBw` at it, by
`descend_boxLift_witUliftPacket` and `descend_skewIntegrand_witUlift`.  H10 is paid and the entry
is closed.  `hBw`/`hLBw` remain *hypotheses* here, because `decomposition_composed` quantifies over
descent maps that need not be `Witness.descend`.

`hdecay` is formally unused for the same reason it is unused in `l2_skew_cancellation`: `hIBP`
assumes the integration-by-parts identity that `hdecay` would justify.  It is kept because it is
part of the statement's honest surface.

⚠️ **The period `P` of the `z`-cover is an explicit parameter and must be chosen once.**
`hper`, `hIBP`, `htransport` and `htransportI` are all stated at the same `P`.
`decomposition_composed` instantiates it at `2π`, matching `Internal.TorusBox.boxToTorus` and
hence `dtLift`; at the
layer's historical `P = 1` the composed bundle would demand a lift periodic in two
incommensurable periods and so, being continuous, constant in `z` (`MATH-P08-drift-period-cover`).

Regime: every `d`, every `t ∈ ℝ` (no sign condition), every period `P`, every smooth real field
`F`, every smooth `P`-periodic lift `u` that is a.e. real-valued, and any descent map `descend`
satisfying the two transport gates.  `descend` is a **bare function**, not a linear map: that is
the weakest requirement on the caller, and it matches `drift_pairing_eq_zero_of_real` as
landed. -/
theorem inner_Bw_BLw_eq_commutator {t : ℝ} (P : ℝ)
    (Bwα BLwα LBwα : CylinderL2 d d)
    (descend : (X d → X d → ℂ) → CylinderL2 d d)
    (u : X d → X d → ℂ) (F : X d → X d → (Fin d → ℝ))
    (hBw : descend u = Bwα)
    (hLBw : descend (skewIntegrand t F u) = LBwα)
    (hu : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u))
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : X d × X d => F p.1 p.2))
    (hper : ZPeriodicLift P u)
    (hdivfree : ∀ z v : X d,
      shiftedDivergence t (fun z' v' j => ((F z' v' j : ℝ) : ℂ)) z v = 0)
    (hdecay : VDecayFlux t F u) (hIBP : ShiftedDivIBP P t F u)
    (htransport : LiftL2Transport P descend u (skewIntegrand t F u))
    (hureal : ∀ᵐ p ∂(volume : Measure (X d × X d)), (Function.uncurry u p).im = 0)
    (hdescendI : descend (fun z v => Complex.I * skewIntegrand t F u z v)
      = Complex.I • descend (skewIntegrand t F u))
    (htransportI : LiftL2Transport P descend u
      (fun z v => Complex.I * skewIntegrand t F u z v)) :
    (inner ℂ Bwα BLwα : ℂ) = (inner ℂ Bwα (BLwα - LBwα) : ℂ) := by
  have hzero : (inner ℂ Bwα LBwα : ℂ) = 0 := by
    rw [← hBw, ← hLBw]
    exact drift_pairing_eq_zero_of_real P hu hF hper hdivfree hdecay hIBP htransport hureal
      hdescendI htransportI
  rw [inner_sub_right, hzero, sub_zero]

end

end LandauDamping.Nonlinear
