import Mathlib
import AnalysisBase.Geometry.PeriodicBox
import LandauDamping.Base.FieldTrace.Defs

/-!
# The field `E_ε[h]` and its free-transport pullback -- D8/D9, plus a minimal pointwise synthesis

Completes the P00A definition chain begun in `Base/FieldTrace/Defs.lean`:

    fieldCoeff  ──(pointwise Fourier synthesis)──→  field  ──(z + t•v)──→  pullbackField

Definitions and their `rfl` unfoldings only. **Convergence of the field series is not
asserted here** -- `field` is a `tsum`, hence junk (`0`) where the coefficient family is not
summable. Absolute convergence is the `L5` deliverable, proved downstream in `FieldBound`.

## The Fourier fork, and how it was resolved

The Phase-4 staging plan §5 flags the source's `FourierModes` / `InverseFourierSeries` /
`PeriodicBoxOrthogonality` / `FourierModeCalculus` as "a reinvented periodic Fourier-series
layer duplicating Mathlib's `AddCircle`/`fourier`", obsolete by design, and instructs:
re-express consumers against the canonical `Cylinder` API, and **if that turns out genuinely
hard, raise it as a fork rather than quietly reintroducing the duplicate layer**. The
Stage-5 recon raised it; **it was signed off on 2026-07-30**, and this module is the answer.

**Why re-expression is not available.** It is a structural mismatch, not a naming one.
`AnalysisBase`'s synthesis is an `L²` isometry -- `Fcyl`, `(Fcyl d n).symm` -- returning an
element of `CylinderL2`, i.e. an **a.e.-equivalence class**. The D8/D9 deliverables are
`W^{N,∞}` sup-norm bounds on `∂_x^β E_ε` at *points*, which an a.e.-class cannot support:
`sup_x ‖·‖` is not a function of the class. So the canonical API does not produce the object
the packet estimates, by the base's own design choice, and no amount of re-pointing changes
that.

**What was ported, and what was refused.** Exactly the pointwise character and the `tsum`:
`mixedIntRealDot`, `fourierModeNormalization`, `fourierMode`, `inverseFourierSeries`, with
one nonnegativity fact and one normalization-traceability theorem -- nine declarations, of
which four are definitions. The 548 lines that genuinely duplicate base Plancherel --
`PeriodicBoxOrthogonality` (298) and `FourierModeCalculus` (250) -- are **not** ported. The
prohibition still binds for those; it was never about the character.

**Correction (slice 7, 2026-07-31).** This paragraph originally added "and nothing in `FieldTrace`
needs them (checked: no reference anywhere in the block)". That is wrong: the block references
`FourierModeCalculus` exactly once, at `FieldBound.lean:255`, where
`hasDerivAt_fourierMode_coordinate` supplies the single coordinate derivative of a mode. The check
behind the parenthesis was run against the *periodicity* and *orthogonality* consumers and did not
cover it. **The refusal itself stands** -- `FieldBound/ModeDerivatives.lean` proves that derivative
from `HasFDerivAt.cexp` on the frequency functional in two `have`s, so the 250-line module is still
not needed -- but the claim as stated was stronger than what was verified.

**This half is therefore not a promotion candidate**, and that is the point. Unlike
`Base/CoordSobolev.lean`, which is domain-agnostic and queued for promotion, a pointwise
periodic synthesis is content `AnalysisBase` has *deliberately declined* to have. Promoting
it would reintroduce upstream exactly what the plan calls obsolete. It stays here
permanently.

## The normalization convention, pinned

**`fourierMode k x = (2π)^{-d/2} · e^{i k·x}` -- exponent `i k·x`, with no `2π`.** This is
load-bearing and the Stage-5 blueprint flagged getting it wrong as a risk that "yields bounds
off by constants that still typecheck", so it is stated as a theorem
(`fourierModeNormalization_eq_rpow`) and not only in prose.

*The blueprint's own §2 recommended `exp(2πi ∑ⱼ kⱼ xⱼ)`; that was wrong and is corrected
here.* That is the **unit-box** character: `e^{2πi k·x}` has period `1` in each coordinate,
whereas this repo's box is `2π`-periodic -- `PeriodicBox.twoPiShift n i = 2π·nᵢ`, and
`PeriodicX2pi g` means `g (x + twoPiShift n) = g x`. The character with that period is
`e^{i k·x}`. Adopting the blueprint's spelling would have produced a family that is not
periodic for the repo's box at all.

The convention is consistent with `fieldCoeff`'s `-i k` prefactor, which is the other half
of the risk: `∂_{x_j} e^{i k·x} = i kⱼ e^{i k·x}`, so `Ê = -i k Ŵ ρ̂` synthesizes to
`E = -∇(W ∗ ρ)` with no stray `2π`. Had the exponent carried a `2π` and the coefficient not,
the two would disagree by `(2π)^{|β|}` at each derivative order.

The `(2π)^{-d/2}` prefactor is the source's and is kept: `FieldBound` reads
`fourierModeNormalization` 43 times, so it is load-bearing there. Relative to the packet's
bare `e^{i k·x}` it is a single global factor, which P00A absorbs into `c_d` and the opaque
field constants `C_{ε,N,T,W}`; no estimate reads its value. A recorded representation
choice, not a hidden assumption.

## Migration notes

* **`mixedIntRealDot` is written through `PeriodicBox.latticeVecToX`**, the base's canonical
  `ℤ^d → X d` cast, rather than an inline `(k i : ℝ)`. Same term, so `mixedIntRealDot_def`
  states the source's spelling and holds by `rfl`.
* **No `inner`.** `X d` carries the **sup norm** and has no inner-product structure, so the
  pairing `k·x` is a plain `Finset.sum`, exactly as in the source. (`Q-LA-7` makes the same
  point for the mixed bracket.)
* **`fourierModeNormalization_nonneg` moved here from `FieldBound`**, where the source keeps
  it `private`. It is a one-line fact about a definition in this module, and having it here
  means slice 7 does not re-derive it behind a `private`.
* **`field` and `field_apply` were deliberately absent from `Base/FieldTrace/Defs.lean`**,
  whose docstring says so and defers them pending exactly this fork. That deferral is now
  discharged; `Defs.lean`'s note is stale on this point and says to re-express against the
  `Cylinder` API, which is the option the sign-off rejected.

## Deliberately not ported

All unconsumed in the `FieldTrace` block -- checked by reference, not by name:

* **Periodicity: `fourierMode_periodic` and `inverseFourierSeries_periodic_of_summable_norm`,
  with the four `mixedIntRealDot`/`complex_exp_I` lemmas they need (~55 lines).** Nothing in
  the block references `PeriodicX2pi`; it appears only in prose. Note that
  `CoordSobolev.supSobolevNorm`'s docstring claims the sup-over-`ℝ^d`-equals-sup-over-`𝕋^d`
  reduction is *provable*, which is true and is where these would be needed -- so if slice 8's
  `Assembly` turns out to want it, pull `fourierMode_periodic` from TestProject
  `FourierModes.lean:108` and its dependencies from lines 18-56. Recorded as a deferred task
  rather than ported speculatively.
  **Resolved at slice 9: nothing wants it.** The place the reduction looked necessary was `L7`'s
  passage from the `W^{N,∞}_x` sup over `x` to the `W^{N,∞}_{z,v}` sup over unbounded `(z,v)`,
  and the affine chain rule sends each `(z,v)` to the *single* point `z + t•v`, so that passage is
  a projection out of an `iSup` (`le_supSobolevNorm`), not a periodicity argument. Both files stay
  unported.
* `fourierMode_conj_apply`, `fourierMode_mul_apply` -- the multiplicative/conjugation algebra
  of the character. Used by the orthogonality half, which is refused.

## Provenance

`field`/`field_apply`/`pullbackField`/`pullbackField_apply` from
`PDE/HarmonicAnalysis/FieldTrace/Defs.lean` (lines 242-271); the synthesis from
`PDE/HarmonicAnalysis/FourierModes.lean` (lines 16-22, 88-107) and
`PDE/HarmonicAnalysis/InverseFourierSeries.lean` (lines 19-23); all at TestProject tag
`phase4-reference` (`d806e17`), byte-identical to `phase4-volterra-split` (`adf5841`).
Statements verbatim modulo the `latticeVecToX` re-pointing.
-/

open MeasureTheory
open Geometry
open PeriodicBox
open scoped BigOperators

namespace PeriodicSynthesis

/-! ## The pointwise character on the `2π`-periodic box -/

/-- The lattice-vector pairing `k · x = ∑ᵢ kᵢ xᵢ`, an honest `Finset.sum` rather than an
`inner`: `X d` carries the sup norm and has no inner-product structure.

Regime: every `d`, `k` and `x`. -/
noncomputable def mixedIntRealDot {d : ℕ} (k : LatticeVec d) (x : X d) : ℝ :=
  ∑ i, latticeVecToX k i * x i

theorem mixedIntRealDot_def {d : ℕ} (k : LatticeVec d) (x : X d) :
    mixedIntRealDot k x = ∑ i, (k i : ℝ) * x i :=
  rfl

/-- The Fourier-mode normalization `(2π)^{-d/2}`, written as the reciprocal square root of
the box volume `(2π)^d`. Kept in this form because it is manifestly nonnegative; the
traceability theorem below identifies it with the real power. -/
noncomputable def fourierModeNormalization (d : ℕ) : ℝ :=
  1 / Real.sqrt ((2 * Real.pi) ^ d)

/-- **The convention pin.** `(2π)^{-d/2}` in real-power form, which is how P00A writes it.
Stated as a theorem rather than left to the docstring because a normalization error here
would produce bounds off by constants that still typecheck. -/
theorem fourierModeNormalization_eq_rpow (d : ℕ) :
    fourierModeNormalization d = (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
  have hbase : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [fourierModeNormalization, Real.sqrt_eq_rpow, div_eq_mul_inv]
  simp only [one_mul]
  rw [← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_mul hbase (d : ℝ) (1 / 2),
    ← Real.rpow_neg hbase ((d : ℝ) * (1 / 2))]
  congr 1
  linarith

/-- The normalization is nonnegative, being a reciprocal square root. Relocated from the
source's `private` copy in `FieldBound`, which reads it eight times. -/
theorem fourierModeNormalization_nonneg (d : ℕ) : 0 ≤ fourierModeNormalization d := by
  rw [fourierModeNormalization]
  positivity

/-- The Fourier mode `e_k(x) = (2π)^{-d/2} e^{i k·x}` of the `2π`-periodic box.

**Exponent `i k·x`, not `2πi k·x`** -- see the module docstring; the box has period `2π` in
each coordinate, so this is the character that respects `PeriodicBox.twoPiShift`.

Regime: every `d`, `k` and `x`; `|e_k(x)| = (2π)^{-d/2}` for every `x`, the exponential being
unimodular. -/
noncomputable def fourierMode {d : ℕ} (k : LatticeVec d) (x : X d) : ℂ :=
  (fourierModeNormalization d : ℂ) * Complex.exp (Complex.I * (mixedIntRealDot k x : ℂ))

theorem fourierMode_def {d : ℕ} (k : LatticeVec d) (x : X d) :
    fourierMode k x
      = (fourierModeNormalization d : ℂ)
          * Complex.exp (Complex.I * (mixedIntRealDot k x : ℂ)) :=
  rfl

/-- The formal inverse Fourier series `∑'_k g(k) e_k(x)`, evaluated **pointwise**.

**This is the object the base deliberately does not provide** -- its synthesis is the `L²`
isometry `(Fcyl d n).symm`, which returns an a.e.-class and so cannot carry the sup-norm
bounds P00A states. See the module docstring.

Regime: every `d`, `g` and `x`. A `tsum`, hence **junk (`0`) where `g` is not summable**;
nothing here asserts convergence, which is the `L5` deliverable. -/
noncomputable def inverseFourierSeries {d : ℕ} (g : LatticeVec d → ℂ) (x : X d) : ℂ :=
  ∑' k : LatticeVec d, g k * fourierMode k x

theorem inverseFourierSeries_def {d : ℕ} (g : LatticeVec d → ℂ) (x : X d) :
    inverseFourierSeries g x = ∑' k : LatticeVec d, g k * fourierMode k x :=
  rfl

end PeriodicSynthesis

namespace FieldTrace

open PeriodicSynthesis

/-! ## D8 -- the field `E_ε[h]` -/

/-- **D8**: the field `E_ε[h](t,x) = ∑_k Ê_ε[h](t,k) e^{ik·x}`, `ℂ^d`-valued, synthesized
componentwise from `fieldCoeff`.

Regime: `n = d` (inherited from `fieldCoeff`), every `ε`, `t`, `x` and kernel symbol `W`.
**A `tsum` per component**, so junk (`0`) at `x` where the coefficient family fails to be
summable; absolute convergence is `L5`, downstream. -/
noncomputable def field {d : ℕ} (ε : ℝ) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d) (t : ℝ) (x : X d) : Fin d → ℂ :=
  fun j => inverseFourierSeries (fun k => fieldCoeff ε W a t k j) x

theorem field_apply {d : ℕ} (ε : ℝ) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d) (t : ℝ) (x : X d) (j : Fin d) :
    field ε W a t x j
      = ∑' k : LatticeVec d, fieldCoeff ε W a t k j * fourierMode k x :=
  rfl

/-! ## D9 -- the free-transport pullback `𝓕_ε[h]`

Evaluated at the characteristic spatial point `z + t•v`, matching the repo free-transport
convention `gamma x v t = (t, x + t•v, v)` (`Q-LA-5`). -/

/-- **D9**: the free-transport pullback `𝓕_ε[h](t,z,v) = E_ε[h](t, z + t•v)`, `ℂ^d`-valued.

Regime: every `ε`, `W`, `a`, `t`, `z`, `v`. **This is the object `𝒣_t = ∇_v - t∇_z`
annihilates** (`L8`), and the reason the shifted derivative of `CoordSobolev` exists. -/
noncomputable def pullbackField {d : ℕ} (ε : ℝ) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d) (t : ℝ) (z v : X d) : Fin d → ℂ :=
  field ε W a t (z + t • v)

theorem pullbackField_apply {d : ℕ} (ε : ℝ) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d) (t : ℝ) (z v : X d) :
    pullbackField ε W a t z v = field ε W a t (z + t • v) :=
  rfl

end FieldTrace
