-- YangMillsTarget snapshot of `targets/YMGapSpec.lean` (working repository); text identical to the source except this line and the import lines.
import StrongSpec

/-! # (L-IR): the uniform scaling mass gap of 4D Wilson lattice Yang–Mills (statements)

Written (2026-11-14) as statements before any proof.

On the periodic lattice `(ℤ/l)⁴` of `YangMillsTarget/WilsonLattice.lean`, Wilson action, single-link measure a Haar probability
measure. The connected correlation of two plaquette traces should decay exponentially in their distance, at a rate
of the size of the dynamically generated scale in lattice units. With the one-loop slope `s = 11 C_A / (24π²)` of
`OneLoopRunning` (StrongSpec.lean; `β ≈ s log(1/(aΛ))`), that scale is `aΛ ≈ e^{-β/s}` (times a power of `β` at two
loops). So:

* `YMGapEveryCoupling g`: for every `β ≥ 0`, exponential decay uniformly in the lattice size (no phase transition
  at zero temperature: believed for simple `g`, open in 4D);
* `YMScalingGap g`: for `β ≥ 1`, the rate is at least `c β^{-p} e^{-β/s}` (prefactor may depend on `β`);
* `LatticeScalingGap` (= (L-IR)): both, for every simple `g`.

Controls:
* `YMStrongCouplingGap g` (true for every group, no centre condition: proved as `ymStrongCouplingGap` in
  `lattice/YMStrongGap.lean` from `strongCouplingClustering`; the centre is needed only for the area law):
  exponential decay for small `β`;
* `U1NoGapEveryCoupling` (EXPECTED TRUE, not a published theorem as stated: SOME coupling `β ≥ 0` has no gap; the
  Coulomb phase with a massless photon at large `β` is proved for the Villain action by Guth 1980 and
  Fröhlich–Spencer 1982, believed for the Wilson action): a correct formulation must make it true; `U(1)` is not simple, which is why the target is
  restricted to simple groups.

Not said: the continuum limit (that is (L-UV)), observables other than plaquette traces, the infinite-volume state
(uniformity in `l` is asked instead). -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Targets
open MeasureTheory

variable {g : GaugeGroup}

/-- The real part of the trace of a plaquette. -/
def plaqTr {l : ℕ+} (U : Configuration g l) (x : Site l) (i j : Axis) : ℝ :=
  ((plaquette U x i j).val.val.trace).re

/-- The connected correlation of two plaquette traces under the Wilson law. -/
def connected (g : GaugeGroup) (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    (x : Site l) (i j : Axis) (y : Site l) (k m : Axis) : ℝ :=
  (∫ U, plaqTr U x i j * plaqTr U y k m ∂wilsonLaw g l β haar) -
    (∫ U, plaqTr U x i j ∂wilsonLaw g l β haar) * (∫ U, plaqTr U y k m ∂wilsonLaw g l β haar)

/-- The ℓ¹ distance on the periodic lattice. -/
def siteDist {l : ℕ+} (x y : Site l) : ℕ := ∑ a : Axis, (x a - y a).valMinAbs.natAbs

/-- Haar probability measure on the group. -/
def IsHaar (haar : Measure g.image) : Prop := IsProbabilityMeasure haar ∧ haar.IsMulLeftInvariant

/-- Exponential decay of plaquette correlations at rate `m`, prefactor `C`, uniformly in the lattice size. -/
def PlaqDecay (g : GaugeGroup) (haar : Measure g.image) (β m C : ℝ) : Prop :=
  ∀ (l : ℕ+) (x y : Site l) (i j k n : Axis), i ≠ j → k ≠ n →
    |connected g l β haar x i j y k n| ≤ C * Real.exp (-m * siteDist x y)

/-- **A mass gap at every coupling.** -/
def YMGapEveryCoupling (g : GaugeGroup) : Prop :=
  ∀ haar : Measure g.image, IsHaar haar → ∀ β : ℝ, 0 ≤ β → ∃ m C : ℝ, 0 < m ∧ PlaqDecay g haar β m C

/-- **The scaling gap**: rate at least `c β^{-p} e^{-β/s}`, `s = 11 C_A / (24π²)` computed in an orthonormal frame. -/
def YMScalingGap (g : GaugeGroup) : Prop :=
  ∃ F : g.OrthonormalFrame, ∃ c p : ℝ, 0 < c ∧
    ∀ haar : Measure g.image, IsHaar haar → ∀ β : ℝ, 1 ≤ β →
      ∃ C : ℝ, PlaqDecay g haar β (c * β ^ (-p) * Real.exp (-β / (11 * F.casimir / (24 * Real.pi ^ 2)))) C

/-- **(L-IR)**, the open infrared half of the reduction. -/
def LatticeScalingGap : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → YMGapEveryCoupling g ∧ YMScalingGap g

/-- **Control (true; cf. `strongCouplingClustering` in `lattice/LatticeGap.lean`):** a gap at strong coupling. -/
def YMStrongCouplingGap (g : GaugeGroup) : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ haar : Measure g.image, IsHaar haar → ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
    ∃ m C : ℝ, 0 < m ∧ PlaqDecay g haar β m C

/-- **Negative control (EXPECTED TRUE; not a published theorem as stated):** 4D lattice `U(1)` — any gauge group of
`1 × 1` matrices whose image is the whole unitary group `U(1)` — does NOT have a gap at every coupling: there is a
coupling `β ≥ 0` with no gap (Coulomb phase). Published evidence: the Coulomb phase is PROVED for the Villain action (Guth 1980: Wilson-loop lower bound; Fröhlich–Spencer 1982: field-strength correlations not summable, infinite volume); for the Wilson action, plaquette-trace correlations and tori it is believed, not proved. -/
def U1NoGapEveryCoupling : Prop :=
  ∀ g : GaugeGroup, g.n = 0 → g.image = ⊤ → ¬ YMGapEveryCoupling g

end YangMills.Targets
