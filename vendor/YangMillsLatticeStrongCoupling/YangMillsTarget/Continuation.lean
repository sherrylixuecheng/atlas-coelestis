-- YangMillsTarget snapshot of `ym-target/YangMillsTarget/Continuation.lean` (working repository); text identical to the source except this line and the import lines.
import YangMillsTarget.WilsonLattice

/-! # Configurations used by the Target's analyticity and short-distance clauses

Two definitions used by `YangMillsTarget.Statement`:

* `YangMills.timeAxisPair r`: two insertion points on the time axis, at `-r/2 e_t` and `r/2 e_t` (the
  separation used by the short-distance laws);
* `YangMills.Continuation`: the ordered tube of complex times and the maps that continue a Euclidean
  configuration into it (used by the analyticity fields of `QFTCandidate.QFTAxioms`: `analytic`,
  `continuationContinuous`, `root`, `boundaryIntegrable`, `boundary`).

The definitions are copied verbatim (same bodies, same `open` lines) from `decouple/ChallengeSpec.lean`
(`Hierarchy.timePair`, `Hierarchy.OPEPoint`, `Hierarchy.OPEPoints`, `Hierarchy.OPEComplexTimes`,
`Hierarchy.OPESpacePoints`, `Hierarchy.orderedTube`, `Hierarchy.complexShift`, `Hierarchy.imaginaryTimes`,
`Hierarchy.spatialPoints`, `Hierarchy.tensorTest`), so that the Target does not import the rest of that file.
The kernel comparison (`tools/kernel-compare/q27-renames.json`) maps the old names to these. -/
set_option autoImplicit false
noncomputable section
namespace YangMills
open Function Filter Set MeasureTheory TopologicalSpace
open scoped Topology BigOperators InnerProductSpace Distributions Classical NNReal ContDiff

/-- Two insertions on the time axis at -r/2 and r/2. -/
def timeAxisPair (r : ℝ) : Points 2 :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 (Fin.snoc (fun _ : Fin 3 => (0:ℝ))
    (Fin.append (fun _ : Fin 1 => -(r/2)) (fun _ : Fin 1 => r/2) i))

namespace Continuation

/-- Four-dimensional Euclidean spacetime used by the OPE estimates. -/
abbrev EuclideanPoint := EuclideanSpace ℝ (Fin 4)

/-- Ordered configurations of `n` insertion points. -/
abbrev EuclideanPoints (n : ℕ) := PiLp 2 (fun _ : Fin n => EuclideanPoint)

/-- Complex time coordinates of an analytically continued correlation. -/
abbrev ComplexTimes (n : ℕ) := Fin n → ℂ

/-- Spatial coordinates of an analytically continued correlation. -/
abbrev SpacePoints (n : ℕ) := Fin n → YangMills.Space

/-- The tube of complex times with strictly ordered imaginary parts. -/
def orderedTube (n : ℕ) : Set (ComplexTimes n) :=
  {z | StrictMono fun i ↦ (z i).im}

/-- Continue a real configuration into ordered imaginary-time directions. -/
def complexShift {n : ℕ} (r : ℝ) (height : Fin n → ℝ)
    (x : EuclideanPoints n) : ComplexTimes n :=
  fun i ↦ (YangMills.time (x.ofLp i) : ℂ) +
    ((r * height i : ℝ) : ℂ) * Complex.I

/-- The purely imaginary times associated with a Euclidean configuration. -/
def imaginaryTimes {n : ℕ} (x : EuclideanPoints n) : ComplexTimes n :=
  fun i ↦ (YangMills.time (x.ofLp i) : ℂ) * Complex.I

/-- Spatial coordinates of a Euclidean configuration. -/
def spatialPoints {n : ℕ} (x : EuclideanPoints n) : SpacePoints n :=
  fun i ↦ YangMills.spatial (x.ofLp i)

/-- The product test used to smear an `n`-point correlation. -/
def tensorTest {n : ℕ} (tests : Fin n → YangMills.TestFunction)
    (x : EuclideanPoints n) : ℂ :=
  ∏ i, tests i (x.ofLp i)

end Continuation
end YangMills
