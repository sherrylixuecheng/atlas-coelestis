import CoelestisStatements.QuantumFieldTheory.HaarGaugeSourceRemoval
import StrongCoupling

/-!
# QF-29 · Elitzur bound on the periodic Wilson lattice

Use the vendored YangMillsTarget link space, plaquette and Wilson energy.
A transformation at a single vertex acts on both ends of every link and
preserves the product of two-sided Haar probabilities. The plaquette changes
by conjugation. Consequently only the external log source enters the
orbit oscillation bound, independently of the size of the Wilson action.
The estimates assume integrability and a positive partition function.
-/

set_option autoImplicit false
open MeasureTheory YangMills YangMills.Strong
open scoped Classical
namespace Coelestis.QuantumFieldTheory
variable {g : GaugeGroup} {l : ℕ+}

noncomputable def wilsonLocalRotation (v : Site l) (a : g.image) (x : Site l) : g.image :=
  if x = v then a else 1

noncomputable def wilsonLocalLinks (v : Site l) (a : g.image) (U : Configuration g l) :
    Configuration g l := fun e =>
  wilsonLocalRotation v a e.1 * U e * (wilsonLocalRotation v a (e.1 + Pi.single e.2 1))⁻¹

/-- The endpoint transformations cancel even for links that wind back to the site. -/
theorem wilson_local_mul (v : Site l) (a b : g.image) (U : Configuration g l) :
    wilsonLocalLinks v (a*b) U = wilsonLocalLinks v a (wilsonLocalLinks v b U) := by
  sorry

/-- The holonomy has only the transformation at the base point left. -/
theorem wilson_local_plaquette (v : Site l) (a : g.image) (U : Configuration g l)
    (x : Site l) (i j : Axis) :
    plaquette (wilsonLocalLinks v a U) x i j =
      wilsonLocalRotation v a x * plaquette U x i j * (wilsonLocalRotation v a x)⁻¹ := by
  sorry

/-- Reuse the original Wilson action without a commutativity assumption on the group. -/
theorem wilson_local_energy (v : Site l) (a : g.image) (U : Configuration g l) :
    wilsonEnergy (wilsonLocalLinks v a U) = wilsonEnergy U := by
  sorry

/-- The finite-volume normalized expectation only sees local source variation. -/
theorem wilson_local_elitzur (v : Site l) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (β : ℝ) (S A : Configuration g l → ℝ) (M δ : ℝ)
    (hw : Integrable (fun U => Real.exp (-β * wilsonEnergy U + S U)) (prior g l ν))
    (hz : 0 < ∫ U, Real.exp (-β * wilsonEnergy U + S U) ∂prior g l ν)
    (hj : Integrable (fun p : g.image × Configuration g l =>
      Real.exp (-β * wilsonEnergy (wilsonLocalLinks v p.1 p.2) + S (wilsonLocalLinks v p.1 p.2)) *
        A (wilsonLocalLinks v p.1 p.2)) (ν.prod (prior g l ν)))
    (hi : ∀ U, Integrable (fun a => A (wilsonLocalLinks v a U)) ν)
    (hc : ∀ U, (∫ a, A (wilsonLocalLinks v a U) ∂ν) = 0)
    (ha : ∀ U, |A U| ≤ M) (hd : 0 ≤ δ)
    (hs : ∀ a U, |S (wilsonLocalLinks v a U) - S U| ≤ δ) :
    |(∫ U, Real.exp (-β * wilsonEnergy U + S U) * A U ∂prior g l ν) /
      (∫ U, Real.exp (-β * wilsonEnergy U + S U) ∂prior g l ν)| ≤ (Real.exp δ - 1) * M := by
  sorry

end Coelestis.QuantumFieldTheory
