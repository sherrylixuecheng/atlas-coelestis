import Coelestis.QuantumFieldTheory.HaarGaugeSourceRemoval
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
  have hm (x : Site l) : wilsonLocalRotation v (a*b) x =
      wilsonLocalRotation v a x * wilsonLocalRotation v b x := by
    by_cases h : x = v <;> simp [wilsonLocalRotation, h]
  funext e
  simp only [wilsonLocalLinks, hm, mul_inv_rev, mul_assoc]

/-- The holonomy has only the transformation at the base point left. -/
theorem wilson_local_plaquette (v : Site l) (a : g.image) (U : Configuration g l)
    (x : Site l) (i j : Axis) :
    plaquette (wilsonLocalLinks v a U) x i j =
      wilsonLocalRotation v a x * plaquette U x i j * (wilsonLocalRotation v a x)⁻¹ := by
  simp only [plaquette, wilsonLocalLinks]
  rw [add_right_comm x (Pi.single j 1) (Pi.single i 1)]
  group

/-- Reuse the original Wilson action without a commutativity assumption on the group. -/
theorem wilson_local_energy (v : Site l) (a : g.image) (U : Configuration g l) :
    wilsonEnergy (wilsonLocalLinks v a U) = wilsonEnergy U := by
  have htrace (b c : g.image) : (b * c * b⁻¹).val.val.trace = c.val.val.trace := by
    have hi : (b⁻¹).val.val * b.val.val =
        (1 : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) :=
      congrArg (fun u : g.image => u.val.val) (inv_mul_cancel b)
    change Matrix.trace (b.val.val * c.val.val * (b⁻¹).val.val) = _
    rw [Matrix.trace_mul_cycle, hi, Matrix.one_mul]
  unfold wilsonEnergy
  apply Finset.sum_congr rfl
  intro p _
  rw [wilson_local_plaquette, htrace]

set_option maxHeartbeats 2000000 in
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
  letI act : MulAction g.image (Configuration g l) :=
    { smul := wilsonLocalLinks v
      one_smul := fun U => by
        change wilsonLocalLinks v 1 U = U
        funext e
        simp [wilsonLocalLinks, wilsonLocalRotation]
      mul_smul := wilson_local_mul v }
  have hp (a : g.image) : MeasurePreserving (wilsonLocalLinks v a)
      (prior g l ν) (prior g l ν) := by
    let left : Configuration g l := fun e => wilsonLocalRotation v a e.1
    let right : Configuration g l := fun e => (wilsonLocalRotation v a (e.1 + Pi.single e.2 1))⁻¹
    let μ : Measure (Configuration g l) := prior g l ν
    have hLeft : MeasurePreserving (fun U : Configuration g l => left * U) μ μ :=
      measurePreserving_mul_left (G := Configuration g l) μ left
    have hRight : MeasurePreserving (fun U : Configuration g l => U * right) μ μ :=
      measurePreserving_mul_right (G := Configuration g l) μ right
    change MeasurePreserving (fun U : Configuration g l => (left * U) * right) μ μ
    exact hRight.comp hLeft
  refine haar_gauge_source_bound ν (prior g l ν) (fun U => -β * wilsonEnergy U + S U)
    A M δ hp hw hz hj hi hc ha hd ?_
  intro a U
  change |-β * wilsonEnergy (wilsonLocalLinks v a U) + S (wilsonLocalLinks v a U) -
    (-β * wilsonEnergy U + S U)| ≤ δ
  rw [wilson_local_energy, add_sub_add_left_eq_sub]
  exact hs a U

end Coelestis.QuantumFieldTheory
