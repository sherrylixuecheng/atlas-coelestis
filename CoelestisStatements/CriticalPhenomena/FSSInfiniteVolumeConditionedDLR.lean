import CoelestisStatements.CriticalPhenomena.FSSInfiniteVolumeLimit
import CoelestisStatements.CriticalPhenomena.FSSInfiniteVolumeBoxDLR
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent

/-!
# CP-18 · The symmetry-broken state of the infinite-volume O(N) limit is a Gibbs state

**Theory.** Fröhlich–Simon–Spencer (1976): at low temperature in `d ≥ 3` the infinite-volume
O(N) model has a Gibbs state with nonzero magnetization. CP-18.11 obtains a translation-invariant
state with nonzero magnetization by conditioning the infinite-volume limit `μ` on a
translation-invariant event `A` (`μ(·|A)`); CP-18.14 shows that `μ` satisfies the DLR equation in
every finite volume. This file shows that `μ(·|A)` also satisfies the DLR equation in every
finite volume for bounded measurable observables, i.e. it is a Gibbs state of the
nearest-neighbour O(N) specification.

**Setting and assumptions.** As in CP-18.14: unit spins, `β ≥ 0`, a weak limit `μ` of the
extended torus states along a strictly monotone subsequence of sides, together with the block
long-range-order bound used by CP-18.11 (supplied for the CP-18.4 limit by CP-18.4 itself), and
`d ≥ 1` (needed to move a cylinder event away from a finite volume by a translation).

**Proof sketch.** If an event `B` does not depend on the spins in `Λ`, then
`γ_Λ(F·1_B) = 1_B·γ_Λ F`, so CP-18.14 gives `∫_B F dμ = ∫_B γ_Λ F dμ`. A translation-invariant
event `A` is approximated in `μ`-measure by a cylinder event (measurable cylinders form a ring
generating the σ-algebra); translating the cylinder far from `Λ` keeps the approximation, by the
translation invariance of `μ` (CP-18.5) and of `A`, and makes it independent of the spins in `Λ`.
Since `F` and `γ_Λ F` are bounded by the same constant, `|∫_A F − ∫_A γ_Λ F| ≤ 2‖F‖ε` for every
`ε > 0`. Dividing by `μ(A)` gives the DLR equation for `μ(·|A)`.

**Not covered.** Extremality or ergodicity of `μ(·|A)`, the vanishing-field limit, and the
independence of the subsequence.

Catalogue: CP-18.15.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped symmDiff

namespace Coelestis.CriticalPhenomena

variable {d : ℕ}

/-- **CP-18.15.** The symmetry-broken state is a Gibbs state. For every weak limit `μ` of the
extended torus states along sides tending to infinity that has block long-range order, there are
a component `k` and a translation-invariant event `A` of positive probability such that the
conditioned state `μ(·|A)` is translation invariant, has nonzero magnetization
`⟨ω_0^k⟩_{μ(·|A)} ≠ 0`, and satisfies the DLR equation `∫ F dμ(·|A) = ∫ γ_Λ F dμ(·|A)` in every
finite volume `Λ` for every bounded measurable `F`. -/
theorem fssIVLimit_condGibbs (hd : 0 < d) {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 ≤ β)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ]
    (hconv : ∀ f : BoundedContinuousFunction (fssIVConfig d N) ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
        atTop (𝓝 (∫ ω, f ω ∂μ)))
    (hLRO : ∀ A : Finset (Fin d → ℤ),
      (A.card : ℝ) ^ 2 / 2 ≤ ∫ ω, ∑ k, (∑ z ∈ A, (ω z k : ℝ)) ^ 2 ∂μ) :
    ∃ k : Fin N, ∃ A : Set (fssIVConfig d N), MeasurableSet A ∧ 0 < μ A ∧
      (∀ t : Fin d → ℤ, (fun ω z => ω (z + t)) ⁻¹' A =ᵐ[μ] A) ∧
      (∀ t : Fin d → ℤ, (ProbabilityTheory.cond μ A).map (fun ω z => ω (z + t)) =
        ProbabilityTheory.cond μ A) ∧
      ∫ ω, (ω 0 k : ℝ) ∂(ProbabilityTheory.cond μ A) ≠ 0 ∧
      ∀ (Λ : Finset (Fin d → ℤ)) (F : fssIVConfig d N → ℝ), Measurable F →
        ∀ C : ℝ, (∀ ω, |F ω| ≤ C) →
          ∫ ω, F ω ∂(ProbabilityTheory.cond μ A) =
            ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂(ProbabilityTheory.cond μ A) := by
  sorry

end Coelestis.CriticalPhenomena
