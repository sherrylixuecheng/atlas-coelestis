import CoelestisStatements.CriticalPhenomena.FSSInfiniteVolumeLimit
import CoelestisShared.CriticalPhenomena.FSSInfiniteVolume
import CoelestisShared.CriticalPhenomena.FSSInfiniteVolumeBox
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# CP-18 · DLR equation in every finite volume for the infinite-volume O(N) limit

**Theory.** Fröhlich–Simon–Spencer (1976) construct the infinite-volume O(N) state as a limit of
periodic Gibbs states. A Gibbs (DLR) state of the nearest-neighbour model satisfies, for every
finite volume `Λ ⊂ ℤ^d` and every bounded measurable observable `F`, the DLR equation
`∫ F dμ = ∫ γ_Λ F dμ`, where `γ_Λ` is the Gibbs specification in `Λ` with boundary condition
outside `Λ`. This file proves that every weak limit of the periodically extended torus states
satisfies these equations. It extends the single-site equation of CP-18.8–CP-18.9 to all finite
volumes and to bounded measurable observables.

**Setting and assumptions.** As in `FSSInfiniteVolumeLimit`: a single-spin space `S` with a
finite nonzero a priori measure `μ₀`, a measurable spin map `σ : S → ℝ^N` with values on the unit
sphere (`hUnit`), the nearest-neighbour torus coupling `fssUniTorusCoupling β` with `β ≥ 0`. The
specification `fssIVBoxKernel μ₀ σ β Λ` (in `CoelestisShared/CriticalPhenomena/FSSInfiniteVolumeBox`)
uses the bond energy `fssIVBoxEnergy β Λ`, i.e. `(β/2)` times the sum of `|η_u - η_v|²` over the
nearest-neighbour bonds meeting `Λ`, and the product a priori measure `fssIVBoxPrior μ₀ σ Λ`.
The limit hypothesis is the same as in CP-18.9: weak convergence along a strictly monotone
subsequence of sides `2 φ(n) + 4`; no other property of the limit is used.

**Results.**
* `fssIVTorusGibbs_boxDLR` (CP-18.12): on the torus, `E_L[f ∘ ext] = E_L[(γ_Λ f) ∘ ext]` for a
  bounded continuous `f` depending only on the sites in `Δ`, when reduction mod `L` is injective
  on `Δ` together with `Λ` and its neighbours.
* `fssIVLimit_boxDLR` (CP-18.13): every weak limit satisfies `∫ f dμ = ∫ γ_Λ f dμ` for every
  finite `Λ` and every local bounded continuous `f`.
* `fssIVLimit_boxDLR_measurable` (CP-18.14): the same for every bounded measurable `F`.

**Proof sketch.** On the torus the Gibbs density factorises as `e^{-H_Λ} · e^{-(rest)}`, where
the rest does not depend on the spins at the image of `Λ`; integrating out those spins
(`lintegral_eq_of_lmarginal_eq`) and transporting the product measure on the image of `Λ` to
`fssIVBoxPrior` gives the identity. The limit passes because `γ_Λ f` is again bounded,
continuous and local. For bounded measurable `F`, the measure
`ν = ((μ ⊗ ν^Λ) with density e^{-H_Λ}/Z_Λ).map (updateFinset · Λ ·)` satisfies
`∫ F dν = ∫ γ_Λ F dμ`; by the continuous case its finite-dimensional marginals agree with those
of `μ` (bounded continuous functions determine finite Borel measures), so `ν = μ` by the
π-system of measurable cylinders.

**Not covered.** The DLR property of the symmetry-broken state `μ(·|A)` of CP-18.11 and the
independence of the subsequence.

Catalogue: CP-18.12–CP-18.14.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology BoundedContinuousFunction

namespace Coelestis.CriticalPhenomena

variable {d L : ℕ}

/-! ### The neighbourhood of a finite volume -/

/-! ### The specification in `Λ`: continuity, positivity, locality -/

/-! ### The DLR identity on the torus -/

/-- **CP-18.12.** DLR identity in a finite volume `Λ` on the torus: for a bounded continuous
observable `f` depending only on the sites in `Δ`, if the reduction mod `L` is injective on `Δ`
together with `Λ` and its nearest neighbours, then `E_L[f ∘ ext] = E_L[(γ_Λ f) ∘ ext]`. -/
theorem fssIVTorusGibbs_boxDLR [NeZero L] {N : ℕ} {S : Type*}
    [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ}
    (hβ : 0 ≤ β) (Λ Δ : Finset (Fin d → ℤ))
    (hinj : Set.InjOn (fssIVTorusSite L) ((Δ ∪ fssIVBoxNbhd Λ : Finset _) : Set (Fin d → ℤ)))
    (f : fssIVConfig d N →ᵇ ℝ)
    (hloc : ∀ ω ω' : fssIVConfig d N, (∀ z ∈ Δ, ω z = ω' z) → f ω = f ω') :
    ∫ ω : (Fin d → ZMod L) → S, f (fssIVExtend σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) =
      ∫ ω : (Fin d → ZMod L) → S, fssIVBoxKernel μ₀ σ β Λ f (fssIVExtend σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) := by
  sorry

/-- **CP-18.13.** DLR equation in every finite volume for the infinite-volume limit: for every
weak limit `μ` of the extended torus states along sides tending to infinity, every finite volume
`Λ` and every bounded continuous `f` depending only on the sites in a finite set `Δ`,
`∫ f dμ = ∫ γ_Λ f dμ`, where `γ_Λ` is the nearest-neighbour O(N) Gibbs specification in `Λ`
(`fssIVBoxKernel`). -/
theorem fssIVLimit_boxDLR {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 ≤ β)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ]
    (hconv : ∀ f : fssIVConfig d N →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
        atTop (𝓝 (∫ ω, f ω ∂μ)))
    (Λ Δ : Finset (Fin d → ℤ)) (f : fssIVConfig d N →ᵇ ℝ)
    (hloc : ∀ ω ω' : fssIVConfig d N, (∀ z ∈ Δ, ω z = ω' z) → f ω = f ω') :
    ∫ ω, f ω ∂μ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ f ω ∂μ := by
  sorry

/-! ### From local continuous to bounded measurable observables -/

/-- **CP-18.14.** DLR equation in every finite volume for bounded measurable observables: for
every weak limit `μ` of the extended torus states along sides tending to infinity, every finite
volume `Λ` and every bounded measurable `F`, `∫ F dμ = ∫ γ_Λ F dμ`. -/
theorem fssIVLimit_boxDLR_measurable {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 ≤ β)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ]
    (hconv : ∀ f : fssIVConfig d N →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
        atTop (𝓝 (∫ ω, f ω ∂μ)))
    (Λ : Finset (Fin d → ℤ)) {F : fssIVConfig d N → ℝ} (hFm : Measurable F) (C : ℝ)
    (hFC : ∀ ω, |F ω| ≤ C) :
    ∫ ω, F ω ∂μ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂μ := by
  sorry

end Coelestis.CriticalPhenomena
