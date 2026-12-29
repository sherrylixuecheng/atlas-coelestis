import CoelestisShared.CriticalPhenomena.FSSInfiniteVolume
import Mathlib.Data.Finset.Update
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Shared definitions for the finite-volume DLR equation of the infinite-volume O(N) limit (CP-18)

Contract definitions used by `Coelestis/CriticalPhenomena/FSSInfiniteVolumeBoxDLR.lean` and its
statement. They extend the single-site definitions of
`CoelestisShared/CriticalPhenomena/FSSInfiniteVolume.lean` to a finite volume `Λ ⊂ ℤ^d`; they are
kept in a separate file so that the existing contract file is unchanged.

* `fssIVBoxNbhd Λ`: the volume `Λ` together with its nearest neighbours,
  `⋃_{x ∈ Λ} (x + {-1, 0, 1}^d)`.
* `fssIVBoxEnergy β Λ η`: the energy of the bonds meeting `Λ`,
  `(1/4) Σ_{u,v ∈ fssIVBoxNbhd Λ, u ∈ Λ or v ∈ Λ} J(u,v) |η_u - η_v|²`, i.e.
  `(β/2) Σ_{{u,v} nearest neighbours, {u,v} ∩ Λ ≠ ∅} |η_u - η_v|²`.
* `fssIVBoxPrior μ₀ σ Λ`: the product over `Λ` of the single-spin measures `fssIVSingleSite μ₀ σ`.
* `fssIVBoxKernel μ₀ σ β Λ f η`: the Gibbs specification in `Λ` with boundary condition `η`
  applied to `f`,
  `∫ f(η_{Λᶜ} ξ_Λ) e^{-H_Λ(η_{Λᶜ} ξ_Λ)} dν^Λ(ξ) / ∫ e^{-H_Λ(η_{Λᶜ} ξ_Λ)} dν^Λ(ξ)`,
  where `η_{Λᶜ} ξ_Λ = Function.updateFinset η Λ ξ`.

For `Λ = {x}` these reduce to `fssIVNbhd x`, `fssIVSiteEnergy`, `fssIVSingleSite` and
`fssIVSiteKernel`.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- The volume `Λ` together with its nearest neighbours. -/
def fssIVBoxNbhd {d : ℕ} (Λ : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  Λ.biUnion fssIVNbhd

/-- Energy of the nearest-neighbour bonds meeting the finite volume `Λ`. -/
noncomputable def fssIVBoxEnergy {d N : ℕ} (β : ℝ) (Λ : Finset (Fin d → ℤ))
    (η : fssIVConfig d N) : ℝ :=
  (1 / 4 : ℝ) * ∑ u ∈ fssIVBoxNbhd Λ, ∑ v ∈ fssIVBoxNbhd Λ,
    if u ∈ Λ ∨ v ∈ Λ then
      fssIVLatticeCoupling β u v * ∑ k, ((η u k : ℝ) - (η v k : ℝ)) ^ 2
    else 0

/-- Product over `Λ` of the single-spin a priori measures pushed to `[-1, 1]^N`. -/
noncomputable def fssIVBoxPrior {d N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : MeasureTheory.Measure S) (σ : S → Fin N → ℝ) (Λ : Finset (Fin d → ℤ)) :
    MeasureTheory.Measure ((z : Λ) → Fin N → Set.Icc (-1 : ℝ) 1) :=
  MeasureTheory.Measure.pi fun _ => fssIVSingleSite μ₀ σ

/-- The Gibbs specification in the finite volume `Λ` with boundary condition `η`, applied to `f`. -/
noncomputable def fssIVBoxKernel {d N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : MeasureTheory.Measure S) (σ : S → Fin N → ℝ) (β : ℝ) (Λ : Finset (Fin d → ℤ))
    (f : fssIVConfig d N → ℝ) (η : fssIVConfig d N) : ℝ :=
  (∫ b, f (Function.updateFinset η Λ b) *
      Real.exp (-fssIVBoxEnergy β Λ (Function.updateFinset η Λ b)) ∂fssIVBoxPrior μ₀ σ Λ) /
    ∫ b, Real.exp (-fssIVBoxEnergy β Λ (Function.updateFinset η Λ b)) ∂fssIVBoxPrior μ₀ σ Λ

end Coelestis.CriticalPhenomena
