import GibbsMeasure.Model.IsingFKG
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# FKG inequality for the ferromagnetic nearest-neighbour Ising model (extends CP-14)

Setting. `S` is a set of sites carrying a locally finite simple graph `G`. A configuration assigns
`true` (spin `+1`) or `false` (spin `-1`) to every site. The Ising Hamiltonian of a finite volume
`Λ` (GibbsMeasure's `isingPotential`, Georgii (2.16)/(2.17)) is
`H_Λ(σ) = -J Σ_{bonds meeting Λ} σ_i σ_j - h Σ_{i ∈ Λ} σ_i`, with one uniform coupling `J` on
the edges of `G` and one uniform field `h`. Given a boundary configuration `ω` outside `Λ`, the
finite-volume Gibbs weights of the inner configurations `ζ : Λ → Bool` are
`μ(ζ) = exp(-β H_Λ(ζ ω)) / Σ_ξ exp(-β H_Λ(ξ ω))` (GibbsMeasure's `isingDensity`), and
`⟨F⟩ = Σ_ζ μ(ζ) F(ζ)`. Spins are ordered by `false < true` and configurations pointwise, so
`ζ ⊓ ξ` and `ζ ⊔ ξ` are the sitewise minimum and maximum. A finite graph with free boundary is
the case `Λ = S` (finite), where `ω` plays no role.

Assumptions, each an explicit hypothesis: ferromagnetic coupling `0 ≤ J`, nonnegative inverse
temperature `0 ≤ β`; the field `h` is arbitrary (any sign).

Results.
* `ising_fkg_nonneg`: for nonnegative increasing `F`, `G'`, `⟨F⟩⟨G'⟩ ≤ ⟨F G'⟩`. This is Mathlib's
  `fkg` (CP-14) applied to the Ising weights.
* `ising_fkg`: the same for all increasing real `F`, `G'` of any sign (positive correlation of
  increasing observables), obtained by shifting by the values at the all-minus configuration.

Proof sketch. GibbsMeasure's `isingDensity_mul_le` with equal boundary conditions is the
log-supermodularity `μ(ζ) μ(ξ) ≤ μ(ζ ⊓ ξ) μ(ζ ⊔ ξ)` (submodularity of the ferromagnetic
Hamiltonian). Mathlib's `fkg` on the finite distributive lattice `Λ → Bool` and the normalisation
`Σ μ = 1` give the nonnegative case. Subtracting `F(⊥)` and `G'(⊥)` makes increasing observables
nonnegative and leaves the covariance unchanged.

Not covered: couplings that vary from bond to bond, multi-spin interactions, antiferromagnetic
couplings, spins other than `±1`, and the infinite-volume Gibbs measures. Holley's
monotonicity in the boundary condition is the upstream
`MeasureTheory.GibbsMeasure.stochasticallyLE_isingSpecification_of_le` and is not restated here.

Catalogue id: CP-110 (derived entry depending on CP-14).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory.GibbsMeasure

namespace Coelestis.CriticalPhenomena

variable {S : Type*} [DecidableEq S] (G : SimpleGraph S) [G.LocallyFinite] (J h β : ℝ)

/-- **FKG inequality for the ferromagnetic Ising model, nonnegative observables.** For `J ≥ 0`,
`β ≥ 0` and any field `h`, nonnegative increasing functions of the spins in a finite volume
`Λ` (with boundary condition `ω`) are positively correlated in the finite-volume Gibbs
distribution: `⟨F⟩ ⟨G'⟩ ≤ ⟨F G'⟩`. -/
theorem ising_fkg_nonneg (hJ : 0 ≤ J) (hβ : 0 ≤ β) (Λ : Finset S) (ω : S → Bool)
    {F G' : (Λ → Bool) → ℝ} (hF₀ : 0 ≤ F) (hG₀ : 0 ≤ G') (hF : Monotone F)
    (hG : Monotone G') :
    (∑ ζ, isingDensity G J h β Λ ω ζ * F ζ) * (∑ ζ, isingDensity G J h β Λ ω ζ * G' ζ)
      ≤ ∑ ζ, isingDensity G J h β Λ ω ζ * (F ζ * G' ζ) := by
  have key := fkg (μ := isingDensity G J h β Λ ω) (f := F) (g := G')
    (isingDensity_nonneg G J h β Λ ω) hF₀ hG₀ hF hG
    (fun a b ↦ isingDensity_mul_le G J h β hJ hβ Λ (le_refl ω) a b)
  simpa only [sum_isingDensity, one_mul] using key

/-- **FKG inequality for the ferromagnetic Ising model.** For `J ≥ 0`, `β ≥ 0` and any field
`h`, any two increasing real functions of the spins in a finite volume `Λ` (with boundary
condition `ω`) are positively correlated in the finite-volume Gibbs distribution:
`⟨F⟩ ⟨G'⟩ ≤ ⟨F G'⟩`. -/
theorem ising_fkg (hJ : 0 ≤ J) (hβ : 0 ≤ β) (Λ : Finset S) (ω : S → Bool)
    {F G' : (Λ → Bool) → ℝ} (hF : Monotone F) (hG : Monotone G') :
    (∑ ζ, isingDensity G J h β Λ ω ζ * F ζ) * (∑ ζ, isingDensity G J h β Λ ω ζ * G' ζ)
      ≤ ∑ ζ, isingDensity G J h β Λ ω ζ * (F ζ * G' ζ) := by
  have hsum : ∑ ζ, isingDensity G J h β Λ ω ζ = 1 := sum_isingDensity G J h β Λ ω
  set a : ℝ := F ⊥ with ha
  set b : ℝ := G' ⊥ with hb
  have hF₀ : 0 ≤ fun ζ ↦ F ζ - a := fun ζ ↦ sub_nonneg.2 (hF bot_le)
  have hG₀ : 0 ≤ fun ζ ↦ G' ζ - b := fun ζ ↦ sub_nonneg.2 (hG bot_le)
  have hF' : Monotone fun ζ ↦ F ζ - a := fun _ _ hle ↦ sub_le_sub_right (hF hle) a
  have hG' : Monotone fun ζ ↦ G' ζ - b := fun _ _ hle ↦ sub_le_sub_right (hG hle) b
  have key := ising_fkg_nonneg G J h β hJ hβ Λ ω hF₀ hG₀ hF' hG'
  have e1 : ∑ ζ, isingDensity G J h β Λ ω ζ * (F ζ - a)
      = (∑ ζ, isingDensity G J h β Λ ω ζ * F ζ) - a := by
    have hpt : ∀ ζ, isingDensity G J h β Λ ω ζ * (F ζ - a)
        = isingDensity G J h β Λ ω ζ * F ζ - a * isingDensity G J h β Λ ω ζ :=
      fun ζ ↦ by ring
    rw [Finset.sum_congr rfl fun ζ _ ↦ hpt ζ, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      mul_one]
  have e2 : ∑ ζ, isingDensity G J h β Λ ω ζ * (G' ζ - b)
      = (∑ ζ, isingDensity G J h β Λ ω ζ * G' ζ) - b := by
    have hpt : ∀ ζ, isingDensity G J h β Λ ω ζ * (G' ζ - b)
        = isingDensity G J h β Λ ω ζ * G' ζ - b * isingDensity G J h β Λ ω ζ :=
      fun ζ ↦ by ring
    rw [Finset.sum_congr rfl fun ζ _ ↦ hpt ζ, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      mul_one]
  have e3 : ∑ ζ, isingDensity G J h β Λ ω ζ * ((F ζ - a) * (G' ζ - b))
      = (∑ ζ, isingDensity G J h β Λ ω ζ * (F ζ * G' ζ))
        - b * (∑ ζ, isingDensity G J h β Λ ω ζ * F ζ)
        - a * (∑ ζ, isingDensity G J h β Λ ω ζ * G' ζ) + a * b := by
    have hpt : ∀ ζ, isingDensity G J h β Λ ω ζ * ((F ζ - a) * (G' ζ - b))
        = isingDensity G J h β Λ ω ζ * (F ζ * G' ζ)
          - b * (isingDensity G J h β Λ ω ζ * F ζ)
          - a * (isingDensity G J h β Λ ω ζ * G' ζ)
          + a * b * isingDensity G J h β Λ ω ζ :=
      fun ζ ↦ by ring
    rw [Finset.sum_congr rfl fun ζ _ ↦ hpt ζ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum,
      mul_one]
  simp only [e1, e2, e3] at key
  nlinarith [key]

end Coelestis.CriticalPhenomena
