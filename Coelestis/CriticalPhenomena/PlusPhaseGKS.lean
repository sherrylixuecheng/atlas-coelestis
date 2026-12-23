import GibbsMeasure.Model.LebowitzMartinLof

/-!
# Infinite-volume first Griffiths inequality for the Ising plus phase (extends CP-12)

Setting. `S` is a countable set of sites carrying a locally finite simple graph `G`. The Ising
model has one uniform coupling `J` on the edges of `G` and one uniform field `h` on the sites
(GibbsMeasure's `isingPotential`, Georgii (2.16)/(2.17); spin `true` is `+1`, `false` is `-1`,
Hamiltonian `-J Σ σ_i σ_j - h Σ σ_i`). The *plus phase* `μ₊^β` (GibbsMeasure's `plusState`) is
the local limit, along the directed set of finite volumes `Λ`, of the finite-volume Gibbs
distributions at inverse temperature `β` with the all-plus boundary condition; for `J ≥ 0`,
`β ≥ 0` it exists and is an infinite-volume Gibbs measure of the Ising specification
(upstream `plusState_mem_GP`). Its magnetisation at a site `i` is
`⟨σ_i⟩₊ = μ₊^β(σ_i = +1) - μ₊^β(σ_i = -1) = 2 μ₊^β(σ_i = +1) - 1` (upstream `plusMag`).

Assumptions, each an explicit hypothesis: `0 ≤ J` (ferromagnetic), `0 ≤ h` (nonnegative field),
`0 ≤ β` (respectively `0 ≤ β₁ ≤ β₂`).

Results.
* `plus_phase_gks_first`: GKS-I in infinite volume for single spins, `⟨σ_i⟩₊ ≥ 0`.
* `plus_phase_magnetization_mono_beta`: `β ↦ ⟨σ_i⟩₊` is nondecreasing on `β ≥ 0` (the
  consequence of GKS-II that the finite-volume plus magnetisation increases with `β`, passed to
  the limit).

Proof sketch. Direct restatements of GibbsMeasure's `plusMag_nonneg` and `plusMag_mono`, which
identify the finite-volume plus magnetisation with a GKS correlation of a ferromagnetic
interaction, apply finite-volume GKS-I and Griffiths' monotonicity in `β`, and pass to the local
limit.

Not covered: GKS-I for multi-spin products `⟨σ_A⟩₊` with `|A| ≥ 2`, GKS-II
(`⟨σ_A σ_B⟩ ≥ ⟨σ_A⟩⟨σ_B⟩`) in infinite volume, couplings or fields that vary from bond to bond or
site to site, general multi-spin interactions as in CP-12, Gibbs measures other than the plus
phase, and spins other than `±1`. CP-12's finite-volume statements are unchanged.

Catalogue id: CP-111 (derived entry depending on CP-12).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory.GibbsMeasure

namespace Coelestis.CriticalPhenomena

variable {S : Type*} [Countable S] (G : SimpleGraph S) [G.LocallyFinite] (J h : ℝ)

/-- **First Griffiths inequality in the infinite-volume plus phase.** On a countable locally
finite graph with uniform coupling `J ≥ 0` and uniform field `h ≥ 0`, at every inverse
temperature `β ≥ 0` the single-site magnetisation `⟨σ_i⟩₊ = 2 μ₊^β(σ_i = +1) - 1` of the plus
phase is nonnegative. -/
theorem plus_phase_gks_first (hJ : 0 ≤ J) (hh : 0 ≤ h) {β : ℝ} (hβ : 0 ≤ β) (i : S) :
    0 ≤ plusMag G J h β i :=
  plusMag_nonneg G J h β hJ hh hβ i

/-- **The plus-phase magnetisation is nondecreasing in the inverse temperature.** On a countable
locally finite graph with uniform coupling `J ≥ 0` and uniform field `h ≥ 0`, if
`0 ≤ β₁ ≤ β₂` then `⟨σ_i⟩₊` at `β₁` is at most `⟨σ_i⟩₊` at `β₂`. -/
theorem plus_phase_magnetization_mono_beta (hJ : 0 ≤ J) (hh : 0 ≤ h) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (i : S) :
    plusMag G J h β₁ i ≤ plusMag G J h β₂ i :=
  plusMag_mono G J h hJ hh hβ₁ hβ₁₂ i

end Coelestis.CriticalPhenomena
