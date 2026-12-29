import CoelestisStatements.CriticalPhenomena.FSSInfiniteVolumeConditionedDLR

/-!
# CP-18 · Independence of the subsequence under uniqueness of the Gibbs state, and its failure

**Theory.** Fröhlich–Simon–Spencer (1976) obtain the infinite-volume O(N) state as a limit of
periodic Gibbs states. CP-18.4 extracts a weakly convergent subsequence by compactness, and
CP-18.5 and CP-18.14 show that every such subsequential limit is a translation-invariant Gibbs
(DLR) state of the nearest-neighbour specification `γ_Λ = fssIVBoxKernel μ₀ σ β Λ`. Whether the
limit depends on the subsequence is the question addressed here.

* `fssIVLimit_eq_of_gibbsUnique` (CP-18.16): if the specification has at most one
  translation-invariant Gibbs probability measure (explicit hypothesis `hUniq`), then any two
  subsequential limits coincide.
* `fssIVTorusGibbs_tendsto_of_gibbsUnique` (CP-18.17): under the same hypothesis the whole
  sequence of extended periodic states (sides `2 n + 4`) converges weakly; no subsequence is needed.
* `fssIVLimit_gibbsNonUnique` (CP-18.18): in the long-range-order regime of CP-18.4
  (`d ≥ 3`, `β ≥ 4 N K(d)`) with a spin-flip-symmetric a priori measure (`r` preserves `μ₀`,
  `σ ∘ r = -σ`), the hypothesis `hUniq` fails: the CP-18.4 limit `μ` and the conditioned state
  `μ(·|A)` of CP-18.15 are two different translation-invariant Gibbs states (`⟨ω_0^k⟩` is `0`
  for one and nonzero for the other). So CP-18.16–CP-18.17 cannot cover that regime.
* `fssIVLimit_eq_of_symGibbsUnique` (CP-18.19) and `fssIVTorusGibbs_tendsto_of_symGibbsUnique`
  (CP-18.20): for a flip-symmetric a priori measure, the same two conclusions under the weaker
  hypothesis `hUniqSym` that there is at most one Gibbs probability measure invariant under all
  translations and under the global flip `ω ↦ -ω`. Every subsequential limit has these
  invariances (CP-18.5, CP-18.7 with `R = -1`). CP-18.18 does not refute `hUniqSym`, because the
  symmetry-broken state is not flip-invariant.

**Setting and assumptions.** As in CP-18.14: unit spins, a finite nonzero a priori measure, `β ≥ 0`.
The uniqueness hypothesis is stated for translation-invariant Gibbs probability measures, the
DLR equation being required in every finite volume for every bounded measurable observable.
It is weaker than uniqueness of all Gibbs measures, and `hUniqSym` is weaker still. Neither is
proved here from a more basic condition (for example a Dobrushin-type condition at small `β`, or,
for `hUniqSym` in the Ising case at low temperature, a classification of the
translation-invariant Gibbs states).

**Proof sketch.** CP-18.16: both limits are translation invariant (CP-18.5) and Gibbs (CP-18.14),
so `hUniq` identifies them. CP-18.19: as CP-18.16, adding flip invariance
of both limits (CP-18.7 with `R = -1`). CP-18.17 and CP-18.20: the space of probability measures on the compact metrizable
configuration space is compact and metrizable. Every subsequence has a further strictly monotone
subsequence that converges, and by CP-18.16 its limit is the limit of one fixed subsequence, so
the whole sequence converges. CP-18.18: CP-18.7 with `R = -1` gives `μ ∘ (ω ↦ -ω)⁻¹ = μ`, hence
`∫ ω_0^k dμ = 0`. CP-18.15 gives `∫ ω_0^k dμ(·|A) ≠ 0`.

**Not covered.** Unconditional independence of the subsequence in the long-range-order regime.
There `hUniq` fails (CP-18.18); `hUniqSym` is the natural replacement but is not derived here,
so the regime is covered only conditionally by CP-18.19–CP-18.20.

Catalogue: CP-18.16–CP-18.20.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Matrix BoundedContinuousFunction

namespace Coelestis.CriticalPhenomena

variable {d : ℕ}

/-- **CP-18.16.** Independence of the subsequence under uniqueness. If the nearest-neighbour
O(N) specification has at most one translation-invariant Gibbs probability measure, then any two
weak limits of the extended torus states, along any two strictly monotone subsequences of sides,
are equal. -/
theorem fssIVLimit_eq_of_gibbsUnique {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hUniq : ∀ ν₁ ν₂ : Measure (fssIVConfig d N), IsProbabilityMeasure ν₁ →
      IsProbabilityMeasure ν₂ →
      (∀ t : Fin d → ℤ, ν₁.map (fun ω z => ω (z + t)) = ν₁) →
      (∀ t : Fin d → ℤ, ν₂.map (fun ω z => ω (z + t)) = ν₂) →
      (∀ (Λ : Finset (Fin d → ℤ)) (F : fssIVConfig d N → ℝ), Measurable F →
        ∀ C : ℝ, (∀ ω, |F ω| ≤ C) → ∫ ω, F ω ∂ν₁ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂ν₁) →
      (∀ (Λ : Finset (Fin d → ℤ)) (F : fssIVConfig d N → ℝ), Measurable F →
        ∀ C : ℝ, (∀ ω, |F ω| ≤ C) → ∫ ω, F ω ∂ν₂ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂ν₂) →
      ν₁ = ν₂)
    (φ ψ : ℕ → ℕ) (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (μ μ' : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hconv : ∀ f : fssIVConfig d N →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
        atTop (𝓝 (∫ ω, f ω ∂μ)))
    (hconv' : ∀ f : fssIVConfig d N →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (ψ n)) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (ψ n)) β)))
        atTop (𝓝 (∫ ω, f ω ∂μ'))) :
    μ = μ' := by
  sorry

/-- **CP-18.17.** Convergence of the whole sequence under uniqueness. If the nearest-neighbour
O(N) specification has at most one translation-invariant Gibbs probability measure, then the
extended torus states on the even boxes of side `2 n + 4` converge weakly, along the full
sequence, to a probability measure on `ℤ^d`-configurations. -/
theorem fssIVTorusGibbs_tendsto_of_gibbsUnique {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 ≤ β)
    (hUniq : ∀ ν₁ ν₂ : Measure (fssIVConfig d N), IsProbabilityMeasure ν₁ →
      IsProbabilityMeasure ν₂ →
      (∀ t : Fin d → ℤ, ν₁.map (fun ω z => ω (z + t)) = ν₁) →
      (∀ t : Fin d → ℤ, ν₂.map (fun ω z => ω (z + t)) = ν₂) →
      (∀ (Λ : Finset (Fin d → ℤ)) (F : fssIVConfig d N → ℝ), Measurable F →
        ∀ C : ℝ, (∀ ω, |F ω| ≤ C) → ∫ ω, F ω ∂ν₁ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂ν₁) →
      (∀ (Λ : Finset (Fin d → ℤ)) (F : fssIVConfig d N → ℝ), Measurable F →
        ∀ C : ℝ, (∀ ω, |F ω| ≤ C) → ∫ ω, F ω ∂ν₂ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂ν₂) →
      ν₁ = ν₂) :
    ∃ μ : Measure (fssIVConfig d N), IsProbabilityMeasure μ ∧
      ∀ f : fssIVConfig d N →ᵇ ℝ,
        Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide n) σ ω)
            ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide n) β)))
          atTop (𝓝 (∫ ω, f ω ∂μ)) := by
  sorry

/-- **CP-18.18.** Uniqueness fails in the long-range-order regime. For `d ≥ 3`, unit spins,
`β ≥ 4 N K(d)` and an a priori measure invariant under a spin flip (`r` preserves `μ₀` and
`σ ∘ r = -σ`), the nearest-neighbour O(N) specification has two different translation-invariant
Gibbs probability measures; one has zero and the other nonzero magnetization `⟨ω_0^k⟩`. Hence the
uniqueness hypothesis of CP-18.16–CP-18.17 fails in this regime. -/
theorem fssIVLimit_gibbsNonUnique (hd : 3 ≤ d) {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 < β)
    (hLarge : 4 * N * fssUniConstant d ≤ β) {r : S → S} (hrm : Measurable r)
    (hrμ : μ₀.map r = μ₀) (hrσ : ∀ s, σ (r s) = -σ s) :
    ∃ ν₁ ν₂ : Measure (fssIVConfig d N), IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
      (∀ t : Fin d → ℤ, ν₁.map (fun ω z => ω (z + t)) = ν₁) ∧
      (∀ t : Fin d → ℤ, ν₂.map (fun ω z => ω (z + t)) = ν₂) ∧
      (∀ (Λ : Finset (Fin d → ℤ)) (F : fssIVConfig d N → ℝ), Measurable F →
        ∀ C : ℝ, (∀ ω, |F ω| ≤ C) → ∫ ω, F ω ∂ν₁ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂ν₁) ∧
      (∀ (Λ : Finset (Fin d → ℤ)) (F : fssIVConfig d N → ℝ), Measurable F →
        ∀ C : ℝ, (∀ ω, |F ω| ≤ C) → ∫ ω, F ω ∂ν₂ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂ν₂) ∧
      ∃ k : Fin N, ∫ ω, (ω 0 k : ℝ) ∂ν₁ = 0 ∧ ∫ ω, (ω 0 k : ℝ) ∂ν₂ ≠ 0 := by
  sorry

/-- **CP-18.19.** Independence of the subsequence under uniqueness of the flip-symmetric
translation-invariant Gibbs state. Let the a priori measure be invariant under a spin flip
(`r` preserves `μ₀`, `σ ∘ r = -σ`). If the nearest-neighbour O(N) specification has at most one
Gibbs probability measure that is invariant under all translations and under `ω ↦ -ω`, then any
two weak limits of the extended torus states, along any two strictly monotone subsequences of
sides, are equal. Unlike the hypothesis of CP-18.16, this one is not refuted by CP-18.18: the
symmetry-broken state of CP-18.15 is not flip-invariant. -/
theorem fssIVLimit_eq_of_symGibbsUnique {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 ≤ β) {r : S → S} (hrm : Measurable r)
    (hrμ : μ₀.map r = μ₀) (hrσ : ∀ s, σ (r s) = -σ s)
    (hUniqSym : ∀ ν₁ ν₂ : Measure (fssIVConfig d N), IsProbabilityMeasure ν₁ →
      IsProbabilityMeasure ν₂ →
      (∀ t : Fin d → ℤ, ν₁.map (fun ω z => ω (z + t)) = ν₁) →
      (∀ t : Fin d → ℤ, ν₂.map (fun ω z => ω (z + t)) = ν₂) →
      ν₁.map (fun ω z k => fssIVClamp (-(ω z k : ℝ))) = ν₁ →
      ν₂.map (fun ω z k => fssIVClamp (-(ω z k : ℝ))) = ν₂ →
      (∀ (Λ : Finset (Fin d → ℤ)) (F : fssIVConfig d N → ℝ), Measurable F →
        ∀ C : ℝ, (∀ ω, |F ω| ≤ C) → ∫ ω, F ω ∂ν₁ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂ν₁) →
      (∀ (Λ : Finset (Fin d → ℤ)) (F : fssIVConfig d N → ℝ), Measurable F →
        ∀ C : ℝ, (∀ ω, |F ω| ≤ C) → ∫ ω, F ω ∂ν₂ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂ν₂) →
      ν₁ = ν₂)
    (φ ψ : ℕ → ℕ) (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (μ μ' : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hconv : ∀ f : fssIVConfig d N →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
        atTop (𝓝 (∫ ω, f ω ∂μ)))
    (hconv' : ∀ f : fssIVConfig d N →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (ψ n)) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (ψ n)) β)))
        atTop (𝓝 (∫ ω, f ω ∂μ'))) :
    μ = μ' := by
  sorry

/-- **CP-18.20.** Convergence of the whole sequence under uniqueness of the flip-symmetric
translation-invariant Gibbs state. Under the hypotheses of CP-18.19, the extended torus states on
the even boxes of side `2 n + 4` converge weakly, along the full sequence, to a probability
measure on `ℤ^d`-configurations. -/
theorem fssIVTorusGibbs_tendsto_of_symGibbsUnique {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 ≤ β) {r : S → S} (hrm : Measurable r)
    (hrμ : μ₀.map r = μ₀) (hrσ : ∀ s, σ (r s) = -σ s)
    (hUniqSym : ∀ ν₁ ν₂ : Measure (fssIVConfig d N), IsProbabilityMeasure ν₁ →
      IsProbabilityMeasure ν₂ →
      (∀ t : Fin d → ℤ, ν₁.map (fun ω z => ω (z + t)) = ν₁) →
      (∀ t : Fin d → ℤ, ν₂.map (fun ω z => ω (z + t)) = ν₂) →
      ν₁.map (fun ω z k => fssIVClamp (-(ω z k : ℝ))) = ν₁ →
      ν₂.map (fun ω z k => fssIVClamp (-(ω z k : ℝ))) = ν₂ →
      (∀ (Λ : Finset (Fin d → ℤ)) (F : fssIVConfig d N → ℝ), Measurable F →
        ∀ C : ℝ, (∀ ω, |F ω| ≤ C) → ∫ ω, F ω ∂ν₁ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂ν₁) →
      (∀ (Λ : Finset (Fin d → ℤ)) (F : fssIVConfig d N → ℝ), Measurable F →
        ∀ C : ℝ, (∀ ω, |F ω| ≤ C) → ∫ ω, F ω ∂ν₂ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂ν₂) →
      ν₁ = ν₂) :
    ∃ μ : Measure (fssIVConfig d N), IsProbabilityMeasure μ ∧
      ∀ f : fssIVConfig d N →ᵇ ℝ,
        Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide n) σ ω)
            ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide n) β)))
          atTop (𝓝 (∫ ω, f ω ∂μ)) := by
  sorry

end Coelestis.CriticalPhenomena
