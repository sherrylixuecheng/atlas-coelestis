import Coelestis.CriticalPhenomena.FSSInfiniteVolumeConditionedDLR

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

/-- Auxiliary (unnumbered). The global spin flip `ω ↦ -ω` is continuous on configurations. -/
theorem fssIV_continuous_flip {N : ℕ} :
    Continuous (fun (ω : fssIVConfig d N) (z : Fin d → ℤ) (k : Fin N) =>
      fssIVClamp (-(ω z k : ℝ))) := by
  have hc : Continuous fssIVClamp := by
    unfold fssIVClamp
    exact continuous_projIcc
  exact continuous_pi fun z => continuous_pi fun k => hc.comp
    (continuous_subtypeVal.comp ((continuous_apply k).comp (continuous_apply z))).neg

/-- Auxiliary (unnumbered). CP-18.7 for the global spin flip: if `r` preserves the a priori
measure and reverses the spin (`σ ∘ r = -σ`), every weak limit of the extended torus states is
invariant under `ω ↦ -ω`. -/
theorem fssIVLimit_map_flip {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) (β : ℝ) {r : S → S} (hrm : Measurable r)
    (hrμ : μ₀.map r = μ₀) (hrσ : ∀ s, σ (r s) = -σ s)
    (φ : ℕ → ℕ) (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ]
    (hconv : ∀ f : fssIVConfig d N →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
        atTop (𝓝 (∫ ω, f ω ∂μ))) :
    μ.map (fun ω z k => fssIVClamp (-(ω z k : ℝ))) = μ := by
  have hR : (-1 : Matrix (Fin N) (Fin N) ℝ)ᵀ * (-1) = 1 := by simp
  have hrσ' : ∀ s, σ (r s) = (-1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ σ s := fun s => by
    rw [hrσ, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hrot := fssIVLimit_map_rotate μ₀ hσm hUnit β hR hrm hrμ hrσ' φ μ hconv
  have hfun : (fun (ω : fssIVConfig d N) (z : Fin d → ℤ) (k : Fin N) =>
      fssIVClamp (((-1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ fun j => (ω z j : ℝ)) k)) =
      fun ω z k => fssIVClamp (-(ω z k : ℝ)) := by
    funext ω z k
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
  rwa [hfun] at hrot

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
    μ = μ' :=
  hUniq μ μ' inferInstance inferInstance
    (fun t => fssIVLimit_map_translate μ₀ hσm β φ μ hconv t)
    (fun t => fssIVLimit_map_translate μ₀ hσm β ψ μ' hconv' t)
    (fun Λ _ hFm C hFC => fssIVLimit_boxDLR_measurable μ₀ hσm hUnit hβ φ hφ μ hconv Λ hFm C hFC)
    (fun Λ _ hFm C hFC => fssIVLimit_boxDLR_measurable μ₀ hσm hUnit hβ ψ hψ μ' hconv' Λ hFm C hFC)

/-- Auxiliary (unnumbered). If any two weak limits of the extended torus states along strictly
monotone subsequences of sides coincide, then the full sequence converges weakly. Compactness of
the space of probability measures on the compact metrizable configuration space supplies the
subsequential limits. -/
theorem fssIVTorusGibbs_tendsto_of_subseqUnique {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    {β : ℝ} (hβ : 0 ≤ β)
    (hEq : ∀ φ ψ : ℕ → ℕ, StrictMono φ → StrictMono ψ → ∀ μ μ' : Measure (fssIVConfig d N),
      IsProbabilityMeasure μ → IsProbabilityMeasure μ' →
      (∀ f : fssIVConfig d N →ᵇ ℝ,
        Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
            ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
          atTop (𝓝 (∫ ω, f ω ∂μ))) →
      (∀ f : fssIVConfig d N →ᵇ ℝ,
        Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (ψ n)) σ ω)
            ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (ψ n)) β)))
          atTop (𝓝 (∫ ω, f ω ∂μ'))) → μ = μ') :
    ∃ μ : Measure (fssIVConfig d N), IsProbabilityMeasure μ ∧
      ∀ f : fssIVConfig d N →ᵇ ℝ,
        Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide n) σ ω)
            ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide n) β)))
          atTop (𝓝 (∫ ω, f ω ∂μ)) := by
  classical
  have hprob : ∀ n, IsProbabilityMeasure
      (fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide n) β)) :=
    fun n => fssGDGibbsMeasure_isProbability μ₀ hσm _ (fssIV_coupling_nonneg hβ)
  let P : ℕ → ProbabilityMeasure (fssIVConfig d N) := fun n =>
    ⟨(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide n) β)).map
        (fssIVExtend σ), by
      have := hprob n
      infer_instance⟩
  have hmapint : ∀ n (f : fssIVConfig d N →ᵇ ℝ),
      ∫ ω, f ω ∂(P n : Measure (fssIVConfig d N)) =
        ∫ ω, f (fssIVExtend (L := fssIVSide n) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide n) β)) :=
    fun n f => integral_map (fssIV_measurable_extend hσm _).aemeasurable
      f.continuous.aestronglyMeasurable
  have hconvOf : ∀ (χ : ℕ → ℕ) (ν : ProbabilityMeasure (fssIVConfig d N)),
      Tendsto (fun n => P (χ n)) atTop (𝓝 ν) → ∀ f : fssIVConfig d N →ᵇ ℝ,
        Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (χ n)) σ ω)
            ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (χ n)) β)))
          atTop (𝓝 (∫ ω, f ω ∂(ν : Measure (fssIVConfig d N)))) :=
    fun χ ν h f => ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) f).congr
      fun n => hmapint (χ n) f
  obtain ⟨μ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq P
  have hP : Tendsto P atTop (𝓝 μ) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ψ, -, hnsψ⟩ := Filter.strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨μ', χ, hχ, hlim'⟩ := CompactSpace.tendsto_subseq fun n => P (ns (ψ n))
    have heq : (μ' : Measure (fssIVConfig d N)) = μ :=
      hEq (fun n => ns (ψ (χ n))) φ (hnsψ.comp hχ) hφ μ' μ inferInstance inferInstance
        (hconvOf _ μ' hlim') (hconvOf φ μ hlim)
    refine ⟨fun n => ψ (χ n), ?_⟩
    have hμ' : μ' = μ := Subtype.ext heq
    rw [← hμ']
    exact hlim'
  exact ⟨μ, inferInstance, hconvOf (fun n => n) μ hP⟩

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
          atTop (𝓝 (∫ ω, f ω ∂μ)) :=
  fssIVTorusGibbs_tendsto_of_subseqUnique μ₀ hσm hβ
    fun φ ψ hφ hψ μ μ' hμ hμ' hc hc' => by
      have := hμ
      have := hμ'
      exact fssIVLimit_eq_of_gibbsUnique μ₀ hσm hUnit hβ hUniq φ ψ hφ hψ μ μ' hc hc'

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
  obtain ⟨φ, hφ, μ, hμ, hconv, hLRO⟩ :=
    fssIVTorusGibbs_infiniteVolumeLRO hd μ₀ hσm hUnit hβ hLarge
  have := hμ
  obtain ⟨k, A, -, hpos, -, hcinv, hne, hDLR⟩ :=
    fssIVLimit_condGibbs (by omega) μ₀ hσm hUnit hβ.le φ hφ μ hconv hLRO
  have hflipμ := fssIVLimit_map_flip μ₀ hσm hUnit β hrm hrμ hrσ φ μ hconv
  have hgc : Continuous fun ω : fssIVConfig d N => (ω 0 k : ℝ) :=
    continuous_subtypeVal.comp ((continuous_apply k).comp (continuous_apply 0))
  have hflip : ∀ ω : fssIVConfig d N, ((fssIVClamp (-(ω 0 k : ℝ))) : ℝ) = -(ω 0 k : ℝ) :=
    fun ω => fssIV_clamp_val (by rw [abs_neg]; exact abs_le.mpr (ω 0 k).2)
  have hzero : ∫ ω, (ω 0 k : ℝ) ∂μ = 0 := by
    have h1 := congrArg (fun ν => ∫ ω, (ω 0 k : ℝ) ∂ν) hflipμ
    rw [integral_map (fssIV_continuous_flip (d := d) (N := N)).aemeasurable
      hgc.aestronglyMeasurable] at h1
    simp only [hflip, integral_neg] at h1
    linarith
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) hpos.ne'
  exact ⟨μ, ProbabilityTheory.cond μ A, hμ, inferInstance,
    fun t => fssIVLimit_map_translate μ₀ hσm β φ μ hconv t, hcinv,
    fun Λ _ hFm C hFC => fssIVLimit_boxDLR_measurable μ₀ hσm hUnit hβ.le φ hφ μ hconv Λ hFm C hFC,
    hDLR, k, hzero, hne⟩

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
    μ = μ' :=
  hUniqSym μ μ' inferInstance inferInstance
    (fun t => fssIVLimit_map_translate μ₀ hσm β φ μ hconv t)
    (fun t => fssIVLimit_map_translate μ₀ hσm β ψ μ' hconv' t)
    (fssIVLimit_map_flip μ₀ hσm hUnit β hrm hrμ hrσ φ μ hconv)
    (fssIVLimit_map_flip μ₀ hσm hUnit β hrm hrμ hrσ ψ μ' hconv')
    (fun Λ _ hFm C hFC => fssIVLimit_boxDLR_measurable μ₀ hσm hUnit hβ φ hφ μ hconv Λ hFm C hFC)
    (fun Λ _ hFm C hFC => fssIVLimit_boxDLR_measurable μ₀ hσm hUnit hβ ψ hψ μ' hconv' Λ hFm C hFC)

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
          atTop (𝓝 (∫ ω, f ω ∂μ)) :=
  fssIVTorusGibbs_tendsto_of_subseqUnique μ₀ hσm hβ
    fun φ ψ hφ hψ μ μ' hμ hμ' hc hc' => by
      have := hμ
      have := hμ'
      exact fssIVLimit_eq_of_symGibbsUnique μ₀ hσm hUnit hβ hrm hrμ hrσ hUniqSym φ ψ hφ hψ
        μ μ' hc hc'

end Coelestis.CriticalPhenomena
