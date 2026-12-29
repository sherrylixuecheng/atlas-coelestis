import CoelestisStatements.CriticalPhenomena.FSSUniformLongRangeOrder
import CoelestisShared.CriticalPhenomena.FSSInfiniteVolume
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Probability.ConditionalProbability

/-!
# CP-18 · Infinite-volume limit of the torus O(N) Gibbs states with long-range order

**Theory.** Fröhlich–Simon–Spencer (1976): for the nearest-neighbour classical O(N) model on
`ℤ^d`, `d ≥ 3`, at large `β`, the periodic-box Gibbs states have long-range order uniformly in
the volume (CP-64), and their thermodynamic limit is an infinite-volume state with long-range
order. This file constructs such a limit and transfers the bound to it.

**Setting and assumptions.** As in CP-64 (`FSSUniformLongRangeOrder`): a single-spin space `S`
with a finite nonzero a priori measure `μ₀`, a measurable spin map `σ : S → ℝ^N` with values on
the unit sphere (`hUnit`), the coupling `fssUniTorusCoupling β` on `(ZMod L)^d`, `d ≥ 3`
(`hd`), `β > 0` and `β ≥ 4 N K(d)` (`hLarge`). The boxes have sides `L_n = 2n + 4`
(`fssIVSide`, even and larger than `2`). Torus configurations are extended periodically to
`ℤ^d` (`fssIVExtend`); the infinite-volume configuration space `fssIVConfig d N` assigns to
each site `N` components in `[-1, 1]`, a compact metrizable space. The limit is a weak limit of
the pushed-forward torus states along a subsequence of sides.

**Results.**
* `fssIVTorusGibbs_integral_translate`: the torus Gibbs expectation is translation invariant.
* `fssIVTorusGibbs_block_ge`: for every set `B` of torus sites,
  `|B|² E|Σ_{x∈V} σ_x|² ≤ |V|² E|Σ_{x∈B} σ_x|²`.
* `fssIVTorusGibbs_blockLRO_half`: for `d ≥ 3`, even `L > 2` and `β ≥ 4 N K(d)`,
  `E|Σ_{x∈B} σ_x|² ≥ |B|²/2` for every set `B` of torus sites.
* `fssIVTorusGibbs_infiniteVolumeLRO`: there are a subsequence of sides and a probability
  measure `μ` on `fssIVConfig d N` such that the extended torus states converge weakly to `μ`,
  and `E_μ|Σ_{z∈A} ω_z|² ≥ |A|²/2` for every finite `A ⊂ ℤ^d`.
* `fssIVLimit_map_translate`: every such weak limit is invariant under the lattice shifts.
* `fssIVTorusGibbs_integral_rotate`, `fssIVLimit_map_rotate`: if the a priori measure is invariant
  under a rotation `R` (`Rᵀ R = 1`), realised by a measure-preserving `r : S → S` with
  `σ ∘ r = R σ` (explicit hypotheses), the torus states and every weak limit are invariant under
  the site-wise rotation.
* `fssIVTorusGibbs_siteDLR`, `fssIVLimit_siteDLR`: single-site DLR equation. For a site `x` and a
  bounded continuous `f` depending only on the sites in a finite `Δ`,
  `∫ f dμ = ∫ γ_x f dμ`, where `γ_x f(η) = ∫ f(η^{x←b}) e^{-H_x} dν(b) / ∫ e^{-H_x} dν(b)`,
  `H_x = (β/2) Σ_{y ~ x} |η_x - η_y|²` (`fssIVSiteEnergy`) and `ν` is `μ₀` pushed to `[-1,1]^N`.
* `fssIVMeanErgodic_box`: multi-parameter von Neumann mean ergodic theorem. For a representation
  `T` of `ℕ^d` by contractions of a real Hilbert space (`d` commuting contractions), the box
  averages `R^{-d} Σ_{n ∈ {0,…,R-1}^d} T n x` converge to the orthogonal projection of `x` onto
  the joint fixed subspace.
* `fssIVLimit_meanErgodic`: for any probability measure on `fssIVConfig d N` invariant under all
  shifts of `ℤ^d` and satisfying the block bound, the box averages `R^{-d} Σ_{n∈{0..R-1}^d} ω_n`
  converge in `L²` to a `ℤ^d`-invariant empirical magnetization `m` with `E|m|² ≥ 1/2`, and
  `∫_A ω_0 = ∫_A m` on every `ℤ^d`-invariant event `A`.
* `fssIVLimit_spontaneousMagnetization` (route (a)): under the same hypotheses there are a
  component `k` and a `ℤ^d`-invariant measurable event `A` with `μ A > 0` such that the
  conditioned state `μ(· | A)` is invariant under every shift of `ℤ^d` and `⟨ω_0^k⟩_{μ(·|A)} ≠ 0`.

**Proof sketch.** The `|V|` translates `B + t` cover every site `|B|` times, so
`|B| Σ_V σ = Σ_t Σ_{B+t} σ`; Cauchy–Schwarz over `t` and translation invariance give the block
bound, and CP-64.5 gives `E|Σ_V σ|² ≥ |V|²/2`. The space of probability measures on the compact
metrizable `fssIVConfig d N` is compact (Prokhorov) and metrizable (Lévy–Prokhorov), hence
sequentially compact. For a finite `A ⊂ ℤ^d` the reduction mod `L` is injective on `A` once
`L` exceeds twice the largest coordinate, and `ω ↦ Σ_k (Σ_{z∈A} ω_z^k)²` is bounded and
continuous, so the block bound passes to the weak limit.
Invariance: the torus expectations are invariant (relabelling of the product measure, or
measure preservation of `r` and `|R a - R b| = |a - b|`), the shift or rotation commutes with
the periodic extension, and two finite Borel measures with equal integrals of all bounded
continuous functions coincide. DLR: on the torus the energy splits into the bonds at the image
`s` of `x`, which equal `H_x` of the extension once the reduction is injective near `x`, and a
part not involving `s`; integrating out the spin at `s` (Mathlib's `lmarginal`) gives the torus
identity for nonnegative `f`, and `f + ‖f‖` gives it in general. The kernel of a continuous `f`
is continuous (parametric integrals on compact spaces), so both sides pass to the weak limit.
Multi-parameter mean ergodic theorem: by induction on `d`. The box sum over `ℕ^(d+1)` factors as
the one-parameter average in the first coordinate applied to the box average over the remaining
`d` coordinates; the latter converges by induction to a projection `y'`, the former converges to
the projection onto the fixed space of the first generator (Mathlib's one-operator von Neumann
theorem), and both averaging operators are contractions. The limit is fixed by the remaining
generators because they commute with the first average, and `x - y` is orthogonal to the joint
fixed space by the two orthogonality relations.
Route (a): the shifts by `ℕ^d` act by Koopman isometries of `L²(μ)`; the box averages of `ω_0^k`
converge to its projection `m_k` onto the joint fixed space. The block bound on the box
`{0,…,R-1}^d` gives `E|average|² ≥ 1/2`, which passes to the limit. Invariance under `ℕ^d`
gives invariance under `ℤ^d` (write `t = p - q` with `p, q ∈ ℕ^d`). Some `m_k` is nonzero in
`L²`; for invariant `A` the indicator is jointly fixed, so `∫_A ω_0^k = ∫_A m_k`; taking
`A = {m_k > 0}` or `{m_k < 0}` gives an event of positive measure with nonzero integral, and
conditioning a shift-invariant measure on a shift-invariant event keeps it shift invariant.

**Not covered.** The DLR equation is proved for single sites and local continuous observables
only (not for all finite volumes and bounded measurable observables). The limit is not shown to
be independent of the subsequence. Spontaneous magnetization is proved in the conditioned form
above (route (a)): the conditioned state `μ(· | A)` is `ℤ^d`-invariant but is not shown to be a
Gibbs (DLR) state, nor extremal/ergodic; no ergodic decomposition or vanishing-field limit is
constructed. The mean ergodic theorem is stated for real Hilbert spaces and box averages over
`{0,…,R-1}^d` only. The single-spin measure is arbitrary but the spins
are unit vectors; the threshold `4 N K(d)` is far from optimal.

Catalogue: CP-18.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology BoundedContinuousFunction

namespace Coelestis.CriticalPhenomena

variable {d L : ℕ}

/-- Translation invariance of the torus Gibbs expectation: shifting every site by `t` does not
change the expectation of any observable. -/
theorem fssIVTorusGibbs_integral_translate [NeZero L] {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ) (β : ℝ)
    (t : Fin d → ZMod L) (F : ((Fin d → ZMod L) → S) → ℝ) :
    ∫ ω : (Fin d → ZMod L) → S, F (fun x => ω (x + t))
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) =
      ∫ ω : (Fin d → ZMod L) → S, F ω ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) := by
  sorry

/-- Block bound on the torus: for every set `B` of sites,
`|B|² E[Σ_k (Σ_{x∈V} σ_x^k)²] ≤ |V|² E[Σ_k (Σ_{x∈B} σ_x^k)²]`. -/
theorem fssIVTorusGibbs_block_ge [NeZero L] {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Fin d → ZMod L)) :
    (B.card : ℝ) ^ 2 * ∫ ω : (Fin d → ZMod L) → S, ∑ k, (∑ x, σ (ω x) k) ^ 2
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) ≤
      (Fintype.card (Fin d → ZMod L) : ℝ) ^ 2 *
        ∫ ω : (Fin d → ZMod L) → S, ∑ k, (∑ x ∈ B, σ (ω x) k) ^ 2
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) := by
  sorry

/-- Block long-range order on the torus: for `d ≥ 3`, even `L > 2` and `β ≥ 4 N K(d)`,
`E[Σ_k (Σ_{x∈B} σ_x^k)²] ≥ |B|²/2` for every set `B` of sites. -/
theorem fssIVTorusGibbs_blockLRO_half [NeZero L] (hd : 3 ≤ d) (hEven : Even L) (hL : 2 < L)
    {N : ℕ} {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ}
    (hβ : 0 < β) (hLarge : 4 * N * fssUniConstant d ≤ β) (B : Finset (Fin d → ZMod L)) :
    (B.card : ℝ) ^ 2 / 2 ≤ ∫ ω : (Fin d → ZMod L) → S, ∑ k, (∑ x ∈ B, σ (ω x) k) ^ 2
      ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) := by
  sorry

/-- Infinite-volume limit with long-range order. For `d ≥ 3`, unit spins and
`β ≥ 4 N K(d)`, there are a subsequence of even sides `L_{φ n} = 2 φ(n) + 4` and a probability
measure `μ` on infinite-volume configurations such that the periodically extended torus Gibbs
states converge weakly to `μ`, and `μ` has long-range order: `E_μ[Σ_k (Σ_{z∈A} ω_z^k)²] ≥ |A|²/2`
for every finite set `A ⊂ ℤ^d`. -/
theorem fssIVTorusGibbs_infiniteVolumeLRO (hd : 3 ≤ d) {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 < β)
    (hLarge : 4 * N * fssUniConstant d ≤ β) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure (fssIVConfig d N), IsProbabilityMeasure μ ∧
      (∀ f : fssIVConfig d N →ᵇ ℝ,
        Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
            ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
          atTop (𝓝 (∫ ω, f ω ∂μ))) ∧
      ∀ A : Finset (Fin d → ℤ),
        (A.card : ℝ) ^ 2 / 2 ≤ ∫ ω, ∑ k, (∑ z ∈ A, (ω z k : ℝ)) ^ 2 ∂μ := by
  sorry

/-! ### Translation and O(N) invariance of the limit -/
open Matrix

/-- Translation invariance of every weak limit of the periodically extended torus states:
`μ ∘ θ_t⁻¹ = μ` for the lattice shift `θ_t ω = ω(· + t)`, `t ∈ ℤ^d`. -/
theorem fssIVLimit_map_translate {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ) (β : ℝ)
    (φ : ℕ → ℕ) (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ]
    (hconv : ∀ f : fssIVConfig d N →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
        atTop (𝓝 (∫ ω, f ω ∂μ)))
    (t : Fin d → ℤ) :
    μ.map (fun ω z => ω (z + t)) = μ := by
  sorry

/-- O(N) invariance of the torus Gibbs expectation under a rotation `R` (`Rᵀ R = 1`) realised on
the single-spin space by a measure-preserving map `r` with `σ ∘ r = R σ`. -/
theorem fssIVTorusGibbs_integral_rotate [NeZero L] {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ) (β : ℝ)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : Rᵀ * R = 1) {r : S → S} (hrm : Measurable r)
    (hrμ : μ₀.map r = μ₀) (hrσ : ∀ s, σ (r s) = R *ᵥ σ s)
    {F : ((Fin d → ZMod L) → S) → ℝ} (hFm : Measurable F) :
    ∫ ω : (Fin d → ZMod L) → S, F (fun x => r (ω x))
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) =
      ∫ ω : (Fin d → ZMod L) → S, F ω ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) := by
  sorry

/-- O(N) invariance of every weak limit of the extended torus states, for an O(N)-invariant
a priori measure: if `Rᵀ R = 1` and `r` preserves `μ₀` with `σ ∘ r = R σ`, the limit is invariant
under the site-wise rotation `ω_z ↦ R ω_z`. -/
theorem fssIVLimit_map_rotate {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) (β : ℝ)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : Rᵀ * R = 1) {r : S → S} (hrm : Measurable r)
    (hrμ : μ₀.map r = μ₀) (hrσ : ∀ s, σ (r s) = R *ᵥ σ s)
    (φ : ℕ → ℕ) (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ]
    (hconv : ∀ f : fssIVConfig d N →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
        atTop (𝓝 (∫ ω, f ω ∂μ))) :
    μ.map (fun ω z k => fssIVClamp ((R *ᵥ fun j => (ω z j : ℝ)) k)) = μ := by
  sorry

/-! ### Single-site DLR equation for the limit -/

/-- Single-site DLR identity on the torus: for a bounded continuous observable `f` depending
only on the sites in `Δ`, if the reduction mod `L` is injective on `Δ ∪ (x + {-1,0,1}^d)` and
`L > 3`, then `E_L[f ∘ ext] = E_L[(γ_x f) ∘ ext]`. -/
theorem fssIVTorusGibbs_siteDLR [NeZero L] (hL : 3 < L) {N : ℕ} {S : Type*}
    [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ}
    (hβ : 0 ≤ β) (x : Fin d → ℤ) (Δ : Finset (Fin d → ℤ))
    (hinj : Set.InjOn (fssIVTorusSite L) ((Δ ∪ fssIVNbhd x : Finset _) : Set (Fin d → ℤ)))
    (f : fssIVConfig d N →ᵇ ℝ)
    (hloc : ∀ ω ω' : fssIVConfig d N, (∀ z ∈ Δ, ω z = ω' z) → f ω = f ω') :
    ∫ ω : (Fin d → ZMod L) → S, f (fssIVExtend σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) =
      ∫ ω : (Fin d → ZMod L) → S, fssIVSiteKernel μ₀ σ β x f (fssIVExtend σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) := by
  sorry

/-- Single-site DLR equation for the infinite-volume limit: for every weak limit `μ` of the
extended torus states along sides tending to infinity, every site `x` and every bounded continuous
`f` depending only on the sites in a finite set `Δ`, `∫ f dμ = ∫ γ_x f dμ`, where `γ_x` is the
single-site nearest-neighbour O(N) Gibbs specification at `x` (`fssIVSiteKernel`). -/
theorem fssIVLimit_siteDLR {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 ≤ β)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ]
    (hconv : ∀ f : fssIVConfig d N →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
        atTop (𝓝 (∫ ω, f ω ∂μ)))
    (x : Fin d → ℤ) (Δ : Finset (Fin d → ℤ)) (f : fssIVConfig d N →ᵇ ℝ)
    (hloc : ∀ ω ω' : fssIVConfig d N, (∀ z ∈ Δ, ω z = ω' z) → f ω = f ω') :
    ∫ ω, f ω ∂μ = ∫ ω, fssIVSiteKernel μ₀ σ β x f ω ∂μ := by
  sorry

/-! ### Multi-parameter mean ergodic theorem and spontaneous magnetization (route (a)) -/

/-- **Multi-parameter von Neumann mean ergodic theorem** (box averages). Let `E` be a real Hilbert
space and `T : ℕ^d → (E →L[ℝ] E)` a representation of the additive monoid `ℕ^d`
(`T 0 = 1`, `T (m + n) = T m * T n`) by contractions (`‖T n‖ ≤ 1`); equivalently, `d` commuting
contractions `T e_i`. Then for every `x` the box averages
`R^{-d} Σ_{n ∈ {0,…,R-1}^d} T n x` converge to the orthogonal projection `y` of `x` onto the joint
fixed subspace `{v | ∀ n, T n v = v}`: `y` is jointly fixed and `x - y` is orthogonal to every
jointly fixed vector. -/
theorem fssIVMeanErgodic_box {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {d : ℕ} (T : (Fin d → ℕ) → E →L[ℝ] E) (hT0 : T 0 = 1)
    (hTadd : ∀ m n, T (m + n) = T m * T n) (hT : ∀ n, ‖T n‖ ≤ 1) (x : E) :
    ∃ y : E, (∀ n, T n y = y) ∧ (∀ v : E, (∀ n, T n v = v) → inner ℝ v (x - y) = 0) ∧
      Tendsto (fun R : ℕ => ((R : ℝ) ^ d)⁻¹ •
        ∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.range R), T n x) atTop (𝓝 y) := by
  sorry

/-- **Mean ergodic theorem on `ℤ^d`** for the infinite-volume state, with the long-range-order
lower bound. Let `μ` be a probability measure on infinite-volume configurations that is invariant
under all lattice shifts and has long-range order `E_μ|Σ_{z∈A} ω_z|² ≥ |A|²/2` for every finite
`A ⊂ ℤ^d`. Then the box averages `m_R = R^{-d} Σ_{n ∈ {0,…,R-1}^d} ω_n` converge in `L²(μ)` to an
empirical magnetization `m̄` that is invariant (a.e.) under every shift of `ℤ^d`, with
`E_μ |m̄|² ≥ 1/2`, and `∫_A ω_0 dμ = ∫_A m̄ dμ` for every `ℤ^d`-invariant event `A` (`m̄` is the
projection of `ω_0` onto the shift-invariant functions). -/
theorem fssIVLimit_meanErgodic {N : ℕ} (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ]
    (hinv : ∀ t : Fin d → ℤ, μ.map (fun ω z => ω (z + t)) = μ)
    (hLRO : ∀ A : Finset (Fin d → ℤ),
      (A.card : ℝ) ^ 2 / 2 ≤ ∫ ω, ∑ k, (∑ z ∈ A, (ω z k : ℝ)) ^ 2 ∂μ) :
    ∃ m : fssIVConfig d N → Fin N → ℝ,
      (∀ k, AEStronglyMeasurable (fun ω => m ω k) μ) ∧
      (∀ k (t : Fin d → ℤ), (fun ω => m (fun z => ω (z + t)) k) =ᵐ[μ] fun ω => m ω k) ∧
      (∀ k, Tendsto (fun R : ℕ => ∫ ω, (((R : ℝ) ^ d)⁻¹ *
          ∑ n ∈ Fintype.piFinset (fun _ : Fin d => Finset.range R), (ω (fun i => (n i : ℤ)) k : ℝ) -
          m ω k) ^ 2 ∂μ) atTop (𝓝 0)) ∧
      1 / 2 ≤ ∫ ω, ∑ k, (m ω k) ^ 2 ∂μ ∧
      (∀ k (A : Set (fssIVConfig d N)), MeasurableSet A →
        (∀ t : Fin d → ℤ, (fun ω z => ω (z + t)) ⁻¹' A =ᵐ[μ] A) →
          ∫ ω in A, (ω 0 k : ℝ) ∂μ = ∫ ω in A, m ω k ∂μ) := by
  sorry

/-- **Spontaneous magnetization** by conditioning on the empirical magnetization (route (a)).
Under the hypotheses of `fssIVLimit_meanErgodic` there are a component `k` and a measurable event
`A` of positive probability, invariant (up to null sets) under every shift of `ℤ^d`, such that
the conditioned state `μ(· | A)` is invariant under all shifts of `ℤ^d` and has nonzero
magnetization at the origin: `⟨ω_0^k⟩_{μ(·|A)} ≠ 0`. -/
theorem fssIVLimit_spontaneousMagnetization {N : ℕ} (μ : Measure (fssIVConfig d N))
    [IsProbabilityMeasure μ]
    (hinv : ∀ t : Fin d → ℤ, μ.map (fun ω z => ω (z + t)) = μ)
    (hLRO : ∀ A : Finset (Fin d → ℤ),
      (A.card : ℝ) ^ 2 / 2 ≤ ∫ ω, ∑ k, (∑ z ∈ A, (ω z k : ℝ)) ^ 2 ∂μ) :
    ∃ k : Fin N, ∃ A : Set (fssIVConfig d N), MeasurableSet A ∧ 0 < μ A ∧
      (∀ t : Fin d → ℤ, (fun ω z => ω (z + t)) ⁻¹' A =ᵐ[μ] A) ∧
      (∀ t : Fin d → ℤ, (ProbabilityTheory.cond μ A).map (fun ω z => ω (z + t)) =
        ProbabilityTheory.cond μ A) ∧
      ∫ ω, (ω 0 k : ℝ) ∂(ProbabilityTheory.cond μ A) ≠ 0 := by
  sorry

end Coelestis.CriticalPhenomena
