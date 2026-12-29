import Coelestis.QuantumFieldTheory.WilsonElitzurExtensiveSource

/-!
# QF-29 · Elitzur's theorem in the infinite-volume limit: volume first, then source

Theory: local gauge symmetry cannot be broken spontaneously (Elitzur 1975). Spontaneous
breaking of a symmetry is tested by the order of limits `lim_{h → 0} lim_{V → ∞} ⟨A⟩_{V,h}`:
first the infinite-volume limit at fixed source strength `h`, then the source is removed.
Elitzur's theorem says that for a gauge-variant local observable this double limit is zero.

Setting: the periodic four-dimensional Wilson lattice of the vendored YangMillsTarget model
(QF-93), a compact gauge group with a two-sided invariant Haar probability `ν` on links, a
fixed Wilson coupling `β`, and any sequence of periodic volumes `L n` (for instance
`L n → ∞`). The infinite-volume expectation at source strength `h` is the limit of the
finite-volume expectations along a subsequence of the volumes, which may depend on `h`; this
is the thermodynamic-limit state evaluated on the observable. Bounded real sequences always have
such limits, so the state exists (Bolzano–Weierstrass).

Assumptions, each an explicit hypothesis: in volume `L n` the observable `A n` is measurable,
`|A n| ≤ M` uniformly in `n`, and its Haar average over the gauge orbit at a vertex `v n`
vanishes (the observable is gauge variant at `v n`). A fixed local observable restricted to
each volume is the intended example.

Results:
* `elitzur_order_of_limits`: an abstract order-of-limits lemma. If the finite-volume values
  are bounded by `f h` uniformly in the volume and `f h → 0` as `h → 0`, every subsequential
  infinite-volume value `ω h` satisfies `|ω h| ≤ f h`, and `ω h → 0`.
* `wilson_elitzur_infinite_volume`: pure Wilson theory with the extensive source
  `h · Σ_ℓ Re tr U_ℓ`: the infinite-volume value exists along a subsequence for every `h`, any
  choice of it is bounded by `(exp (16 (N+1) |h|) - 1) M`, and it tends to `0` as `h → 0`.
* `higgs_elitzur_infinite_volume`: the same with matter fields, a locally gauge-invariant
  matter action bounded on each volume and a source `|S| ≤ K` uniform in volume, with bound
  `(exp (2 K |h|) - 1) M`.

Proof sketch: the volume-uniform bounds of QF-93.10 and QF-93.14 pass to limits of
subsequences because `|·|` is continuous; the bound tends to zero with `h`, and squeezing
gives the order of limits.

Not covered: infinite-volume Gibbs measures in the DLR sense (here the state is the
thermodynamic limit of finite-volume expectations, evaluated on the observable), extensive
sources with matter fields, unbounded matter actions such as a Higgs field with a radial mode,
fermionic matter and continuum limits.

Catalogue ids: QF-29.1–QF-29.3. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Filter MeasureTheory Topology YangMills
namespace Coelestis.QuantumFieldTheory

/-- Order of limits from a volume-uniform bound. If `|E n h| ≤ f h` for every volume index
`n` and `f h → 0` as `h → 0`, then every subsequential limit `ω h` of `n ↦ E n h` satisfies
`|ω h| ≤ f h`, and `ω h → 0` as `h → 0`. -/
theorem elitzur_order_of_limits (E : ℕ → ℝ → ℝ) (f ω : ℝ → ℝ)
    (hE : ∀ n h, |E n h| ≤ f h) (hf : Tendsto f (𝓝 0) (𝓝 0))
    (hω : ∀ h, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => E (φ k) h) atTop (𝓝 (ω h))) :
    (∀ h, |ω h| ≤ f h) ∧ Tendsto ω (𝓝 0) (𝓝 0) := by
  have hb : ∀ h, |ω h| ≤ f h := fun h => by
    obtain ⟨φ, -, hφ⟩ := hω h
    exact le_of_tendsto' ((continuous_abs.tendsto _).comp hφ) (fun k => hE (φ k) h)
  refine ⟨hb, squeeze_zero_norm (fun h => ?_) hf⟩
  rw [Real.norm_eq_abs]
  exact hb h

/-- A sequence bounded uniformly has a convergent subsequence (Bolzano–Weierstrass); used for
existence of the infinite-volume value. -/
private theorem exists_subseq_tendsto_of_abs_le (x : ℕ → ℝ) (C : ℝ) (hx : ∀ n, |x n| ≤ C) :
    ∃ (a : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun k => x (φ k)) atTop (𝓝 a) := by
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-C) C)).tendsto_subseq (fun n => abs_le.mp (hx n))
  exact ⟨a, φ, hφ, hlim⟩

variable {g : GaugeGroup}

/-- **Elitzur's theorem, infinite-volume form, pure Wilson theory with the extensive source.**
For gauge-variant observables bounded uniformly in volume, the infinite-volume expectation at
source strength `h` exists along a subsequence of volumes; any such choice `ω h` obeys the
volume-uniform bound, and `lim_{h → 0} ω h = 0`. -/
theorem wilson_elitzur_infinite_volume (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β : ℝ)
    (A : ∀ n, Configuration g (L n) → ℝ) (M : ℝ)
    (hAm : ∀ n, Measurable (A n)) (hAb : ∀ n U, |A n U| ≤ M)
    (havg : ∀ n U, (∫ a, A n (wilsonLocalLinks (v n) a U) ∂ν) = 0) :
    (∀ h : ℝ, ∃ (a : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => wilsonSourcedExpectation ν β h wilsonLinkSource (A (φ k)))
        atTop (𝓝 a)) ∧
    ∀ ω : ℝ → ℝ, (∀ h, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k => wilsonSourcedExpectation ν β h wilsonLinkSource (A (φ k)))
          atTop (𝓝 (ω h))) →
      (∀ h, |ω h| ≤ (Real.exp (|h| * (16 * ((g.n + 1 : ℕ) : ℝ))) - 1) * M) ∧
      Tendsto ω (𝓝 0) (𝓝 0) := by
  set f : ℝ → ℝ := fun h => (Real.exp (|h| * (16 * ((g.n + 1 : ℕ) : ℝ))) - 1) * M with hfdef
  have hE : ∀ n h, |wilsonSourcedExpectation ν β h wilsonLinkSource (A n)| ≤ f h :=
    fun n h => wilson_elitzur_extensive_source_bound (v n) ν β h (A n) M (hAm n) (hAb n) (havg n)
  have hf : Tendsto f (𝓝 0) (𝓝 0) := by
    have hc : Continuous f := by rw [hfdef]; fun_prop
    simpa [hfdef] using hc.tendsto 0
  refine ⟨fun h => exists_subseq_tendsto_of_abs_le _ (f h) (fun n => hE n h), fun ω hω => ?_⟩
  exact elitzur_order_of_limits (fun n h => wilsonSourcedExpectation ν β h wilsonLinkSource (A n))
    f ω hE hf hω

/-- **Elitzur's theorem, infinite-volume form, with matter fields.** Matter valued in a
measurable space with a gauge action and an invariant single-site probability `ρ`, a measurable
locally gauge-invariant matter action `H n` bounded on each volume, a measurable source
`|S n| ≤ K` uniformly in volume and gauge-variant observables `|A n| ≤ M`. The infinite-volume
expectation exists along a subsequence for every `h`; any such choice `ω h` obeys
`|ω h| ≤ (exp (2 |h| K) - 1) M`, and `lim_{h → 0} ω h = 0`. -/
theorem higgs_elitzur_infinite_volume {X : Type*} [MulAction g.image X] [MeasurableSpace X]
    [MeasurableSMul₂ g.image X] (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : g.image, MeasurePreserving (fun y : X => a • y) ρ ρ)
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β : ℝ)
    (H S A : ∀ n, Configuration g (L n) × (Site (L n) → X) → ℝ) (R : ℕ → ℝ) (K M : ℝ)
    (hHm : ∀ n, Measurable (H n)) (hSm : ∀ n, Measurable (S n)) (hAm : ∀ n, Measurable (A n))
    (hGauge : ∀ n (w : Site (L n)) (a : g.image) (p : Configuration g (L n) × (Site (L n) → X)),
      H n (higgsLocalTransform w a p) = H n p)
    (hHb : ∀ n p, |H n p| ≤ R n) (hK : 0 ≤ K)
    (hSb : ∀ n p, |S n p| ≤ K) (hAb : ∀ n p, |A n p| ≤ M)
    (havg : ∀ n p, (∫ a, A n (higgsLocalTransform (v n) a p) ∂ν) = 0) :
    (∀ h : ℝ, ∃ (a : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => higgsSourcedExpectation ν ρ β h (H (φ k)) (S (φ k)) (A (φ k)))
        atTop (𝓝 a)) ∧
    ∀ ω : ℝ → ℝ, (∀ h, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k => higgsSourcedExpectation ν ρ β h (H (φ k)) (S (φ k)) (A (φ k)))
          atTop (𝓝 (ω h))) →
      (∀ h, |ω h| ≤ (Real.exp (2 * |h| * K) - 1) * M) ∧ Tendsto ω (𝓝 0) (𝓝 0) := by
  set f : ℝ → ℝ := fun h => (Real.exp (2 * |h| * K) - 1) * M with hfdef
  have hE : ∀ n h, |higgsSourcedExpectation ν ρ β h (H n) (S n) (A n)| ≤ f h :=
    fun n h => weu_higgs_elitzur_uniform_bound (v n) ν ρ hρ β h (H n) (S n) (A n) (R n) K M
      (hHm n) (hSm n) (hAm n) (hGauge n) (hHb n) hK (hSb n) (hAb n) (havg n)
  have hf : Tendsto f (𝓝 0) (𝓝 0) := by
    have hc : Continuous f := by rw [hfdef]; fun_prop
    simpa [hfdef] using hc.tendsto 0
  refine ⟨fun h => exists_subseq_tendsto_of_abs_le _ (f h) (fun n => hE n h), fun ω hω => ?_⟩
  exact elitzur_order_of_limits (fun n h => higgsSourcedExpectation ν ρ β h (H n) (S n) (A n))
    f ω hE hf hω

end Coelestis.QuantumFieldTheory
