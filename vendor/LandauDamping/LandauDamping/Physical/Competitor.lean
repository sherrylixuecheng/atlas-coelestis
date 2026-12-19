import LandauDamping.Physical.EquilibriumClass
import LandauDamping.Physical.Field

/-!
# The physical competitor: `cleanLD.tex`'s classical solution, transcribed

`cleanLD.tex:85-103` defines a **classical solution** of the Vlasov equations, and `thm:MV`'s
uniqueness sentence quantifies over those that in addition take values continuously in
`H^k_ℓ(𝕋^d × ℝ^d)`.  `Limit.PhysicalCompetitor` is that definition and that class condition, in
one hypothesis bundle, and it is **the only place the public uniqueness clause's binders are
named**.

## Zero coefficient-space vocabulary

No field of this structure mentions `MixedCoeffField`, `CoeffIndex`, `LatticeVec`, `coeffMeasure`,
`EpsilonLimitSetup`, `EpsilonLimitEquationSetup`, `UnregClass`, `UnregProfileSolution`,
`HkmSolution`, `limitCoeffRep`, `profileReconstruction`, or any `coeff`-named lemma.  The potential
`W` occurs inside `hpde`, through `Limit.physFieldOfDensity W ρ x j` — and that is the **source's
own** spelling of the field, not Lean bookkeeping: `cleanLD.tex` displays `E_f` through `Ŵ(k)`, and
`physFieldOfDensity` is the lattice synthesis of `−i k_j Ŵ(k)·ρ̂(k)`, where `ρ̂` is
`Limit.massOneCoeff` — the textbook `(2π)^{-d}∫_{Q_d}ρ e^{-i⟪k,·⟫}` — of the competitor's own
physical density.  `LatticeVec` therefore appears exactly where the source
works in Fourier series, and nowhere else.  **There is no `gradW` parameter and no hypothesis on
`∇W` as a physical-space function** (GATE U2-c).

## Where the source's sentences land

| `cleanLD.tex` | field |
|---|---|
| `f ∈ C¹_{t,x,v}([t₁,t₂) × 𝕋^d × ℝ^d)` | `hC1`, `𝕋^d` being the `2π`-periodic lift (`hper`) |
| `n₀ := ∫∫ f` constant in time | `hmass` |
| `ρ(t,x) = ∫ f dv ∈ C_{t,x}` | `hrho` |
| `E_f = ∇W ∗ (ρ − n₀)` | the `Limit.physFieldOfDensity` summand of `hpde` (GATE U2-c) |
| `∂_t f + v·∇_x f + E_f·∇_v f = 0` everywhere on `(t₁,t₂) × 𝕋^d × ℝ^d` | `hpde` |
| `∑_{|α| ≤ ℓ} ‖v^α f(t)‖_{H^k}` finite | `hclass` |
| …and continuous in `t` | `hcont` |

`hclass` is asserted on `F t` itself — the source's spelling — rather than on the perturbation
`F t − f⁰`, and `Limit.memPhysHkEll_sub_schwartz_iff` is what makes that legitimate: `f⁰` is
Schwartz, hence in every `H^K_L`, so the two conditions are equivalent and the analysis layers may
work with whichever they need.

## The equilibrium in this bundle is the **literal** `f⁰`, and that is now a theorem

The `f0` binder above is `cleanLD.tex`'s own Schwartz equilibrium, and
`Limit.PhysicalCompetitor.memPhysHkEll_sub` / `Limit.physProfile` subtract it literally — no
dilation, no rescaling.  `_formalization/deferrals.yaml`'s
`MATH-R10-competitor-coefficient-convention` recorded that the coefficient machinery's equilibrium
family `Limit.analyticMomentFamilyOfSchwartz f⁰` is *not* the family of that literal `f⁰` (it is
the family of a `2π`-dilated proxy), so that a naive identification would compare the competitor
against a different equilibrium from the one the existence side produces.

`LandauDamping/Physical/CompetitorEquilibrium.lean` closes that, exactly and with no weakening
here: `Limit.physCompetitorFamily_schwartz` proves the competitor's own velocity-moment family of
this literal `f⁰` **is** `Limit.analyticMomentFamilyOfSchwartz (Limit.velocityDilate f⁰)`, and
`Limit.physProfile_eq_sub_equilibriumSummand` says the same in physical space — what `physProfile`
subtracts is exactly the equilibrium summand of the public initial-trace clause, read at the
dilate.  Since `Limit.velocityDilate_surjective` shows the dilation is onto `𝓢(ℝ^d,ℂ)`, reading the
machinery at `𝒟f⁰` relabels the equilibrium binder and restricts nothing.  **No field of this
structure changed, and none needed to.**

## Faithfulness

**Weaker on exactly two recorded counts.**

* `hreal` — the competitor is additionally assumed real-valued.  The source's `f` is a
  distribution function and is real by definition; the Lean carrier is `ℂ`-valued and does not
  encode it.  Same class of pin as `hf0conj`/`hinconj` (`MATH-P08-Wreal`); the constructed
  solution's own reality is separately open (`MATH-R8-reconstruction-real-valued`).
* The `ContDiff ℝ K` conjunct inside `Limit.MemPhysHkEll` — the class asks for `K` continuous
  derivatives where `H^k_ℓ` asks for `K` weak ones (GATE U4-a; recorded on
  `MomentSobolev`'s `alignment:` row and in `MATH-R10-physical-class-order`).

Everything else is the source's definition verbatim.  The admissibility of `K`, `L` is **not** a
field: it is a theorem-level hypothesis, so that the strengthened floors stay visible as one
printed inequality per index (GATE U1-c).

## Regime

`t ∈ [0, T]` for the class and the mass, `t ∈ [0, T)` for the `C¹` regularity, `t ∈ (0, T)` for the
equation.  Every `x` in the cover `X d` and every `v ∈ ℝ^d`.

This follows the source's `[t₁,t₂)` / `(t₁,t₂)` split with `t₁ = 0`, `t₂ = T` on the `C¹` and
equation fields, but it is **not** that split verbatim: `hclass`, `hcont`, `hrho` and `hmass` are
asked on the **closed** `[0, T]`, where `cleanLD.tex` asks them on the half-open `[t₁,t₂)`.  That
is a slightly stronger hypothesis on the competitor, i.e. a narrowing of the class the uniqueness
clause covers.  It costs the public statement nothing, because
`Limit.exists_physicalVlasovSolution_unique` quantifies the competitor's horizon `T₁` over every
value above `T`, so a competitor on `[0,T₁)` supplies the closed `[0,T']` for any `T' < T₁`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-- **`cleanLD.tex`'s classical solution, plus `thm:MV`'s uniqueness class, as one bundle.**

Read the module docstring for the sentence-by-sentence correspondence and for the two recorded
counts on which this is weaker than the source.

The equation `hpde` is written through a witness `Lf` for the total derivative rather than through
`fderiv`, so that no differentiability side condition has to be discharged before the equation can
be stated: `HasFDerivAt … Lf (t, x, v)` *is* the source's `C¹` differentiability at the point, and
the three directional evaluations `Lf (1, v, 0)`, `Lf (0, 0, e_j)` pick out `∂_t f + v·∇_x f` and
`∂_{v_j} f`. -/
structure PhysicalCompetitor (W : LatticeVec d → ℂ) (T : ℝ) (K L : ℕ)
    (n0 : ℂ) (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ) : Prop where
  /-- The position variable lives on `𝕋^d`, realized as the `2π`-periodic lift. -/
  hper : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin d)), PeriodicX2pi fun x : X d => F t x v
  /-- `f ∈ C¹_{t,x,v}([0,T) × 𝕋^d × ℝ^d)`. -/
  hC1 : ContDiffOn ℝ 1 (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) => F p.1 p.2.1 p.2.2)
    (Set.Ico (0 : ℝ) T ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d))))
  /-- A distribution function is real valued.  **Recorded divergence**: the Lean carrier is
  `ℂ`-valued, so this is an added hypothesis rather than a consequence of the type. -/
  hreal : ∀ (t : ℝ) (x : X d) (v : EuclideanSpace ℝ (Fin d)),
    (starRingEnd ℂ) (F t x v) = F t x v
  /-- `∑_{|α| ≤ L} ‖v^α f(t)‖_{H^K_{x,v}} < ∞`, at every horizon time. -/
  hclass : ∀ t ∈ Set.Icc (0 : ℝ) T, MemPhysHkEll K L (F t)
  /-- …and that quantity depends continuously on `t`. -/
  hcont : ContinuousOn (fun t => physHkEllNorm K L (F t)) (Set.Icc (0 : ℝ) T)
  /-- `ρ(t,x) = ∫ f dv` is continuous in `(t, x)`. -/
  hrho : ContinuousOn (fun p : ℝ × X d => ∫ v : EuclideanSpace ℝ (Fin d), F p.1 p.2 v)
    (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (X d)))
  /-- `n₀ := ∫_{𝕋^d × ℝ^d} f` is constant in time, and equal to the named `n0`. -/
  hmass : ∀ t ∈ Set.Icc (0 : ℝ) T,
    (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
      ∫ v : EuclideanSpace ℝ (Fin d), F t x v) = n0
  /-- `∂_t f + v·∇_x f + E_f·∇_v f = 0` everywhere on `(0,T) × 𝕋^d × ℝ^d`, with
  `E_f = ∇W ∗ (ρ − n₀)` spelled the way `cleanLD.tex` itself displays it (GATE U2-**c**): the
  lattice synthesis `Limit.physFieldOfDensity W ρ`, whose coefficients are `−i k_j Ŵ(k)·ρ̂(k)` with
  `ρ̂` the mass-one coefficient of the competitor's own density.  It is **not** the real-space
  convolution `Limit.torusConv`: under the source's only hypothesis on the kernel,
  `|Ŵ(k)| ≤ C_w|k|^{-2}`, `∇W` is a genuine distribution and that integral is undefined for
  `d ≥ 2`.  `Limit.torusConv_gradW_eq_physFieldOfDensity` identifies the two on the subclass of
  kernels where both make sense; see the module docstring. -/
  hpde : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
    ∃ Lf : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ,
      HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2) Lf (t, x, v)
        ∧ Lf ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d)))
          + ∑ j : Fin d,
              physFieldOfDensity W
                  (fun y : X d => (∫ w : EuclideanSpace ℝ (Fin d), F t y w) - n0) x j
                * Lf ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ)) = 0

/-! ## The perturbation, in the class -/

/-- The competitor's perturbation `F(t) − f⁰` lies in the same class as `F(t)`, because `f⁰` is
Schwartz and therefore in every `H^K_L`.

This is the lemma that lets `PhysicalCompetitor.hclass` be stated the source's way — on `f(t)` —
while every analysis layer works with the perturbation. -/
theorem PhysicalCompetitor.memPhysHkEll_sub {W : LatticeVec d → ℂ}
    {T : ℝ} {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (H : PhysicalCompetitor W T K L n0 f0 F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    MemPhysHkEll K L (fun x v => F t x v - f0 v) :=
  (memPhysHkEll_sub_schwartz_iff f0).mpr (H.hclass t ht)

/-- The perturbation is `2π`-periodic in position, `f⁰` being independent of `x`. -/
theorem PhysicalCompetitor.periodic_sub {W : LatticeVec d → ℂ}
    {T : ℝ} {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (H : PhysicalCompetitor W T K L n0 f0 F) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    PeriodicX2pi fun x : X d => F t x v - f0 v := by
  intro m x
  simp only [sub_left_inj]
  exact H.hper t v m x

end

end Limit

end LandauDamping
