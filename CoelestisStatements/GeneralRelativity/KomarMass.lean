import GRLab.SSRicci
import Lightlike.Spacetime.RiemannSymmetry
import Lightlike.GR.Schwarzschild

/-!
# GR-25 · Komar mass of a stationary spacetime

For a spacetime with a Killing field `ξ` the Komar integral over a closed 2-surface `S`,

  `K[S] = −(1/8π) ∮_S ⋆dξ`,  `(⋆dξ)_{ab} = ε_{abcd} ∇^c ξ^d`,

does not change when `S` is moved through vacuum (Stokes' theorem plus the contracted Killing
identity `∇^a∇_a ξ_b = −R_{ba} ξ^a`), its change between two surfaces is the volume integral of
`(1/4π) R_{ab} n^a ξ^b = 2(T_{ab} − ½ T g_{ab}) n^a ξ^b` (Einstein's equations), and for the
time-translation Killing field of Schwarzschild it equals the mass `M` (Komar 1959; Wald §11.2).

**Units and conventions.** Geometrized units `G = c = 1`, signature `(−, +, +, +)`, Einstein
equations `G_{ab} = 8π T_{ab}`. All curvature is GRLab's chart-level calculus (`GRLab.Curvature`,
the same as GR-21): `Γ^a_{bc} = ½ g^{ad}(∂_b g_{dc} + ∂_c g_{db} − ∂_d g_{bc})`,
`R^a_{bcd} = ∂_c Γ^a_{db} − ∂_d Γ^a_{cb} + Γ^a_{ce} Γ^e_{db} − Γ^a_{de} Γ^e_{cb}` (Wald/Carroll),
`R_{bd} = R^a_{bad}`, with `∂_b = GRLab.pderiv b`, the derivative along a coordinate line.
Covariant derivatives of a covector field `ξ_a`: `∇_a ξ_b = ∂_a ξ_b − Γ^c_{ab} ξ_c`
(`killingCovDeriv`) and `∇_a∇_b ξ_c = ∂_a(∇_b ξ_c) − Γ^e_{ab} ∇_e ξ_c − Γ^e_{ac} ∇_b ξ_e`
(`killingCovDerivTwo`). `ξ` is Killing on `U` when `∇_a ξ_b + ∇_b ξ_a = 0` on `U`.

## Part I: the Killing identity in an arbitrary chart

Setting: an open set `U ⊆ ℝⁿ` with a coordinate metric `g` that is smooth, symmetric and invertible
on `U` (`Lightlike.IsCoordMetric g U`, any signature, any `n`), and a covector field `ξ` with `C^∞`
components on `U`.
* `killing_ricci_identity` (GR-25.1): Ricci identity `∇_a∇_b ξ_c − ∇_b∇_a ξ_c = −R^d_{cab} ξ_d`
  (no Killing assumption).
* `killing_identity` (GR-25.2): for a Killing covector on `U`, `∇_a∇_b ξ_c = R^d_{abc} ξ_d`, i.e.
  `R_{dabc} ξ^d` (equivalently `R_{cbad} ξ^d`).
* `killing_wave_equation` (GR-25.3): contracted form `g^{ab} ∇_a∇_b ξ_c = −R_{cd} ξ^d`.

## Part II: the Komar integral for static spherically symmetric metrics

Setting: GRLab's chart `ssMetric f = diag(−f(r), 1/f(r), r², r² sin²θ)` in coordinates
`(t, r, θ, φ) = (y 0, y 1, y 2, y 3)` with an arbitrary lapse `f` (no field equation assumed),
and the time-translation field `ξ = ∂_t` (`staticTimeVector`), whose lowered form is
`ξ_a = g_{a0}` (`staticTimeCovector`). The surface `S_{t,r}` is the coordinate sphere
`t = const`, `r = const`, parametrized by `(θ, φ) ∈ [0, π] × [0, 2π]`.
* `komarTwoForm g ξ y = √|det g| (∇^0 ξ^1 − ∇^1 ξ^0)` is the `θφ` component `ε_{θφcd} ∇^c ξ^d`
  of `⋆dξ`, with the volume form oriented by `(t, r, θ, φ)`, `ε_{trθφ} = +√|det g|`;
  `komarIntegral g ξ t r = −(1/8π) ∫₀^π ∫₀^{2π} komarTwoForm dφ dθ`.
* The `t = const` slice has future unit normal `n^a = −g^{a0}/√(−g^{00})` (`komarSliceNormal`) and
  induced volume density `√det h`, `h` the spatial `3 × 3` block (`komarSliceVolume`);
  `komarVolumeIntegral ρ t r₁ r₂ = ∫_{r₁}^{r₂} ∫₀^π ∫₀^{2π} ρ dφ dθ dr`.
* `ss_time_isKilling` (GR-25.4): `ξ_a = g_{a0}` is Killing for `ssMetric f` wherever
  `r ≠ 0`, `f(r) ≠ 0`, `sin θ ≠ 0` and `f` is differentiable at `r` (GRLab's `ssGood`).
* `ss_komarIntegral` (GR-25.5): for `r > 0`, `f(r) ≠ 0`, `f′(r) = f₁(r)`,
  `komarIntegral = r² f′(r)/2`, independent of `t`.
* `ss_komar_gauss` (GR-25.6): on a shell `0 < r₁ ≤ r₂` with `f > 0` (static region), `f` of class
  `C¹` near the shell with `f′ = f₁`, `f₁′ = f₂` and `f₂` continuous on `[r₁, r₂]`:
  `K[S_{r₂}] − K[S_{r₁}] = ∫ (1/4π) R_{ab} n^a ξ^b √h` over the shell.
* `ss_komar_vacuum` (GR-25.7): if moreover the metric is Ricci-flat on the shell (vacuum),
  `K[S_{r₁}] = K[S_{r₂}]`: the Komar integral does not depend on the surface.
* `ss_komar_matter` (GR-25.8): if instead `G_{ab} = 8π T_{ab}` on the shell, the difference is
  `∫ 2(T_{ab} − ½ T g_{ab}) n^a ξ^b √h`, `T = g^{cd} T_{cd}`.
* `schwarzschild_komarMass` (GR-25.9): for Lightlike's Schwarzschild metric (GR-07) and any
  `r > 0`, `r ≠ 2M`, every `t`: `K[S_{t,r}] = M`.

**Proof sketch.** Part I: expanding `∇_a∇_b ξ_c − ∇_b∇_a ξ_c` in coordinates, the second partials
of `ξ` cancel (mixed partials commute, Lightlike's `pd_pd_comm`), the `Γ ∂ξ` terms cancel, and the
rest is `−R^d_{cab} ξ_d`. With `S_{abc} = ∇_a∇_b ξ_c`, the Killing equation gives
`S_{abc} = −S_{acb}`; three cyclic copies of the Ricci identity and the first Bianchi identity solve
for `S_{abc}`. Contracting with `g^{ab}` uses pair symmetry `R_{dabc} = R_{bcda}` (Lightlike's
`riemannLower_pair_symm`). GRLab's `pderiv` agrees with Lightlike's Fréchet partial `pd` for
differentiable functions (`pderiv_eq_fderiv`), so GRLab's curvature equals Lightlike's on `U`.
Part II: GRLab's `christoffel_ss` gives `∇_r ξ_t = −f′/2 = −∇_t ξ_r`, so
`komarTwoForm = r² sin θ · (−f′)` and the angular integral is `4π`. GRLab's `ricci_ss` gives
`R_tt = f(f″/2 + f′/r)`; with `n = f^{−1/2} ∂_t` and `√h = r² sin θ/√f` the Ricci density is
`(1/4π) sin θ (r² f″/2 + r f′)`, whose angular integral is `d/dr (r² f′/2)`; the fundamental
theorem of calculus gives the Gauss law. The trace-reversed Einstein equations
`R_{ab} = 8π(T_{ab} − ½ T g_{ab})` (from GRLab's `trace_einstein` in four dimensions) give the
matter form, and `f = 1 − 2M/r` gives `r² · (2M/r²)/2 = M`.

**Not covered.** A manifold-level statement: Part II uses the specific static spherically symmetric
chart and its coordinate spheres, and proves the Gauss law by a radial computation rather than by
Stokes' theorem for differential forms on a manifold (Mathlib has no such theorem); surface
independence for arbitrary homologous surfaces or for general stationary (rotating) spacetimes,
the Komar angular momentum, chart independence, the relation to ADM mass, and the axis and horizon
points `sin θ = 0`, `f = 0` (the shell results require `f > 0`). In Part I smoothness (`C^∞`) of `g`
and `ξ` is assumed, not derived.

Catalogue id: GR-25.
-/

open GRLab Matrix Real Filter Topology intervalIntegral
open scoped ContDiff

noncomputable section

namespace Coelestis.GeneralRelativity

/-! ## Covariant derivatives of a covector field -/

/-- `∇_a ξ_b = ∂_a ξ_b − Γ^c_{ab} ξ_c`. -/
def killingCovDeriv {n : ℕ} (g : MetricFn n) (ξ : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ)
    (a b : Fin n) : ℝ :=
  pderiv a (fun y => ξ y b) x - ∑ c, christoffel g x c a b * ξ x c

/-- `∇_a ∇_b ξ_c = ∂_a(∇_b ξ_c) − Γ^e_{ab} ∇_e ξ_c − Γ^e_{ac} ∇_b ξ_e`. -/
def killingCovDerivTwo {n : ℕ} (g : MetricFn n) (ξ : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ)
    (a b c : Fin n) : ℝ :=
  pderiv a (fun y => killingCovDeriv g ξ y b c) x
    - ∑ e, christoffel g x e a b * killingCovDeriv g ξ x e c
    - ∑ e, christoffel g x e a c * killingCovDeriv g ξ x b e

/-- `ξ` satisfies Killing's equation `∇_a ξ_b + ∇_b ξ_a = 0` at every point of `U`. -/
def IsKillingCovectorOn {n : ℕ} (g : MetricFn n) (ξ : (Fin n → ℝ) → Fin n → ℝ)
    (U : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ U, ∀ a b, killingCovDeriv g ξ x a b + killingCovDeriv g ξ x b a = 0

/-- Raised index `ξ^a = g^{ab} ξ_b`. -/
def killingRaise {n : ℕ} (g : MetricFn n) (ξ : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ)
    (a : Fin n) : ℝ :=
  ∑ b, (g x)⁻¹ a b * ξ x b

/-! ## Part I: the Killing identity -/

/-- **Ricci identity** for a smooth covector field:
`∇_a∇_b ξ_c − ∇_b∇_a ξ_c = −R^d_{cab} ξ_d`. -/
theorem killing_ricci_identity {n : ℕ} {g : MetricFn n} {U : Set (Fin n → ℝ)}
    (hg : Lightlike.IsCoordMetric g U) {ξ : (Fin n → ℝ) → Fin n → ℝ}
    (hSmooth : ∀ b, ContDiffOn ℝ ∞ (fun y => ξ y b) U) {x : Fin n → ℝ} (hx : x ∈ U)
    (a b c : Fin n) :
    killingCovDerivTwo g ξ x a b c - killingCovDerivTwo g ξ x b a c =
      -∑ d, riemann g x d c a b * ξ x d := by
  sorry

/-- **Killing identity** `∇_a∇_b ξ_c = R^d_{abc} ξ_d` for a smooth Killing covector field. -/
theorem killing_identity {n : ℕ} {g : MetricFn n} {U : Set (Fin n → ℝ)}
    (hg : Lightlike.IsCoordMetric g U) {ξ : (Fin n → ℝ) → Fin n → ℝ}
    (hSmooth : ∀ b, ContDiffOn ℝ ∞ (fun y => ξ y b) U) (hKilling : IsKillingCovectorOn g ξ U)
    {x : Fin n → ℝ} (hx : x ∈ U) (a b c : Fin n) :
    killingCovDerivTwo g ξ x a b c = ∑ d, riemann g x d a b c * ξ x d := by
  sorry

/-- **Contracted Killing identity** `g^{ab} ∇_a∇_b ξ_c = −R_{cd} ξ^d`. -/
theorem killing_wave_equation {n : ℕ} {g : MetricFn n} {U : Set (Fin n → ℝ)}
    (hg : Lightlike.IsCoordMetric g U) {ξ : (Fin n → ℝ) → Fin n → ℝ}
    (hSmooth : ∀ b, ContDiffOn ℝ ∞ (fun y => ξ y b) U) (hKilling : IsKillingCovectorOn g ξ U)
    {x : Fin n → ℝ} (hx : x ∈ U) (c : Fin n) :
    ∑ a, ∑ b, (g x)⁻¹ a b * killingCovDerivTwo g ξ x a b c =
      -∑ d, ricci g x c d * killingRaise g ξ x d := by
  sorry

/-! ## Part II: the Komar integral on coordinate spheres -/

/-- `∇^a ξ^b = g^{ac} g^{bd} ∇_c ξ_d`. -/
def killingCovDerivRaised {n : ℕ} (g : MetricFn n) (ξ : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) (a b : Fin n) : ℝ :=
  ∑ c, ∑ d, (g x)⁻¹ a c * (g x)⁻¹ b d * killingCovDeriv g ξ x c d

/-- The `θφ` component of `⋆dξ`: `ε_{θφcd} ∇^c ξ^d = √|det g| (∇^t ξ^r − ∇^r ξ^t)`, with
`ε_{trθφ} = +√|det g|`. -/
def komarTwoForm (g : MetricFn 4) (ξ : (Fin 4 → ℝ) → Fin 4 → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  √|(g y).det| * (killingCovDerivRaised g ξ y 0 1 - killingCovDerivRaised g ξ y 1 0)

/-- **Komar integral** `−(1/8π) ∮ ⋆dξ` over the coordinate sphere `t = t₀`, `r = r₀`,
parametrized by `(θ, φ) ∈ [0, π] × [0, 2π]`. -/
def komarIntegral (g : MetricFn 4) (ξ : (Fin 4 → ℝ) → Fin 4 → ℝ) (t₀ r₀ : ℝ) : ℝ :=
  -(1 / (8 * π)) * ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), komarTwoForm g ξ ![t₀, r₀, θ, φ]

/-- The time-translation field `ξ = ∂_t` (components `ξ^a`). -/
def staticTimeVector : Fin 4 → ℝ := Pi.single 0 1

/-- Its lowered form `ξ_a = g_{ab} (∂_t)^b = g_{a0}`. -/
def staticTimeCovector (g : MetricFn 4) (y : Fin 4 → ℝ) (a : Fin 4) : ℝ := g y a 0

/-- Future unit normal to `t = const`: `n^a = −g^{a0}/√(−g^{00})`. -/
def komarSliceNormal (g : MetricFn 4) (y : Fin 4 → ℝ) (a : Fin 4) : ℝ :=
  -(g y)⁻¹ a 0 / √(-(g y)⁻¹ 0 0)

/-- Induced volume density `√det h` of `t = const`, `h` the spatial block of `g`. -/
def komarSliceVolume (g : MetricFn 4) (y : Fin 4 → ℝ) : ℝ :=
  √((g y).submatrix Fin.succ Fin.succ).det

/-- Komar volume density `(1/4π) R_{ab} n^a ξ^b √h`. -/
def komarRicciDensity (g : MetricFn 4) (ξ : Fin 4 → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  (1 / (4 * π)) * (∑ a, ∑ b, ricci g y a b * komarSliceNormal g y a * ξ b) * komarSliceVolume g y

/-- Trace-reversed stress tensor `T_{ab} − ½ T g_{ab}`, `T = g^{cd} T_{cd}`. -/
def komarTraceReversed (g : MetricFn 4) (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (y : Fin 4 → ℝ)
    (a b : Fin 4) : ℝ :=
  T y a b - (1 / 2) * (∑ c, ∑ d, (g y)⁻¹ c d * T y c d) * g y a b

/-- Matter density `2(T_{ab} − ½ T g_{ab}) n^a ξ^b √h`. -/
def komarMatterDensity (g : MetricFn 4) (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (ξ : Fin 4 → ℝ)
    (y : Fin 4 → ℝ) : ℝ :=
  (∑ a, ∑ b, 2 * komarTraceReversed g T y a b * komarSliceNormal g y a * ξ b) *
    komarSliceVolume g y

/-- Integral of a density over the shell `t = t₀`, `r₁ ≤ r ≤ r₂` in coordinates `(r, θ, φ)`. -/
def komarVolumeIntegral (ρ : (Fin 4 → ℝ) → ℝ) (t₀ r₁ r₂ : ℝ) : ℝ :=
  ∫ r in r₁..r₂, ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ρ ![t₀, r, θ, φ]

/-- **`∂_t` is Killing** for every static spherically symmetric metric (on GRLab's `ssGood`). -/
theorem ss_time_isKilling (f f₁ : ℝ → ℝ) :
    IsKillingCovectorOn (ssMetric f) (staticTimeCovector (ssMetric f)) (ssGood f f₁) := by
  sorry

/-- **Komar integral of a static spherically symmetric metric**: `r² f′(r)/2`. -/
theorem ss_komarIntegral {f f₁ : ℝ → ℝ} (t₀ : ℝ) {r₀ : ℝ} (hr : 0 < r₀) (hf : f r₀ ≠ 0)
    (hd : HasDerivAt f (f₁ r₀) r₀) :
    komarIntegral (ssMetric f) (staticTimeCovector (ssMetric f)) t₀ r₀ = r₀ ^ 2 * f₁ r₀ / 2 := by
  sorry

/-- **Gauss law for the Komar integral**: between two coordinate spheres the Komar integral
changes by the volume integral of `(1/4π) R_{ab} n^a ξ^b`. -/
theorem ss_komar_gauss {f f₁ f₂ : ℝ → ℝ} (t₀ : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (hStatic : ∀ s ∈ Set.Icc r₁ r₂, 0 < f s)
    (hD : ∀ s ∈ Set.Icc r₁ r₂, ∀ᶠ u in 𝓝 s, HasDerivAt f (f₁ u) u)
    (hD2 : ∀ s ∈ Set.Icc r₁ r₂, HasDerivAt f₁ (f₂ s) s)
    (hCont : ContinuousOn f₂ (Set.Icc r₁ r₂)) :
    komarIntegral (ssMetric f) (staticTimeCovector (ssMetric f)) t₀ r₂ -
        komarIntegral (ssMetric f) (staticTimeCovector (ssMetric f)) t₀ r₁ =
      komarVolumeIntegral (komarRicciDensity (ssMetric f) staticTimeVector) t₀ r₁ r₂ := by
  sorry

/-- **Surface independence in vacuum**: if the metric is Ricci-flat on the shell, the Komar
integrals over the inner and outer spheres agree. -/
theorem ss_komar_vacuum {f f₁ f₂ : ℝ → ℝ} (t₀ : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (hStatic : ∀ s ∈ Set.Icc r₁ r₂, 0 < f s)
    (hD : ∀ s ∈ Set.Icc r₁ r₂, ∀ᶠ u in 𝓝 s, HasDerivAt f (f₁ u) u)
    (hD2 : ∀ s ∈ Set.Icc r₁ r₂, HasDerivAt f₁ (f₂ s) s)
    (hCont : ContinuousOn f₂ (Set.Icc r₁ r₂))
    (hVacuum : ∀ y : Fin 4 → ℝ, y 1 ∈ Set.Icc r₁ r₂ → sin (y 2) ≠ 0 →
      RicciFlatAt (ssMetric f) y) :
    komarIntegral (ssMetric f) (staticTimeCovector (ssMetric f)) t₀ r₁ =
      komarIntegral (ssMetric f) (staticTimeCovector (ssMetric f)) t₀ r₂ := by
  sorry

/-- **Matter form**: with Einstein's equations `G_{ab} = 8π T_{ab}` on the shell, the Komar
integral changes by the volume integral of `2(T_{ab} − ½ T g_{ab}) n^a ξ^b`. -/
theorem ss_komar_matter {f f₁ f₂ : ℝ → ℝ} (t₀ : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (hStatic : ∀ s ∈ Set.Icc r₁ r₂, 0 < f s)
    (hD : ∀ s ∈ Set.Icc r₁ r₂, ∀ᶠ u in 𝓝 s, HasDerivAt f (f₁ u) u)
    (hD2 : ∀ s ∈ Set.Icc r₁ r₂, HasDerivAt f₁ (f₂ s) s)
    (hCont : ContinuousOn f₂ (Set.Icc r₁ r₂)) (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (hEinstein : ∀ y : Fin 4 → ℝ, y 1 ∈ Set.Icc r₁ r₂ → sin (y 2) ≠ 0 →
      ∀ a b, einstein (ssMetric f) y a b = 8 * π * T y a b) :
    komarIntegral (ssMetric f) (staticTimeCovector (ssMetric f)) t₀ r₂ -
        komarIntegral (ssMetric f) (staticTimeCovector (ssMetric f)) t₀ r₁ =
      komarVolumeIntegral (komarMatterDensity (ssMetric f) T staticTimeVector) t₀ r₁ r₂ := by
  sorry

/-- **Komar mass of Schwarzschild** equals `M` on every coordinate sphere `r > 0`, `r ≠ 2M`. -/
theorem schwarzschild_komarMass (M t₀ : ℝ) {r₀ : ℝ} (hr : 0 < r₀) (hHorizon : r₀ ≠ 2 * M) :
    komarIntegral (Lightlike.schMetric M) (staticTimeCovector (Lightlike.schMetric M)) t₀ r₀ = M := by
  sorry

end Coelestis.GeneralRelativity
