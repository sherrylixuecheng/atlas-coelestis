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


/-! ## Bridge between GRLab's and Lightlike's chart calculus -/

section Bridge

variable {n : ℕ} {g : MetricFn n} {U : Set (Fin n → ℝ)}

private lemma komar_pderiv_eq_pd {F : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hF : DifferentiableAt ℝ F x)
    (b : Fin n) : pderiv b F x = Lightlike.pd b F x :=
  pderiv_eq_fderiv hF

private lemma komar_pderiv_congr {F G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (h : F =ᶠ[𝓝 x] G)
    (b : Fin n) : pderiv b F x = pderiv b G x := by
  apply pderiv_congr
  have hc : Tendsto (fun t => coordLine x b t) (𝓝 (x b)) (𝓝 x) := by
    have := (hasDerivAt_coordLine x b).continuousAt
    simpa [ContinuousAt, coordLine_self] using this
  exact hc.eventually h

lemma komar_pderiv_neg (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (b : Fin n) :
    pderiv b (fun y => -F y) x = -pderiv b F x := by
  unfold pderiv
  exact deriv.neg

lemma komar_christoffel_eq (hg : Lightlike.IsCoordMetric g U) {y : Fin n → ℝ} (hy : y ∈ U)
    (a b c : Fin n) : christoffel g y a b c = Lightlike.christoffel g a b c y := by
  have hp : ∀ k i j, pderiv k (fun z => g z i j) y = Lightlike.pd k (fun z => g z i j) y :=
    fun k i j => komar_pderiv_eq_pd
      (Lightlike.differentiableAt_of_contDiffOn (hg.smooth i j) hg.isOpen hy) k
  simp only [christoffel, Lightlike.christoffel, hp]

private lemma komar_christoffel_eventually (hg : Lightlike.IsCoordMetric g U) {x : Fin n → ℝ}
    (hx : x ∈ U) (a b c : Fin n) :
    (fun y => christoffel g y a b c) =ᶠ[𝓝 x] Lightlike.christoffel g a b c :=
  eventually_of_mem (hg.isOpen.mem_nhds hx) fun _ hy => komar_christoffel_eq hg hy a b c

lemma komar_riemann_eq (hg : Lightlike.IsCoordMetric g U) {x : Fin n → ℝ} (hx : x ∈ U)
    (a b c d : Fin n) : riemann g x a b c d = Lightlike.riemann g a b c d x := by
  have hp : ∀ m i j k, pderiv m (fun y => christoffel g y i j k) x =
      Lightlike.pd m (Lightlike.christoffel g i j k) x := by
    intro m i j k
    rw [komar_pderiv_congr (komar_christoffel_eventually hg hx i j k)]
    exact komar_pderiv_eq_pd (Lightlike.differentiableAt_of_contDiffOn
      (hg.contDiffOn_christoffel i j k) hg.isOpen hx) m
  simp only [riemann, Lightlike.riemann, hp, komar_christoffel_eq hg hx]

lemma komar_ricci_eq (hg : Lightlike.IsCoordMetric g U) {x : Fin n → ℝ} (hx : x ∈ U)
    (b d : Fin n) : ricci g x b d = Lightlike.ricci g b d x := by
  simp only [ricci, Lightlike.ricci, komar_riemann_eq hg hx]

/-- The covariant derivative in Lightlike's calculus. -/
private def komarLK (g : MetricFn n) (ξ : (Fin n → ℝ) → Fin n → ℝ) (b c : Fin n) (y : Fin n → ℝ) : ℝ :=
  Lightlike.pd b (fun z => ξ z c) y - ∑ e, Lightlike.christoffel g e b c y * ξ y e

lemma komar_covDeriv_eq (hg : Lightlike.IsCoordMetric g U) {ξ : (Fin n → ℝ) → Fin n → ℝ}
    (hSmooth : ∀ b, ContDiffOn ℝ ∞ (fun y => ξ y b) U) {y : Fin n → ℝ} (hy : y ∈ U)
    (b c : Fin n) : killingCovDeriv g ξ y b c = komarLK g ξ b c y := by
  simp only [killingCovDeriv, komarLK, komar_christoffel_eq hg hy,
    komar_pderiv_eq_pd (Lightlike.differentiableAt_of_contDiffOn (hSmooth c) hg.isOpen hy)]

private lemma komar_contDiffOn_LK (hg : Lightlike.IsCoordMetric g U) {ξ : (Fin n → ℝ) → Fin n → ℝ}
    (hSmooth : ∀ b, ContDiffOn ℝ ∞ (fun y => ξ y b) U) (b c : Fin n) :
    ContDiffOn ℝ ∞ (komarLK g ξ b c) U := by
  unfold komarLK
  exact (Lightlike.contDiffOn_pd (hSmooth c) hg.isOpen b).sub
    (ContDiffOn.sum fun e _ => (hg.contDiffOn_christoffel e b c).mul (hSmooth e))

/-- `∂_a (∇_b ξ_c)` expanded by the product rule. -/
private lemma komar_pd_LK (hg : Lightlike.IsCoordMetric g U) {ξ : (Fin n → ℝ) → Fin n → ℝ}
    (hSmooth : ∀ b, ContDiffOn ℝ ∞ (fun y => ξ y b) U) {x : Fin n → ℝ} (hx : x ∈ U)
    (a b c : Fin n) :
    pderiv a (fun y => killingCovDeriv g ξ y b c) x =
      Lightlike.pd a (Lightlike.pd b (fun z => ξ z c)) x -
        ∑ e, (Lightlike.pd a (Lightlike.christoffel g e b c) x * ξ x e +
          Lightlike.christoffel g e b c x * Lightlike.pd a (fun z => ξ z e) x) := by
  have hev : (fun y => killingCovDeriv g ξ y b c) =ᶠ[𝓝 x] komarLK g ξ b c :=
    eventually_of_mem (hg.isOpen.mem_nhds hx) fun _ hy => komar_covDeriv_eq hg hSmooth hy b c
  have hdξ : ∀ e, DifferentiableAt ℝ (fun z => ξ z e) x := fun e =>
    Lightlike.differentiableAt_of_contDiffOn (hSmooth e) hg.isOpen hx
  have hdΓ : ∀ e i j, DifferentiableAt ℝ (Lightlike.christoffel g e i j) x := fun e i j =>
    Lightlike.differentiableAt_of_contDiffOn (hg.contDiffOn_christoffel e i j) hg.isOpen hx
  have hdpd : DifferentiableAt ℝ (Lightlike.pd b (fun z => ξ z c)) x :=
    Lightlike.differentiableAt_of_contDiffOn
      (Lightlike.contDiffOn_pd (hSmooth c) hg.isOpen b) hg.isOpen hx
  rw [komar_pderiv_congr hev, komar_pderiv_eq_pd (Lightlike.differentiableAt_of_contDiffOn
    (komar_contDiffOn_LK hg hSmooth b c) hg.isOpen hx)]
  unfold komarLK
  have hdsum : DifferentiableAt ℝ
      (fun y => ∑ e, Lightlike.christoffel g e b c y * ξ y e) x := by
    have := DifferentiableAt.fun_sum (u := Finset.univ)
      (A := fun e y => Lightlike.christoffel g e b c y * ξ y e)
      (fun e _ => (hdΓ e b c).mul (hdξ e))
    simpa using this
  rw [Lightlike.pd_sub (f₁ := Lightlike.pd b (fun z => ξ z c))
      (f₂ := fun y => ∑ e, Lightlike.christoffel g e b c y * ξ y e) hdpd hdsum,
    Lightlike.pd_sum _ (f := fun e y => Lightlike.christoffel g e b c y * ξ y e)
      (fun e _ => (hdΓ e b c).mul (hdξ e))]
  congr 1
  exact Finset.sum_congr rfl fun e _ => Lightlike.pd_mul (hdΓ e b c) (hdξ e) a

end Bridge

/-! ## Part I: the Killing identity -/

/-- **Ricci identity** for a smooth covector field:
`∇_a∇_b ξ_c − ∇_b∇_a ξ_c = −R^d_{cab} ξ_d`. -/
theorem killing_ricci_identity {n : ℕ} {g : MetricFn n} {U : Set (Fin n → ℝ)}
    (hg : Lightlike.IsCoordMetric g U) {ξ : (Fin n → ℝ) → Fin n → ℝ}
    (hSmooth : ∀ b, ContDiffOn ℝ ∞ (fun y => ξ y b) U) {x : Fin n → ℝ} (hx : x ∈ U)
    (a b c : Fin n) :
    killingCovDerivTwo g ξ x a b c - killingCovDerivTwo g ξ x b a c =
      -∑ d, riemann g x d c a b * ξ x d := by
  have hS : ∀ a b c, killingCovDerivTwo g ξ x a b c =
      Lightlike.pd a (Lightlike.pd b (fun z => ξ z c)) x
      - ∑ e, (Lightlike.pd a (Lightlike.christoffel g e b c) x * ξ x e +
          Lightlike.christoffel g e b c x * Lightlike.pd a (fun z => ξ z e) x)
      - ∑ e, Lightlike.christoffel g e a b x * komarLK g ξ e c x
      - ∑ e, Lightlike.christoffel g e a c x * komarLK g ξ b e x := by
    intro a b c
    simp only [killingCovDerivTwo, komar_pd_LK hg hSmooth hx, komar_christoffel_eq hg hx,
      komar_covDeriv_eq hg hSmooth hx]
  have hsymΓ : ∀ e i j, Lightlike.christoffel g e i j x = Lightlike.christoffel g e j i x :=
    fun e i j => (hg.eventuallyEq_christoffel_symm hx e i j).eq_of_nhds
  have hba : ∀ e, Lightlike.christoffel g e b a x = Lightlike.christoffel g e a b x :=
    fun e => hsymΓ e b a
  have hcomm := Lightlike.pd_pd_comm (hSmooth c) hg.isOpen hx a b
  rw [hS, hS]
  simp only [komar_riemann_eq hg hx, Lightlike.riemann, komarLK, hba]
  have h1 : ∑ e, Lightlike.christoffel g e b c x *
      ∑ f, Lightlike.christoffel g f a e x * ξ x f =
      ∑ d, ∑ e, Lightlike.christoffel g d a e x * Lightlike.christoffel g e b c x * ξ x d := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ e, Lightlike.christoffel g e a c x *
      ∑ f, Lightlike.christoffel g f b e x * ξ x f =
      ∑ d, ∑ e, Lightlike.christoffel g d b e x * Lightlike.christoffel g e a c x * ξ x d := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hR : ∑ d, (Lightlike.pd a (Lightlike.christoffel g d b c) x -
      Lightlike.pd b (Lightlike.christoffel g d a c) x +
      ∑ l, (Lightlike.christoffel g d a l x * Lightlike.christoffel g l b c x -
        Lightlike.christoffel g d b l x * Lightlike.christoffel g l a c x)) * ξ x d =
      ∑ d, Lightlike.pd a (Lightlike.christoffel g d b c) x * ξ x d -
      ∑ d, Lightlike.pd b (Lightlike.christoffel g d a c) x * ξ x d +
      ∑ d, ∑ e, Lightlike.christoffel g d a e x * Lightlike.christoffel g e b c x * ξ x d -
      ∑ d, ∑ e, Lightlike.christoffel g d b e x * Lightlike.christoffel g e a c x * ξ x d := by
    simp only [add_mul, sub_mul, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hR]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2]
  linarith

/-- **Killing identity** `∇_a∇_b ξ_c = R^d_{abc} ξ_d` for a smooth Killing covector field. -/
theorem killing_identity {n : ℕ} {g : MetricFn n} {U : Set (Fin n → ℝ)}
    (hg : Lightlike.IsCoordMetric g U) {ξ : (Fin n → ℝ) → Fin n → ℝ}
    (hSmooth : ∀ b, ContDiffOn ℝ ∞ (fun y => ξ y b) U) (hKilling : IsKillingCovectorOn g ξ U)
    {x : Fin n → ℝ} (hx : x ∈ U) (a b c : Fin n) :
    killingCovDerivTwo g ξ x a b c = ∑ d, riemann g x d a b c * ξ x d := by
  -- Killing's equation propagates to the second derivative: `S_{abc} = −S_{acb}`
  have hanti : ∀ a b c, killingCovDerivTwo g ξ x a b c = -killingCovDerivTwo g ξ x a c b := by
    intro a b c
    have hK : ∀ y ∈ U, ∀ i j, killingCovDeriv g ξ y i j = -killingCovDeriv g ξ y j i :=
      fun y hy i j => by linarith [hKilling y hy i j]
    have hev : (fun y => killingCovDeriv g ξ y b c) =ᶠ[𝓝 x]
        fun y => -killingCovDeriv g ξ y c b :=
      eventually_of_mem (hg.isOpen.mem_nhds hx) fun y hy => hK y hy b c
    have hp : pderiv a (fun y => killingCovDeriv g ξ y b c) x =
        -pderiv a (fun y => killingCovDeriv g ξ y c b) x := by
      rw [komar_pderiv_congr hev, komar_pderiv_neg]
    have h1 : ∑ e, christoffel g x e a b * killingCovDeriv g ξ x e c =
        -∑ e, christoffel g x e a b * killingCovDeriv g ξ x c e := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ => by rw [hK x hx e c]; ring
    have h2 : ∑ e, christoffel g x e a c * killingCovDeriv g ξ x b e =
        -∑ e, christoffel g x e a c * killingCovDeriv g ξ x e b := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ => by rw [hK x hx b e]; ring
    simp only [killingCovDerivTwo, hp, h1, h2]
    ring
  have r1 := killing_ricci_identity hg hSmooth hx a b c
  have r2 := killing_ricci_identity hg hSmooth hx b c a
  have r3 := killing_ricci_identity hg hSmooth hx c a b
  have hB : ∑ d, riemann g x d a b c * ξ x d + ∑ d, riemann g x d b c a * ξ x d +
      ∑ d, riemann g x d c a b * ξ x d = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun d _ => ?_
    simp only [komar_riemann_eq hg hx]
    have := hg.bianchi_first hx d a b c
    linear_combination ξ x d * this
  have a1 := hanti b a c
  have a2 := hanti c b a
  have a3 := hanti a c b
  linarith

/-- **Contracted Killing identity** `g^{ab} ∇_a∇_b ξ_c = −R_{cd} ξ^d`. -/
theorem killing_wave_equation {n : ℕ} {g : MetricFn n} {U : Set (Fin n → ℝ)}
    (hg : Lightlike.IsCoordMetric g U) {ξ : (Fin n → ℝ) → Fin n → ℝ}
    (hSmooth : ∀ b, ContDiffOn ℝ ∞ (fun y => ξ y b) U) (hKilling : IsKillingCovectorOn g ξ U)
    {x : Fin n → ℝ} (hx : x ∈ U) (c : Fin n) :
    ∑ a, ∑ b, (g x)⁻¹ a b * killingCovDerivTwo g ξ x a b c =
      -∑ d, ricci g x c d * killingRaise g ξ x d := by
  have hU : IsUnit (g x).det := hg.isUnit_det x hx
  have hsym : ∀ i j, g x i j = g x j i := fun i j => by
    have := congrFun (congrFun (hg.symm x hx) j) i
    simpa using this
  have hinvmul : ∀ a l, ∑ b, (g x)⁻¹ a b * g x b l = if a = l then 1 else 0 := by
    intro a l; rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hU, Matrix.one_apply]
  have hmulinv : ∀ l f, ∑ e, g x l e * (g x)⁻¹ e f = if l = f then 1 else 0 := by
    intro l f; rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hU, Matrix.one_apply]
  have hξ : ∀ l, ξ x l = ∑ e, g x l e * killingRaise g ξ x e := by
    intro l
    simp only [killingRaise, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hmulinv]
    simp
  have step1 : ∀ a b, ∑ d, Lightlike.riemann g d a b c x * ξ x d =
      ∑ e, Lightlike.riemannLower g e a b c x * killingRaise g ξ x e := by
    intro a b
    conv_lhs => simp only [hξ]
    simp only [Lightlike.riemannLower, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hsym d e]; ring
  have step2 : ∀ e, ∑ a, ∑ b, (g x)⁻¹ a b * Lightlike.riemannLower g e a b c x =
      -Lightlike.ricci g c e x := by
    intro e
    have hp : ∀ a b, Lightlike.riemannLower g e a b c x = Lightlike.riemannLower g b c e a x :=
      fun a b => hg.riemannLower_pair_symm hx e a b c
    simp only [hp]
    simp only [Lightlike.riemannLower, Finset.mul_sum]
    have h : ∀ a, ∑ b, ∑ l, (g x)⁻¹ a b * (g x b l * Lightlike.riemann g l c e a x) =
        Lightlike.riemann g a c e a x := by
      intro a
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, hinvmul]
      simp
    simp only [h, Lightlike.ricci, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [Lightlike.riemann_antisymm_last]
  simp only [killing_identity hg hSmooth hKilling hx, komar_riemann_eq hg hx, step1,
    komar_ricci_eq hg hx]
  have hR : ∀ d, -Lightlike.ricci g c d x * killingRaise g ξ x d =
      (∑ a, ∑ b, (g x)⁻¹ a b * Lightlike.riemannLower g d a b c x) * killingRaise g ξ x d := by
    intro d; rw [step2]
  have key : ∀ F : Fin n → Fin n → Fin n → ℝ,
      ∑ a, ∑ b, ∑ e, F a b e = ∑ e, ∑ a, ∑ b, F a b e := fun F => by
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
    exact Finset.sum_comm
  rw [← Finset.sum_neg_distrib]
  simp only [← neg_mul, hR, Finset.mul_sum, Finset.sum_mul]
  rw [key]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by ring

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


/-! ### Static spherical computations -/

section StaticSpherical

variable {f f₁ f₂ : ℝ → ℝ}

/-- `∇_a ξ_b` for `ξ_a = g_{a0}` in the static spherical chart: only `∇_t ξ_r = f′/2` and
`∇_r ξ_t = −f′/2` are nonzero. -/
lemma ss_covDeriv_time {y : Fin 4 → ℝ} (hy : y ∈ ssGood f f₁) (a b : Fin 4) :
    killingCovDeriv (ssMetric f) (staticTimeCovector (ssMetric f)) y a b =
      if a = 0 ∧ b = 1 then f₁ (y 1) / 2 else if a = 1 ∧ b = 0 then -(f₁ (y 1) / 2) else 0 := by
  obtain ⟨hr, hf, hs, hd⟩ := hy
  unfold killingCovDeriv staticTimeCovector
  rw [pderiv_ssMetric hd hf]
  simp only [Fin.sum_univ_four, christoffel_ss hd hf hr hs, ssMetric_apply]
  fin_cases a <;> fin_cases b <;>
    simp [ssDMetric, ssGamma] <;> field_simp
  ring

lemma ss_inv_time {y : Fin 4 → ℝ} (hf : f (y 1) ≠ 0) (hr : y 1 ≠ 0) (hs : sin (y 2) ≠ 0)
    (a b : Fin 4) :
    (ssMetric f y)⁻¹ a b = Matrix.diagonal
      ![-(f (y 1))⁻¹, f (y 1), ((y 1) ^ 2)⁻¹, ((y 1) ^ 2 * sin (y 2) ^ 2)⁻¹] a b := by
  rw [ssMetric_inv hf hr hs]

/-- The Komar two-form of `∂_t` on the static spherical chart: `−r² f′(r) |sin θ|`. -/
lemma ss_komarTwoForm {r : ℝ} (t θ φ : ℝ) (hr : 0 < r) (hf : f r ≠ 0)
    (hd : HasDerivAt f (f₁ r) r) :
    komarTwoForm (ssMetric f) (staticTimeCovector (ssMetric f)) ![t, r, θ, φ] =
      -(r ^ 2 * f₁ r) * |sin θ| := by
  have hdet : (ssMetric f ![t, r, θ, φ]).det = -(r ^ 4 * sin θ ^ 2) := by
    rw [ssMetric_det (by simpa using hf)]; simp
  have hsq : √|(ssMetric f ![t, r, θ, φ]).det| = r ^ 2 * |sin θ| := by
    rw [hdet, abs_neg, abs_of_nonneg (by positivity)]
    rw [show r ^ 4 * sin θ ^ 2 = (r ^ 2 * |sin θ|) ^ 2 by rw [mul_pow, sq_abs]; ring]
    exact Real.sqrt_sq (by positivity)
  unfold komarTwoForm
  rw [hsq]
  by_cases hs : sin θ = 0
  · simp [hs]
  have hy : ![t, r, θ, φ] ∈ ssGood f f₁ := ⟨by simpa using hr.ne', by simpa using hf,
    by simpa using hs, by simpa using hd⟩
  have hK := ss_covDeriv_time hy
  have hI := ss_inv_time (y := ![t, r, θ, φ]) (by simpa using hf) (by simpa using hr.ne')
    (by simpa using hs)
  simp only [killingCovDerivRaised, Fin.sum_univ_four, hK, hI]
  simp
  field_simp
  ring


lemma ss_sliceVolume {r : ℝ} (t θ φ : ℝ) (hf : 0 < f r) :
    komarSliceVolume (ssMetric f) ![t, r, θ, φ] = r ^ 2 * |sin θ| / √(f r) := by
  have hdet : ((ssMetric f ![t, r, θ, φ]).submatrix Fin.succ Fin.succ).det =
      (r ^ 2 * |sin θ|) ^ 2 / f r := by
    simp [Matrix.det_fin_three, ssMetric_apply, mul_pow, sq_abs]
    field_simp
  rw [komarSliceVolume, hdet, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]

/-- The Komar Ricci density of `∂_t`: `(1/4π)(r² f″/2 + r f′) |sin θ|`. -/
lemma ss_ricciDensity {r : ℝ} (t θ φ : ℝ) (hr : 0 < r) (hf : 0 < f r)
    (hD : ∀ᶠ u in 𝓝 r, HasDerivAt f (f₁ u) u) (hD2 : HasDerivAt f₁ (f₂ r) r) :
    komarRicciDensity (ssMetric f) staticTimeVector ![t, r, θ, φ] =
      (1 / (4 * π) * (r ^ 2 * f₂ r / 2 + r * f₁ r)) * |sin θ| := by
  unfold komarRicciDensity
  rw [ss_sliceVolume t θ φ hf]
  by_cases hs : sin θ = 0
  · simp [hs]
  have hd : HasDerivAt f (f₁ r) r := hD.self_of_nhds
  have hF : ∀ᶠ u in 𝓝 r, f u ≠ 0 := hd.continuousAt.eventually_ne hf.ne'
  have hR : ∀ᶠ u in 𝓝 r, u ≠ 0 := continuousAt_id.eventually_ne hr.ne'
  have hRic := ricci_ss (x := ![t, r, θ, φ]) (f₂ := f₂) (by simpa using hD) (by simpa using hF)
    (by simpa using hR) (by simpa using hD2) (by simpa using hs)
  have hI := ss_inv_time (f := f) (y := ![t, r, θ, φ]) (by simpa using hf.ne')
    (by simpa using hr.ne') (by simpa using hs)
  have hsq : √(f r) ≠ 0 := (Real.sqrt_pos.mpr hf).ne'
  simp only [Fin.sum_univ_four, hRic, komarSliceNormal, hI, staticTimeVector]
  simp [ssRicci, Real.sqrt_inv]
  field_simp

lemma komar_integral_abs_sin : ∫ θ in (0 : ℝ)..π, |sin θ| = 2 := by
  have h : ∫ θ in (0 : ℝ)..π, |sin θ| = ∫ θ in (0 : ℝ)..π, sin θ := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le pi_pos.le] at hθ
    exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  rw [h, integral_sin]; norm_num

/-- Angular integral of `C |sin θ|` over the sphere: `4π C`. -/
private lemma komar_sphere_integral (C : ℝ) :
    ∫ θ in (0 : ℝ)..π, ∫ _φ in (0 : ℝ)..(2 * π), C * |sin θ| = 4 * π * C := by
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [show (fun θ => 2 * π * (C * |sin θ|)) = fun θ => (2 * π * C) * |sin θ| by
    funext θ; ring]
  rw [intervalIntegral.integral_const_mul, komar_integral_abs_sin]; ring

end StaticSpherical


/-- **Trace-reversed Einstein equations** in four dimensions:
`G_{ab} = 8π T_{ab}` implies `R_{ab} = 8π (T_{ab} − ½ T g_{ab})`. -/
lemma komar_ricci_traceReversed {g : MetricFn 4} {T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}
    {y : Fin 4 → ℝ} (hg : IsSymmetricMetric g) (hU : IsUnit (g y).det)
    (hE : ∀ a b, einstein g y a b = 8 * π * T y a b) (a b : Fin 4) :
    ricci g y a b = 8 * π * komarTraceReversed g T y a b := by
  have htr := trace_einstein hg hU
  simp only [hE] at htr
  have htr' : ∑ c, ∑ d, (g y)⁻¹ c d * (8 * π * T y c d) =
      8 * π * ∑ c, ∑ d, (g y)⁻¹ c d * T y c d := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [htr'] at htr
  have hab := hE a b
  unfold einstein at hab
  unfold komarTraceReversed
  push_cast at htr
  linear_combination hab + (1 / 2) * g y a b * htr

/-- **`∂_t` is Killing** for every static spherically symmetric metric (on GRLab's `ssGood`). -/
theorem ss_time_isKilling (f f₁ : ℝ → ℝ) :
    IsKillingCovectorOn (ssMetric f) (staticTimeCovector (ssMetric f)) (ssGood f f₁) := by
  intro y hy a b
  rw [ss_covDeriv_time hy, ss_covDeriv_time hy]
  fin_cases a <;> fin_cases b <;> simp

/-- **Komar integral of a static spherically symmetric metric**: `r² f′(r)/2`. -/
theorem ss_komarIntegral {f f₁ : ℝ → ℝ} (t₀ : ℝ) {r₀ : ℝ} (hr : 0 < r₀) (hf : f r₀ ≠ 0)
    (hd : HasDerivAt f (f₁ r₀) r₀) :
    komarIntegral (ssMetric f) (staticTimeCovector (ssMetric f)) t₀ r₀ = r₀ ^ 2 * f₁ r₀ / 2 := by
  unfold komarIntegral
  simp_rw [ss_komarTwoForm (f₁ := f₁) t₀ _ _ hr hf hd]
  rw [komar_sphere_integral]
  field_simp
  ring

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
  have hInt : ∀ r ∈ Set.uIcc r₁ r₂, (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      komarRicciDensity (ssMetric f) staticTimeVector ![t₀, r, θ, φ]) =
        r ^ 2 * f₂ r / 2 + r * f₁ r := by
    intro r hr'
    rw [Set.uIcc_of_le hr] at hr'
    have hr0 : 0 < r := lt_of_lt_of_le hr₁ hr'.1
    simp_rw [ss_ricciDensity t₀ _ _ hr0 (hStatic r hr') (hD r hr') (hD2 r hr')]
    rw [komar_sphere_integral]
    field_simp
  unfold komarVolumeIntegral
  rw [intervalIntegral.integral_congr hInt]
  have hd : ∀ s ∈ Set.Icc r₁ r₂, HasDerivAt f (f₁ s) s := fun s hs => (hD s hs).self_of_nhds
  rw [ss_komarIntegral t₀ (hr₁.trans_le hr) (hStatic r₂ ⟨hr, le_rfl⟩).ne' (hd r₂ ⟨hr, le_rfl⟩),
    ss_komarIntegral t₀ hr₁ (hStatic r₁ ⟨le_rfl, hr⟩).ne' (hd r₁ ⟨le_rfl, hr⟩)]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => r ^ 2 * f₁ r / 2)
  · intro r hr'
    rw [Set.uIcc_of_le hr] at hr'
    have h := ((hasDerivAt_pow 2 r).mul (hD2 r hr')).div_const 2
    convert h using 1
    push_cast
    ring
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hr]
    have hc1 : ContinuousOn f₁ (Set.Icc r₁ r₂) :=
      fun s hs => (hD2 s hs).continuousAt.continuousWithinAt
    exact (((continuousOn_id.pow 2).mul hCont).div_const 2).add (continuousOn_id.mul hc1)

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
  have hzero : ∀ r ∈ Set.Icc r₁ r₂, r ^ 2 * f₂ r / 2 + r * f₁ r = 0 := by
    intro r hr'
    have hr0 : 0 < r := lt_of_lt_of_le hr₁ hr'.1
    have hd : HasDerivAt f (f₁ r) r := (hD r hr').self_of_nhds
    have hF : ∀ᶠ u in 𝓝 r, f u ≠ 0 := hd.continuousAt.eventually_ne (hStatic r hr').ne'
    have hR : ∀ᶠ u in 𝓝 r, u ≠ 0 := continuousAt_id.eventually_ne hr0.ne'
    have hRic := ricci_ss (x := ![t₀, r, π / 2, 0]) (f₂ := f₂) (by simpa using hD r hr')
      (by simpa using hF) (by simpa using hR) (by simpa using hD2 r hr') (by simp) 0 0
    have hV := hVacuum ![t₀, r, π / 2, 0] (by simpa using hr') (by simp) 0 0
    rw [hRic] at hV
    simp only [ssRicci] at hV
    simp at hV
    rcases hV with h | h
    · exact absurd h (hStatic r hr').ne'
    · field_simp at h
      linear_combination r * h / 2
  have hG := ss_komar_gauss t₀ hr₁ hr hStatic hD hD2 hCont
  have hVol : komarVolumeIntegral (komarRicciDensity (ssMetric f) staticTimeVector) t₀ r₁ r₂ =
      0 := by
    unfold komarVolumeIntegral
    rw [← intervalIntegral.integral_zero (a := r₁) (b := r₂) (μ := MeasureTheory.volume)]
    refine intervalIntegral.integral_congr fun r hr' => ?_
    rw [Set.uIcc_of_le hr] at hr'
    have hr0 : 0 < r := lt_of_lt_of_le hr₁ hr'.1
    simp_rw [ss_ricciDensity t₀ _ _ hr0 (hStatic r hr') (hD r hr') (hD2 r hr'), hzero r hr']
    simp
  linarith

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
  have hpt : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ φ : ℝ,
      komarMatterDensity (ssMetric f) T staticTimeVector ![t₀, r, θ, φ] =
        komarRicciDensity (ssMetric f) staticTimeVector ![t₀, r, θ, φ] := by
    intro r hr' θ φ
    have hr0 : 0 < r := lt_of_lt_of_le hr₁ hr'.1
    have hf := hStatic r hr'
    by_cases hs : sin θ = 0
    · simp only [komarMatterDensity, komarRicciDensity, ss_sliceVolume t₀ θ φ hf, hs]
      simp
    have hU := ssMetric_isUnit_det (f := f) (x := ![t₀, r, θ, φ]) (by simpa using hf.ne')
      (by simpa using hr0.ne') (by simpa using hs)
    have hRT := komar_ricci_traceReversed (ssMetric_isSymm f) hU
      (hEinstein ![t₀, r, θ, φ] (by simpa using hr') (by simpa using hs))
    simp only [komarMatterDensity, komarRicciDensity, hRT, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    field_simp
    ring
  rw [ss_komar_gauss t₀ hr₁ hr hStatic hD hD2 hCont]
  unfold komarVolumeIntegral
  refine intervalIntegral.integral_congr fun r hr' => ?_
  rw [Set.uIcc_of_le hr] at hr'
  simp only [hpt r hr']

/-- **Komar mass of Schwarzschild** equals `M` on every coordinate sphere `r > 0`, `r ≠ 2M`. -/
theorem schwarzschild_komarMass (M t₀ : ℝ) {r₀ : ℝ} (hr : 0 < r₀) (hHorizon : r₀ ≠ 2 * M) :
    komarIntegral (Lightlike.schMetric M) (staticTimeCovector (Lightlike.schMetric M)) t₀ r₀ = M := by
  have hm : Lightlike.schMetric M = ssMetric (fun r => 1 - 2 * M / r) := by
    funext y
    simp [ssMetric, Lightlike.schMetric, Lightlike.schD]
  have hf : 1 - 2 * M / r₀ ≠ 0 := by
    intro h
    field_simp at h
    exact hHorizon (by linarith)
  have hd : HasDerivAt (fun r => 1 - 2 * M / r) (2 * M / r₀ ^ 2) r₀ := by
    have h := (hasDerivAt_const r₀ (1 : ℝ)).sub
      ((hasDerivAt_const r₀ (2 * M)).div (hasDerivAt_id' r₀) hr.ne')
    convert h using 1
    field_simp
    ring
  rw [hm, ss_komarIntegral (f₁ := fun r => 2 * M / r ^ 2) t₀ hr hf hd]
  field_simp

end Coelestis.GeneralRelativity
