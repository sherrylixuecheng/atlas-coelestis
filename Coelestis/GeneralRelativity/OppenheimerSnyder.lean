import Lightlike.Cosmology.FLRW
import Lightlike.GR.Schwarzschild

/-!
# GR-26 · Oppenheimer–Snyder collapse of a homogeneous dust ball

**Theory.** A spherically symmetric, homogeneous ball of pressureless dust released from rest
collapses. Its interior is a piece of the closed (`k = +1`) Friedmann dust universe, whose scale
factor is the cycloid `a = (aₘ/2)(1 + cos η)`, `t = (aₘ/2)(η + sin η)`; outside the ball the
spacetime is Schwarzschild with mass `M`. The two are glued along the comoving boundary sphere by
the Israel–Darmois junction conditions (equal induced metrics and equal extrinsic curvatures). The
areal radius `R(τ)` of the surface obeys the equation of a radial timelike Schwarzschild geodesic
released from rest at `R₀`, `(dR/dτ)² = 2M/R − 2M/R₀`, passes `R = 2M` and reaches `R = 0` at
the finite proper time `τ_c = (π/2)√(R₀³/2M)`.

**Units and conventions.** `G = c = 1`, signature `(−, +, +, +)`, `Λ = 0`, Lightlike's
coordinate curvature conventions (`christoffel`, `einsteinTensor`).

**Setting.**
* *Interior.* Lightlike's FLRW chart `flrwMetric a 1`: `−dt² + a(t)² |dx|² / (1 + |x|²/4)²`
  (isotropic coordinates on the unit 3-sphere minus a point) with the dust fluid
  `perfectFluid ρ 0` at rest. For `aₘ > 0` the development angle `osEta aₘ t` is the inverse of
  `η ↦ (aₘ/2)(η + sin η)` (`Function.invFun` of the bijection `η ↦ η + sin η`), the scale factor is
  `osScale aₘ t = (aₘ/2)(1 + cos η(t))` and the density is `osDensity aₘ t = 3aₘ/(8π a³)`, on the
  cosmic-time interval `osInterval aₘ = (−π aₘ/2, π aₘ/2)`. Time `t = 0` is the moment of rest
  (maximal expansion); `t < 0` is the time-reversed expanding branch of the same cycloid arch.
* *Boundary.* The comoving sphere `|x| = r_c` with `0 < r_c < 2` (polar angle `χ₀ < π/2` of the
  3-sphere, `r_c = 2 tan(χ₀/2)`), so `sin χ₀ = r_c/(1 + r_c²/4)` (`osSinChi`) and
  `cos χ₀ = (1 − r_c²/4)/(1 + r_c²/4)` (`osCosChi`). Its areal radius is
  `R(τ) = a(τ) sin χ₀` (`osRadius`); dust worldlines are comoving, so the boundary proper time is
  the cosmic time `τ = t`. The exterior mass is `M = (aₘ/2) sin³χ₀` (`osMass`), and
  `R₀ = R(0) = aₘ sin χ₀`.
* *Exterior.* Lightlike's Schwarzschild chart `schMetric M` in `(t, r, θ, φ)` (the GR-07 metric).
  The boundary is the curve `(T(τ), R(τ), π/2, 0)` (`osExteriorCurve`) on an open set `J` of
  proper times inside `osInterval aₘ` where `R ≠ 2M`. The Schwarzschild time `T` is **assumed** to
  satisfy `dT/dτ = E/(1 − 2M/R)` with energy `E = cos χ₀` on `J` (the tests construct such a `T`
  by integration on `(0, τ_H)`); Schwarzschild coordinates do not cover `R = 2M`.
* *Junction data.* `inducedMetric` is `h_ab = g_μν e_a^μ e_b^ν` and `secondForm` is
  `K_ab = −n_μ (∂_a∂_b X^μ + Γ^μ_νρ e_a^ν e_b^ρ)` (that is `e_a^μ e_b^ν ∇_μ n_ν`) for an embedding
  `X` of the boundary with tangent frame `e_a = ∂_a X` and unit normal covector `n`. They are
  evaluated in the frame `(∂_τ, ∂_θ, ∂_φ)` at the single boundary point `θ = π/2, φ = 0`. The
  interior embedding `(τ, θ, φ) ↦ (τ, r_c sin θ cos φ, r_c sin θ sin φ, r_c cos θ)` enters only
  through its first and second derivatives at that point, written out by hand (`osInFrame`,
  `osInAcc`, normal `osInNormal = (0, a/(1 + r_c²/4), 0, 0)`); the exterior embedding
  `(τ, θ, φ) ↦ (T, R, θ, φ)` enters through `(T′, R′)`, `(T″, R″)` (`osExFrame`, `osExAcc`) and
  normal `(−R′, T′, 0, 0)` (`osExNormal`). Christoffel symbols on both sides are Lightlike's
  `christoffel` of the two chart metrics (via its proved closed forms `christoffel_flrw` and
  `christoffel_sch`).

**Results.**
* `os_cycloid` (GR-26.1): `η(t)` inverts the cycloid time, so
  `(t, a) = ((aₘ/2)(η + sin η), (aₘ/2)(1 + cos η))` for every `η`.
* `os_friedmann` (GR-26.2): on `osInterval aₘ` the scale factor and density satisfy Friedmann's
  first and second equations with `k = 1`, `Λ = 0`, `p = 0`.
* `os_interior_einstein` (GR-26.3): hence (Lightlike's `flrw_einstein_iff_friedmann`, with the
  scale factor proved `C^∞` by the inverse function theorem) the interior metric and dust solve
  `G_μν = 8π T_μν` on the whole FLRW chart over `osInterval aₘ`.
* `os_initial_rest` (GR-26.4): `a(0) = aₘ`, `a′(0) = 0` and `a ≤ aₘ`: the ball starts from rest.
* `os_sphere_areal` (GR-26.5): on the sphere `|x| = r_c` the spatial metric is `(R/r_c)²` times
  the Euclidean one. On the physical interval with positive `a` and `r_c`, this identifies `R`
  as the areal radius of the boundary. The metric components are proved directly.
* `os_mass` (GR-26.6): `M = (4π/3) ρ R³` at all times (Misner–Sharp mass of the ball),
  `0 < 2M < R₀`, and `E² = cos²χ₀ = 1 − 2M/R₀` with `E > 0`.
* `os_boundary_radial` (GR-26.7): `(dR/dτ)² = 2M/R − 2M/R₀` and `d²R/dτ² = −M/R²`.
* `os_exterior_geodesic` (GR-26.8): the exterior boundary curve has unit timelike velocity,
  `g(γ′, γ′) = −1`, and solves the Schwarzschild geodesic equation on `J`.
* `os_unit_normals` (GR-26.9): both normals are unit (`g^μν n_μ n_ν = 1`) and annihilate the
  frames.
* `os_first_junction` (GR-26.10): the induced metrics agree, both `diag(−1, R², R²)`.
* `os_second_junction` (GR-26.11): the extrinsic curvatures agree, both
  `diag(0, R cos χ₀, R cos χ₀)`.
* `os_mass_forced` (GR-26.12): conversely, for an exterior Schwarzschild mass `M′` and any time
  function `T`, unit normalization of the exterior velocity and equality of the `θθ` extrinsic
  curvature force `M′ = M` and `(1 − 2M′/R) dT/dτ = cos χ₀`.
* `os_collapse` (GR-26.13): `R(τ_c) = 0` at `τ_c = π aₘ/2` (`osCollapseTime`), `R > 0` on
  `[0, τ_c)`, `R` strictly decreasing on `[0, τ_c]`, and `τ_c = (π/2)√(R₀³/(2M))`. The queue
  formula is confirmed.
* `os_horizon_crossing` (GR-26.14): there is a `τ_H ∈ (0, τ_c)` with `R(τ_H) = 2M`, `R > 2M`
  before it and `R < 2M` after it (so it is unique).

**Proof sketch.** `η ↦ η + sin η` is strictly increasing (its derivative `1 + cos η` vanishes only
at isolated points) and surjective, hence an order isomorphism of `ℝ`; its inverse is continuous
and, where `1 + cos η ≠ 0`, smooth with derivative `1/(1 + cos η)` (Mathlib's
`OpenPartialHomeomorph.contDiffAt_symm_deriv`). Then `a′ = −sin η/(1 + cos η)` and
`a″ = −2/(aₘ(1 + cos η)²) = −aₘ/(2a²)`, and both Friedmann equations reduce to
`sin²η + cos²η = 1`. The boundary identities follow from `R = a sin χ₀`, `M = (aₘ/2) sin³χ₀`. The
geodesic equation and junction conditions are component computations with `christoffel_sch` and
`christoffel_flrw`; `K_ττ = 0` on the exterior is the geodesic equation, `K_θθ = T′(R − 2M) = ER`
outside and `a S r_c (1 − r_c² S/2) = R cos χ₀` inside (`S = 1/(1 + r_c²/4)`). The collapse time
and horizon crossing use monotonicity of `cos` on `[0, π]` and the intermediate value theorem.

**Not covered.** The junction conditions are checked at one boundary point in an explicit frame;
rotation invariance (spherical symmetry) of the configuration and the remaining boundary points are
not formalized, and the interior embedding's derivatives are entered by hand rather than computed.
The exterior is described only in Schwarzschild coordinates on proper-time sets avoiding `R = 2M`;
the continuation through the horizon (Eddington–Finkelstein or Kruskal coordinates), a global
time function `T`, event and apparent horizons, trapped surfaces, the curvature singularity at `R = 0`, the
external observer's infinite redshift and light-cone structure, and a distributional or
manifold-level statement of the glued spacetime are not covered. Birkhoff's theorem (that the
exterior must be Schwarzschild) is assumed, not proved. Only the homogeneous, pressureless,
non-rotating ball starting from rest is treated (no Lemaître–Tolman–Bondi, pressure or charge).

Catalogue id: GR-26.
-/

open Real Filter Topology Lightlike Lightlike.Cosmology
open scoped ContDiff

noncomputable section

namespace Coelestis.GeneralRelativity

/-- The cycloid phase `η ↦ η + sin η`. -/
def cycloidPhase (η : ℝ) : ℝ := η + sin η

/-- The development angle `η(t)` of the closed dust Friedmann model with maximal scale factor
`aₘ`: the inverse of `t = (aₘ/2)(η + sin η)`. -/
def osEta (am t : ℝ) : ℝ := Function.invFun cycloidPhase (2 * t / am)

/-- The scale factor `a(t) = (aₘ/2)(1 + cos η(t))`. -/
def osScale (am t : ℝ) : ℝ := am / 2 * (1 + cos (osEta am t))

/-- The dust density `ρ(t) = 3aₘ / (8π a(t)³)` (so `ρ a³` is constant). -/
def osDensity (am t : ℝ) : ℝ := 3 * am / (8 * π * osScale am t ^ 3)

/-- The open interval `(-π aₘ/2, π aₘ/2)` of cosmic time between the two singularities. -/
def osInterval (am : ℝ) : Set ℝ := Set.Ioo (-(π * am / 2)) (π * am / 2)

lemma cycloidPhase_hasDerivAt (η : ℝ) : HasDerivAt cycloidPhase (1 + cos η) η :=
  (hasDerivAt_id η).add (hasDerivAt_sin η)

lemma cycloidPhase_continuous : Continuous cycloidPhase := by
  unfold cycloidPhase; fun_prop

private lemma cycloidPhase_monotone : Monotone cycloidPhase := by
  refine monotone_of_deriv_nonneg (fun η => (cycloidPhase_hasDerivAt η).differentiableAt)
    (fun η => ?_)
  rw [(cycloidPhase_hasDerivAt η).deriv]; linarith [neg_one_le_cos η]

private lemma cycloidPhase_lt {x y : ℝ} (hlt : x < y) : cycloidPhase x < cycloidPhase y := by
  refine lt_of_le_of_ne (cycloidPhase_monotone hlt.le) fun hxy => ?_
  have hconst : ∀ z ∈ Set.Icc x y, cycloidPhase z = cycloidPhase x := fun z hz =>
    le_antisymm (by rw [hxy]; exact cycloidPhase_monotone hz.2) (cycloidPhase_monotone hz.1)
  have hid : ∀ z ∈ Set.Ioo x y, cycloidPhase z = z := by
    intro z hz
    have h2 : HasDerivAt cycloidPhase 0 z := by
      refine (hasDerivAt_const z (cycloidPhase x)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
      exact hconst w ⟨hw.1.le, hw.2.le⟩
    have hc : cos z = -1 := by have := (cycloidPhase_hasDerivAt z).unique h2; linarith
    have hs : sin z = 0 := by nlinarith [sin_sq_add_cos_sq z]
    simp [cycloidPhase, hs]
  have h1 := hid ((2 * x + y) / 3) ⟨by linarith, by linarith⟩
  have h2 := hid ((x + 2 * y) / 3) ⟨by linarith, by linarith⟩
  have e1 := hconst ((2 * x + y) / 3) ⟨by linarith, by linarith⟩
  have e2 := hconst ((x + 2 * y) / 3) ⟨by linarith, by linarith⟩
  linarith

lemma cycloidPhase_strictMono : StrictMono cycloidPhase := fun _ _ h => cycloidPhase_lt h

lemma cycloidPhase_surjective : Function.Surjective cycloidPhase := by
  intro y
  have h1 : cycloidPhase (y - 1) ≤ y := by unfold cycloidPhase; linarith [sin_le_one (y - 1)]
  have h2 : y ≤ cycloidPhase (y + 1) := by unfold cycloidPhase; linarith [neg_one_le_sin (y + 1)]
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc (by linarith : y - 1 ≤ y + 1)
    cycloidPhase_continuous.continuousOn ⟨h1, h2⟩
  exact ⟨c, hc⟩

/-- `η ↦ η + sin η` as an order isomorphism of `ℝ`. -/
private def cycloidIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective cycloidPhase cycloidPhase_strictMono cycloidPhase_surjective

private lemma cycloidIso_apply (η : ℝ) : cycloidIso η = cycloidPhase η := rfl

private lemma invFun_cycloidPhase (y : ℝ) : Function.invFun cycloidPhase y = cycloidIso.symm y := by
  apply cycloidPhase_strictMono.injective
  rw [Function.invFun_eq (cycloidPhase_surjective y), ← cycloidIso_apply,
    OrderIso.apply_symm_apply]

lemma osEta_eq (am t : ℝ) : osEta am t = cycloidIso.symm (2 * t / am) :=
  invFun_cycloidPhase _

lemma cycloidPhase_osEta (am t : ℝ) : cycloidPhase (osEta am t) = 2 * t / am := by
  rw [osEta_eq, ← cycloidIso_apply, OrderIso.apply_symm_apply]

lemma osEta_cycloid {am : ℝ} (ham : am ≠ 0) (η : ℝ) :
    osEta am (am / 2 * (η + sin η)) = η := by
  apply cycloidPhase_strictMono.injective
  rw [cycloidPhase_osEta]; unfold cycloidPhase; field_simp

private lemma cycloidIso_symm_pi : cycloidIso.symm π = π := by
  rw [OrderIso.symm_apply_eq, cycloidIso_apply]; simp [cycloidPhase]

private lemma cycloidIso_symm_neg_pi : cycloidIso.symm (-π) = -π := by
  rw [OrderIso.symm_apply_eq, cycloidIso_apply]; simp [cycloidPhase]

private lemma cycloidIso_symm_zero : cycloidIso.symm 0 = 0 := by
  rw [OrderIso.symm_apply_eq, cycloidIso_apply]; simp [cycloidPhase]

lemma osEta_mem {am t : ℝ} (ham : 0 < am) (ht : t ∈ osInterval am) :
    osEta am t ∈ Set.Ioo (-π) π := by
  obtain ⟨h1, h2⟩ := ht
  have hlo : -π < 2 * t / am := by
    rw [lt_div_iff₀ ham]; nlinarith [pi_pos]
  have hhi : 2 * t / am < π := by
    rw [div_lt_iff₀ ham]; nlinarith [pi_pos]
  rw [osEta_eq]
  refine ⟨?_, ?_⟩
  · rw [← cycloidIso_symm_neg_pi]; exact cycloidIso.symm.strictMono hlo
  · rw [← cycloidIso_symm_pi]; exact cycloidIso.symm.strictMono hhi

private lemma one_add_cos_pos {η : ℝ} (hη : η ∈ Set.Ioo (-π) π) : 0 < 1 + cos η := by
  have : -1 < cos η := by
    by_contra h
    have hc : cos η = -1 := le_antisymm (not_lt.1 h) (neg_one_le_cos η)
    rw [cos_eq_neg_one_iff] at hc
    obtain ⟨n, hn⟩ := hc
    obtain ⟨h1, h2⟩ := hη
    rw [← hn] at h1 h2
    have hn1 : (n : ℝ) < 0 := by nlinarith [pi_pos]
    have hn2 : (-1 : ℝ) < n := by nlinarith [pi_pos]
    have : n < 0 := by exact_mod_cast hn1
    have : -1 < n := by exact_mod_cast hn2
    omega
  linarith

lemma osEta_continuous (am : ℝ) : Continuous (osEta am) := by
  have : osEta am = fun t => cycloidIso.symm (2 * t / am) := funext (osEta_eq am)
  rw [this]
  exact cycloidIso.symm.continuous.comp (by fun_prop)

lemma osScale_continuous (am : ℝ) : Continuous (osScale am) := by
  unfold osScale; have := osEta_continuous am; fun_prop

lemma osEta_hasDerivAt {am t : ℝ} (ham : 0 < am) (ht : t ∈ osInterval am) :
    HasDerivAt (osEta am) (2 / am / (1 + cos (osEta am t))) t := by
  have hmem := osEta_mem ham ht
  have hc := one_add_cos_pos hmem
  have hinv : HasDerivAt cycloidIso.symm (1 + cos (cycloidIso.symm (2 * t / am)))⁻¹
      (2 * t / am) := by
    refine HasDerivAt.of_local_left_inverse cycloidIso.symm.continuous.continuousAt
      (cycloidPhase_hasDerivAt _) ?_ (Eventually.of_forall fun y => ?_)
    · rw [← osEta_eq]; exact hc.ne'
    · rw [← cycloidIso_apply, OrderIso.apply_symm_apply]
  have hlin : HasDerivAt (fun s : ℝ => 2 * s / am) (2 / am) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).div_const am
  have := hinv.comp t hlin
  have he : osEta am = cycloidIso.symm ∘ fun s => 2 * s / am := funext (osEta_eq am)
  rw [he]
  convert this using 1
  simp only [Function.comp_apply, ← osEta_eq]; field_simp

lemma osEta_contDiffAt {am t : ℝ} (ham : 0 < am) (ht : t ∈ osInterval am) :
    ContDiffAt ℝ ⊤ (osEta am) t := by
  have hmem := osEta_mem ham ht
  have hc := one_add_cos_pos hmem
  set e := cycloidIso.toHomeomorph.toOpenPartialHomeomorph
  have hcoe : (e : ℝ → ℝ) = cycloidPhase := rfl
  have hsymm : (e.symm : ℝ → ℝ) = cycloidIso.symm := rfl
  have h1 : ContDiffAt ℝ ⊤ (e.symm : ℝ → ℝ) (2 * t / am) := by
    refine e.contDiffAt_symm_deriv (f₀' := 1 + cos (osEta am t)) hc.ne' (by simp [e]) ?_ ?_
    · rw [hcoe, hsymm, ← osEta_eq]; exact cycloidPhase_hasDerivAt _
    · rw [hcoe]; unfold cycloidPhase; fun_prop
  have he : osEta am = (e.symm : ℝ → ℝ) ∘ fun s => 2 * s / am := by
    rw [hsymm]; exact funext (osEta_eq am)
  rw [he]
  exact h1.comp t (by fun_prop)

lemma osInterval_open (am : ℝ) : IsOpen (osInterval am) := isOpen_Ioo

lemma osScale_pos {am t : ℝ} (ham : 0 < am) (ht : t ∈ osInterval am) : 0 < osScale am t := by
  unfold osScale; have := one_add_cos_pos (osEta_mem ham ht); positivity

/-- The expansion rate `a'(t) = -sin η / (1 + cos η)`. -/
private def osRate (am t : ℝ) : ℝ := -sin (osEta am t) / (1 + cos (osEta am t))

lemma osScale_hasDerivAt {am t : ℝ} (ham : 0 < am) (ht : t ∈ osInterval am) :
    HasDerivAt (osScale am) (osRate am t) t := by
  have hc := one_add_cos_pos (osEta_mem ham ht)
  have h := ((osEta_hasDerivAt ham ht).cos.const_add 1).const_mul (am / 2)
  unfold osScale osRate
  convert h using 1
  field_simp

private lemma deriv_osScale_eventuallyEq {am t : ℝ} (ham : 0 < am) (ht : t ∈ osInterval am) :
    deriv (osScale am) =ᶠ[𝓝 t] osRate am := by
  filter_upwards [(osInterval_open am).mem_nhds ht] with s hs
  exact (osScale_hasDerivAt ham hs).deriv

lemma osRate_hasDerivAt {am t : ℝ} (ham : 0 < am) (ht : t ∈ osInterval am) :
    HasDerivAt (osRate am) (-2 / (am * (1 + cos (osEta am t)) ^ 2)) t := by
  have hc := one_add_cos_pos (osEta_mem ham ht)
  have hη := osEta_hasDerivAt ham ht
  have h := (hη.sin.neg).div (hη.cos.const_add 1) hc.ne'
  unfold osRate
  convert h using 1
  have hs := sin_sq_add_cos_sq (osEta am t)
  simp only [Pi.neg_apply]
  field_simp
  linear_combination hs

lemma deriv_deriv_osScale {am t : ℝ} (ham : 0 < am) (ht : t ∈ osInterval am) :
    deriv (deriv (osScale am)) t = -2 / (am * (1 + cos (osEta am t)) ^ 2) := by
  rw [(deriv_osScale_eventuallyEq ham ht).deriv_eq, (osRate_hasDerivAt ham ht).deriv]

lemma osScale_contDiffOn {am : ℝ} (ham : 0 < am) :
    ContDiffOn ℝ ∞ (osScale am) (osInterval am) := by
  intro t ht
  have h := (osEta_contDiffAt ham ht).of_le (m := ∞) le_top
  unfold osScale
  exact (contDiffAt_const.mul (contDiffAt_const.add (contDiff_cos.contDiffAt.comp t h)))
    |>.contDiffWithinAt

/-- **GR-26.2.** The closed (`k = 1`) dust cycloid satisfies both Friedmann equations with
`G = 1`, `Λ = 0`, `p = 0` and `ρ = 3aₘ/(8π a³)` on `(−π aₘ/2, π aₘ/2)`. -/
theorem os_friedmann {am : ℝ} (ham : 0 < am) :
    ∀ t ∈ osInterval am,
      FirstFriedmann (osScale am) (osDensity am) 1 0 1 t ∧
        SecondFriedmann (osScale am) (osDensity am) (fun _ => 0) 0 1 t := by
  intro t ht
  have hc := one_add_cos_pos (osEta_mem ham ht)
  have hs := sin_sq_add_cos_sq (osEta am t)
  have hpi := pi_pos
  refine ⟨?_, ?_⟩
  · unfold FirstFriedmann osDensity
    rw [(osScale_hasDerivAt ham ht).deriv]
    unfold osRate osScale
    field_simp
    linear_combination 12 * hs
  · unfold SecondFriedmann osDensity
    rw [deriv_deriv_osScale ham ht]
    unfold osScale
    field_simp
    ring

/-- **GR-26.3.** The interior closed FLRW metric with the dust fluid solves Einstein's
equations `G_μν = 8π T_μν` on the FLRW chart over `(−π aₘ/2, π aₘ/2)`. -/
theorem os_interior_einstein {am : ℝ} (ham : 0 < am) :
    IsEinsteinSolution 0 1 (flrwMetric (osScale am) 1)
      (perfectFluid (osDensity am) (fun _ => 0) (flrwMetric (osScale am) 1))
      (flrwDomain (osInterval am) 1) :=
  (flrw_einstein_iff_friedmann (osInterval_open am) (osScale_contDiffOn ham)
    (fun _ ht => osScale_pos ham ht) 1 0 1).2 (os_friedmann ham)

/-- `sin χ₀ = r_c / (1 + r_c²/4)` for the boundary at isotropic radius `r_c` of the unit
3-sphere. -/
def osSinChi (rc : ℝ) : ℝ := rc / (1 + rc ^ 2 / 4)

/-- `cos χ₀ = (1 - r_c²/4) / (1 + r_c²/4)`. -/
def osCosChi (rc : ℝ) : ℝ := (1 - rc ^ 2 / 4) / (1 + rc ^ 2 / 4)

/-- Areal radius `R(τ) = a(τ) sin χ₀` of the comoving boundary sphere `|x| = r_c`. -/
def osRadius (am rc t : ℝ) : ℝ := osScale am t * osSinChi rc

/-- The exterior Schwarzschild mass `M = (aₘ/2) sin³ χ₀`. -/
def osMass (am rc : ℝ) : ℝ := am / 2 * osSinChi rc ^ 3

/-- The collapse time `π aₘ / 2` from maximal expansion to `a = 0`. -/
def osCollapseTime (am : ℝ) : ℝ := π * am / 2

/-- **GR-26.1.** The development angle inverts the cycloid time: for every `η`, at
`t = (aₘ/2)(η + sin η)` one has `η(t) = η` and `a(t) = (aₘ/2)(1 + cos η)`. -/
theorem os_cycloid {am : ℝ} (ham : am ≠ 0) (η : ℝ) :
    osEta am (am / 2 * (η + sin η)) = η ∧
      osScale am (am / 2 * (η + sin η)) = am / 2 * (1 + cos η) := by
  have h := osEta_cycloid ham η
  exact ⟨h, by rw [osScale, h]⟩

lemma osEta_zero (am : ℝ) : osEta am 0 = 0 := by
  rw [osEta_eq]; simpa using cycloidIso_symm_zero

private lemma zero_mem_osInterval {am : ℝ} (ham : 0 < am) : (0 : ℝ) ∈ osInterval am :=
  ⟨by have := pi_pos; nlinarith, by have := pi_pos; positivity⟩

/-- **GR-26.4.** The ball starts from rest at maximal expansion: `a(0) = aₘ`, `a′(0) = 0` and
`a ≤ aₘ`. -/
theorem os_initial_rest {am : ℝ} (ham : 0 < am) :
    osScale am 0 = am ∧ deriv (osScale am) 0 = 0 ∧ ∀ t, osScale am t ≤ am := by
  refine ⟨?_, ?_, fun t => ?_⟩
  · simp [osScale, osEta_zero]; ring
  · rw [(osScale_hasDerivAt ham (zero_mem_osInterval ham)).deriv]; simp [osRate, osEta_zero]
  · unfold osScale; nlinarith [cos_le_one (osEta am t)]

/-- **GR-26.5.** On the comoving sphere `|x| = r_c` the spatial metric is `(R/r_c)²` times
the Euclidean metric. For positive scale and `r_c > 0`, the sphere has areal radius
`R(t) = a(t) sin χ₀`. -/
theorem os_sphere_areal {am rc : ℝ} (hrc : rc ≠ 0) {x : Fin 4 → ℝ}
    (hx : spatialNormSq x = rc ^ 2) (i j : Fin 3) :
    flrwMetric (osScale am) 1 x i.succ j.succ =
      (osRadius am rc (x 0) / rc) ^ 2 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  classical
  by_cases hij : i = j
  · subst j
    simp only [flrwMetric, Matrix.diagonal_apply_eq, Fin.succ_ne_zero, ite_false, hx,
      osRadius, osSinChi, Matrix.one_apply_eq, mul_one]
    field_simp
  · have hij' : i.succ ≠ j.succ := fun he => hij (Fin.succ_injective _ he)
    simp [flrwMetric, hij', hij]

lemma osSinChi_pos {rc : ℝ} (hrc : 0 < rc) : 0 < osSinChi rc := by unfold osSinChi; positivity

lemma osSinChi_lt_one {rc : ℝ} (hrc : 0 < rc) (hrc2 : rc < 2) : osSinChi rc < 1 := by
  unfold osSinChi
  rw [div_lt_one (by positivity)]
  nlinarith [sq_nonneg (rc - 2)]

lemma osCosChi_pos {rc : ℝ} (hrc2 : rc < 2) (hrc : 0 < rc) : 0 < osCosChi rc := by
  unfold osCosChi
  apply div_pos _ (by positivity)
  nlinarith

lemma osSinChi_sq_add_osCosChi_sq (rc : ℝ) : osSinChi rc ^ 2 + osCosChi rc ^ 2 = 1 := by
  unfold osSinChi osCosChi
  have hD : (1 + rc ^ 2 / 4) ≠ 0 := by positivity
  field_simp; ring

/-- **GR-26.6.** Mass matching: `M = (4π/3) ρ R³` at all times, `0 < 2M < R₀`, and the
exterior energy `E = cos χ₀ > 0` satisfies `E² = 1 − 2M/R₀`. -/
theorem os_mass {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc) (hrc2 : rc < 2) :
    (∀ t ∈ osInterval am, osMass am rc = 4 * π / 3 * osDensity am t * osRadius am rc t ^ 3) ∧
      0 < osMass am rc ∧ 2 * osMass am rc < osRadius am rc 0 ∧
      osCosChi rc ^ 2 = 1 - 2 * osMass am rc / osRadius am rc 0 ∧ 0 < osCosChi rc := by
  have hs := osSinChi_pos hrc
  have hs1 := osSinChi_lt_one hrc hrc2
  have h0 : osRadius am rc 0 = am * osSinChi rc := by
    rw [osRadius, (os_initial_rest ham).1]
  refine ⟨fun t ht => ?_, by unfold osMass; positivity, ?_, ?_, osCosChi_pos hrc2 hrc⟩
  · have ha := osScale_pos ham ht
    have hpi := pi_pos
    unfold osMass osDensity osRadius
    field_simp
    ring
  · rw [h0]; unfold osMass
    have : osSinChi rc ^ 2 < 1 := by nlinarith
    nlinarith [mul_pos ham hs]
  · rw [h0]; unfold osMass
    have := osSinChi_sq_add_osCosChi_sq rc
    field_simp
    linear_combination this

lemma osRadius_hasDerivAt {am rc t : ℝ} (ham : 0 < am) (ht : t ∈ osInterval am) :
    HasDerivAt (osRadius am rc) (osRate am t * osSinChi rc) t :=
  (osScale_hasDerivAt ham ht).mul_const _

private lemma deriv_osRadius_eventuallyEq {am rc t : ℝ} (ham : 0 < am) (ht : t ∈ osInterval am) :
    deriv (osRadius am rc) =ᶠ[𝓝 t] fun s => osRate am s * osSinChi rc := by
  filter_upwards [(osInterval_open am).mem_nhds ht] with s hs
  exact (osRadius_hasDerivAt ham hs).deriv

lemma deriv_deriv_osRadius {am rc t : ℝ} (ham : 0 < am) (ht : t ∈ osInterval am) :
    deriv (deriv (osRadius am rc)) t =
      -2 / (am * (1 + cos (osEta am t)) ^ 2) * osSinChi rc := by
  rw [(deriv_osRadius_eventuallyEq ham ht).deriv_eq,
    ((osRate_hasDerivAt ham ht).mul_const _).deriv]

/-- **GR-26.7.** The boundary areal radius obeys the radial equation of a Schwarzschild
geodesic released from rest at `R₀`: `(dR/dτ)² = 2M/R − 2M/R₀` and `d²R/dτ² = −M/R²`. -/
theorem os_boundary_radial {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc) {t : ℝ}
    (ht : t ∈ osInterval am) :
    deriv (osRadius am rc) t ^ 2 =
        2 * osMass am rc / osRadius am rc t - 2 * osMass am rc / osRadius am rc 0 ∧
      deriv (deriv (osRadius am rc)) t = -(osMass am rc / osRadius am rc t ^ 2) := by
  have hs := osSinChi_pos hrc
  have hc := one_add_cos_pos (osEta_mem ham ht)
  have hsc := sin_sq_add_cos_sq (osEta am t)
  have h0 : osRadius am rc 0 = am * osSinChi rc := by
    rw [osRadius, (os_initial_rest ham).1]
  refine ⟨?_, ?_⟩
  · rw [(osRadius_hasDerivAt ham ht).deriv, h0]
    unfold osRate osMass osRadius osScale
    field_simp
    linear_combination hsc
  · rw [deriv_deriv_osRadius ham ht]
    unfold osMass osRadius osScale
    field_simp

lemma osEta_collapse {am : ℝ} (ham : 0 < am) : osEta am (osCollapseTime am) = π := by
  rw [osEta_eq, osCollapseTime]
  convert cycloidIso_symm_pi using 2
  field_simp

lemma osEta_mem_Icc {am t : ℝ} (ham : 0 < am) (ht : t ∈ Set.Icc 0 (osCollapseTime am)) :
    osEta am t ∈ Set.Icc 0 π := by
  rw [← osEta_zero am, ← osEta_collapse ham]
  have hm : Monotone (osEta am) := fun x y hxy => by
    rw [osEta_eq, osEta_eq]
    exact cycloidIso.symm.monotone (by gcongr)
  exact ⟨hm ht.1, hm ht.2⟩

lemma osRadius_strictAntiOn {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc) :
    StrictAntiOn (osRadius am rc) (Set.Icc 0 (osCollapseTime am)) := by
  intro x hx y hy hxy
  have hs := osSinChi_pos hrc
  have hη : osEta am x < osEta am y := by
    rw [osEta_eq, osEta_eq]
    exact cycloidIso.symm.strictMono (by gcongr)
  have hcos := Real.strictAntiOn_cos (osEta_mem_Icc ham hx) (osEta_mem_Icc ham hy) hη
  unfold osRadius osScale
  have : am / 2 * (1 + cos (osEta am y)) < am / 2 * (1 + cos (osEta am x)) := by
    have := half_pos ham; nlinarith
  exact mul_lt_mul_of_pos_right this hs

lemma osRadius_continuous (am rc : ℝ) : Continuous (osRadius am rc) := by
  unfold osRadius; have := osScale_continuous am; fun_prop

/-- **GR-26.13.** The surface reaches `R = 0` at `τ_c = π aₘ/2`, with `R > 0` and strictly
decreasing before, and `τ_c = (π/2)√(R₀³/(2M))`. -/
theorem os_collapse {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc) :
    osRadius am rc (osCollapseTime am) = 0 ∧
      (∀ t ∈ Set.Ico 0 (osCollapseTime am), 0 < osRadius am rc t) ∧
      StrictAntiOn (osRadius am rc) (Set.Icc 0 (osCollapseTime am)) ∧
      osCollapseTime am =
        π / 2 * √(osRadius am rc 0 ^ 3 / (2 * osMass am rc)) := by
  have hs := osSinChi_pos hrc
  have hzero : osRadius am rc (osCollapseTime am) = 0 := by
    simp [osRadius, osScale, osEta_collapse ham]
  have hτ : 0 ≤ osCollapseTime am := by unfold osCollapseTime; positivity
  refine ⟨hzero, fun t ht => ?_, osRadius_strictAntiOn ham hrc, ?_⟩
  · rw [← hzero]
    exact osRadius_strictAntiOn ham hrc ⟨ht.1, ht.2.le⟩ ⟨hτ, le_rfl⟩ ht.2
  · have h0 : osRadius am rc 0 = am * osSinChi rc := by
      rw [osRadius, (os_initial_rest ham).1]
    have : osRadius am rc 0 ^ 3 / (2 * osMass am rc) = am ^ 2 := by
      rw [h0]; unfold osMass; field_simp
    rw [this, sqrt_sq ham.le, osCollapseTime]; ring

/-- **GR-26.14.** The surface crosses `R = 2M` exactly once, at some `τ_H ∈ (0, τ_c)`. -/
theorem os_horizon_crossing {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc) (hrc2 : rc < 2) :
    ∃ τH ∈ Set.Ioo 0 (osCollapseTime am), osRadius am rc τH = 2 * osMass am rc ∧
      (∀ t ∈ Set.Ico 0 τH, 2 * osMass am rc < osRadius am rc t) ∧
      ∀ t ∈ Set.Ioc τH (osCollapseTime am), osRadius am rc t < 2 * osMass am rc := by
  obtain ⟨-, hMpos, hMlt, -, -⟩ := os_mass ham hrc hrc2
  obtain ⟨hzero, -, hanti, -⟩ := os_collapse ham hrc
  have hτ : 0 ≤ osCollapseTime am := by unfold osCollapseTime; positivity
  obtain ⟨τH, hτH, hR⟩ := intermediate_value_Icc' hτ
    (osRadius_continuous am rc).continuousOn ⟨by rw [hzero]; linarith, hMlt.le⟩
  have hne0 : τH ≠ 0 := by rintro rfl; linarith
  have hneC : τH ≠ osCollapseTime am := by rintro rfl; linarith
  refine ⟨τH, ⟨lt_of_le_of_ne hτH.1 (Ne.symm hne0), lt_of_le_of_ne hτH.2 hneC⟩, hR,
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [← hR]
    exact hanti ⟨ht.1, ht.2.le.trans hτH.2⟩ hτH ht.2
  · rw [← hR]
    exact hanti hτH ⟨hτH.1.trans ht.1.le, ht.2⟩ ht.1

/-! ## Exterior Schwarzschild and the junction conditions -/

/-- The boundary worldline in the exterior Schwarzschild chart `(t, r, θ, φ)`:
`τ ↦ (T(τ), R(τ), π/2, 0)`. -/
def osExteriorCurve (T R : ℝ → ℝ) (τ : ℝ) : Fin 4 → ℝ := ![T τ, R τ, π / 2, 0]

/-- Coordinate velocity `dγ^μ/dτ`. -/
def curveVelocity (γ : ℝ → Fin 4 → ℝ) (τ : ℝ) : Fin 4 → ℝ := fun μ => deriv (fun s => γ s μ) τ

/-- The geodesic equation `d²γ^i/dτ² + Γ^i_{jk} (dγ^j/dτ)(dγ^k/dτ) = 0` at `τ`. -/
def IsGeodesicAt (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (γ : ℝ → Fin 4 → ℝ) (τ : ℝ) : Prop :=
  ∀ i, deriv (deriv fun s => γ s i) τ +
    ∑ j, ∑ k, christoffel g i j k (γ τ) * curveVelocity γ τ j * curveVelocity γ τ k = 0

/-- `g_{μν} v^μ w^ν`. -/
def metricPair (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x v w : Fin 4 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, g x μ ν * v μ * w ν

/-- `g^{μν} n_μ n_ν` for a covector `n`. -/
def covectorNormSq (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x n : Fin 4 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, (g x)⁻¹ μ ν * n μ * n ν

/-- `n_μ v^μ`. -/
def covectorPairing (n v : Fin 4 → ℝ) : ℝ := ∑ μ, n μ * v μ

/-- Induced metric `h_{ab} = g_{μν} e_a^μ e_b^ν` of a hypersurface with tangent frame `e`. -/
def inducedMetric (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (e : Fin 3 → Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b => metricPair g x (e a) (e b)

/-- Extrinsic curvature `K_{ab} = -n_μ (∂_a ∂_b X^μ + Γ^μ_{νρ} e_a^ν e_b^ρ)` of a hypersurface
`X` with unit normal covector `n`, tangent frame `e_a = ∂_a X` and second derivatives
`acc a b = ∂_a ∂_b X` at the point `x = X(p)`. -/
def secondForm (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x n : Fin 4 → ℝ)
    (e : Fin 3 → Fin 4 → ℝ) (acc : Fin 3 → Fin 3 → Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b => -∑ μ, n μ * (acc a b μ + ∑ ν, ∑ ρ, christoffel g μ ν ρ x * e a ν * e b ρ)

/-- Interior boundary point `(t, r_c, 0, 0)` (polar angle `θ = π/2`, azimuth `φ = 0` of the
sphere `|x| = r_c`). -/
def osInPoint (rc t : ℝ) : Fin 4 → ℝ := ![t, rc, 0, 0]

/-- Outward unit normal covector of the interior boundary `|x| = r_c` at `osInPoint`. -/
def osInNormal (am rc t : ℝ) : Fin 4 → ℝ := ![0, osScale am t / (1 + rc ^ 2 / 4), 0, 0]

/-- Interior frame `(∂_τ, ∂_θ, ∂_φ)` of the embedding
`(τ, θ, φ) ↦ (τ, r_c sin θ cos φ, r_c sin θ sin φ, r_c cos θ)` at `θ = π/2, φ = 0`. -/
def osInFrame (rc : ℝ) : Fin 3 → Fin 4 → ℝ := ![![1, 0, 0, 0], ![0, 0, 0, -rc], ![0, 0, rc, 0]]

/-- Second derivatives `∂_a ∂_b` of the same embedding at `θ = π/2, φ = 0`. -/
def osInAcc (rc : ℝ) : Fin 3 → Fin 3 → Fin 4 → ℝ :=
  fun a b => if a = b ∧ a ≠ 0 then ![0, -rc, 0, 0] else 0

/-- Exterior unit normal covector `(-dR/dτ, dT/dτ, 0, 0)` of the boundary `(T(τ), R(τ), θ, φ)`. -/
def osExNormal (T R : ℝ → ℝ) (τ : ℝ) : Fin 4 → ℝ := ![-deriv R τ, deriv T τ, 0, 0]

/-- Exterior frame `(∂_τ, ∂_θ, ∂_φ)` of the embedding `(τ, θ, φ) ↦ (T(τ), R(τ), θ, φ)`. -/
def osExFrame (T R : ℝ → ℝ) (τ : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![deriv T τ, deriv R τ, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- Second derivatives of the exterior embedding: only `∂_τ∂_τ = (T'', R'', 0, 0)`. -/
def osExAcc (T R : ℝ → ℝ) (τ : ℝ) : Fin 3 → Fin 3 → Fin 4 → ℝ :=
  fun a b => if a = 0 ∧ b = 0 then ![deriv (deriv T) τ, deriv (deriv R) τ, 0, 0] else 0

private lemma curveVelocity_ext (T R : ℝ → ℝ) (τ : ℝ) :
    curveVelocity (osExteriorCurve T R) τ = ![deriv T τ, deriv R τ, 0, 0] := by
  funext i
  fin_cases i <;> simp [curveVelocity, osExteriorCurve]

private lemma curveAccel_ext (T R : ℝ → ℝ) (τ : ℝ) (i : Fin 4) :
    deriv (deriv fun s => osExteriorCurve T R s i) τ =
      ![deriv (deriv T) τ, deriv (deriv R) τ, 0, 0] i := by
  fin_cases i <;> simp [osExteriorCurve]

lemma osRadius_pos {am rc t : ℝ} (ham : 0 < am) (hrc : 0 < rc) (ht : t ∈ osInterval am) :
    0 < osRadius am rc t :=
  mul_pos (osScale_pos ham ht) (osSinChi_pos hrc)

lemma osEnergy_sq {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc) :
    osCosChi rc ^ 2 = 1 - 2 * osMass am rc / osRadius am rc 0 := by
  have hs := osSinChi_pos hrc
  rw [osRadius, (os_initial_rest ham).1]; unfold osMass
  have := osSinChi_sq_add_osCosChi_sq rc
  field_simp
  linear_combination this

lemma osExterior_deriv2 {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc)
    {J : Set ℝ} (hJ : IsOpen J) (hJI : J ⊆ osInterval am)
    (hJH : ∀ τ ∈ J, osRadius am rc τ ≠ 2 * osMass am rc) {T : ℝ → ℝ}
    (hT : ∀ τ ∈ J, HasDerivAt T (osCosChi rc / (1 - 2 * osMass am rc / osRadius am rc τ)) τ)
    {τ : ℝ} (hτ : τ ∈ J) :
    deriv (deriv T) τ = -(osCosChi rc * (2 * osMass am rc * deriv (osRadius am rc) τ /
      osRadius am rc τ ^ 2)) / (1 - 2 * osMass am rc / osRadius am rc τ) ^ 2 := by
  have hR := osRadius_pos ham hrc (hJI hτ)
  have hf : 1 - 2 * osMass am rc / osRadius am rc τ ≠ 0 := by
    rw [one_sub_div hR.ne']; exact div_ne_zero (sub_ne_zero.2 (hJH τ hτ)) hR.ne'
  have hev : deriv T =ᶠ[𝓝 τ] fun s => osCosChi rc / (1 - 2 * osMass am rc / osRadius am rc s) := by
    filter_upwards [hJ.mem_nhds hτ] with s hs
    exact (hT s hs).deriv
  have hRd := osRadius_hasDerivAt (rc := rc) ham (hJI hτ)
  have hg : HasDerivAt (fun s => 1 - 2 * osMass am rc / osRadius am rc s)
      (2 * osMass am rc * deriv (osRadius am rc) τ / osRadius am rc τ ^ 2) τ := by
    have := ((hasDerivAt_const τ (2 * osMass am rc)).div hRd hR.ne').const_sub 1
    convert this using 1
    rw [hRd.deriv]; field_simp; ring
  rw [hev.deriv_eq]
  refine ((hasDerivAt_const τ (osCosChi rc)).div hg hf).deriv.trans ?_
  ring

/-- **GR-26.8.** With `dT/dτ = cos χ₀/(1 − 2M/R)` on an open set `J` avoiding `R = 2M`, the
exterior boundary curve `(T, R, π/2, 0)` has `g(γ′, γ′) = −1` and solves the Schwarzschild
geodesic equation. -/
theorem os_exterior_geodesic {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc)
    {J : Set ℝ} (hJ : IsOpen J) (hJI : J ⊆ osInterval am)
    (hJH : ∀ τ ∈ J, osRadius am rc τ ≠ 2 * osMass am rc) {T : ℝ → ℝ}
    (hT : ∀ τ ∈ J, HasDerivAt T (osCosChi rc / (1 - 2 * osMass am rc / osRadius am rc τ)) τ)
    {τ : ℝ} (hτ : τ ∈ J) :
    metricPair (schMetric (osMass am rc)) (osExteriorCurve T (osRadius am rc) τ)
        (curveVelocity (osExteriorCurve T (osRadius am rc)) τ)
        (curveVelocity (osExteriorCurve T (osRadius am rc)) τ) = -1 ∧
      IsGeodesicAt (schMetric (osMass am rc)) (osExteriorCurve T (osRadius am rc)) τ := by
  have hR := osRadius_pos ham hrc (hJI hτ)
  have hH := hJH τ hτ
  have hH' : osRadius am rc τ - 2 * osMass am rc ≠ 0 := sub_ne_zero.2 hH
  have hf : 1 - 2 * osMass am rc / osRadius am rc τ ≠ 0 := by
    rw [one_sub_div hR.ne']; exact div_ne_zero hH' hR.ne'
  have hT1 := (hT τ hτ).deriv
  have hT2 := osExterior_deriv2 ham hrc hJ hJI hJH hT hτ
  obtain ⟨hR1, hR2⟩ := os_boundary_radial (rc := rc) ham hrc (hJI hτ)
  have hE := osEnergy_sq (rc := rc) ham hrc
  have hreg : osExteriorCurve T (osRadius am rc) τ ∈ schRegion (osMass am rc) :=
    ⟨hR, hH', by simp [osExteriorCurve]⟩
  have hkey : osRadius am rc τ * (deriv (osRadius am rc) τ ^ 2 - osCosChi rc ^ 2) =
      2 * osMass am rc - osRadius am rc τ := by
    rw [hR1, hE]; field_simp; ring
  refine ⟨?_, fun i => ?_⟩
  · rw [curveVelocity_ext]
    simp [metricPair, schMetric, schD, Fin.sum_univ_four, osExteriorCurve, Matrix.diagonal_apply]
    rw [hT1]
    field_simp
    linear_combination (osRadius am rc τ - 2 * osMass am rc) * hkey
  · rw [curveAccel_ext, curveVelocity_ext]
    simp only [christoffel_sch _ hreg]
    fin_cases i <;> simp [schΓ, Fin.sum_univ_four, osExteriorCurve]
    · rw [hT2, hT1]; field_simp; ring
    · have h3 : -(osMass am rc * 2) + osRadius am rc τ ≠ 0 := by
        intro h; apply hH'; linarith
      have h4 : osRadius am rc τ - osMass am rc * 2 ≠ 0 := by
        intro h; apply hH'; linarith
      rw [hR2, hT1]; field_simp; linear_combination (-osMass am rc) * hkey

private lemma spatialNormSq_osInPoint (rc t : ℝ) : spatialNormSq ![t, rc, 0, 0] = rc ^ 2 := by
  simp [spatialNormSq, Fin.sum_univ_three]

lemma osIn_christoffel {am rc t : ℝ} (ham : 0 < am) (ht : t ∈ osInterval am) (i j l : Fin 4) :
    christoffel (flrwMetric (osScale am) 1) i j l (osInPoint rc t) =
      Γf (osScale am) 1 i j l (osInPoint rc t) := by
  refine christoffel_flrw ?_ ?_ ?_ i j l
  · exact (osScale_hasDerivAt ham ht).differentiableAt
  · exact (osScale_pos ham ht).ne'
  · simp only [Dn, osInPoint, spatialNormSq_osInPoint]; positivity

lemma osIn_secondForm {am rc t : ℝ} (ham : 0 < am) (hrc : 0 < rc) (ht : t ∈ osInterval am) :
    secondForm (flrwMetric (osScale am) 1) (osInPoint rc t) (osInNormal am rc t) (osInFrame rc)
        (osInAcc rc) =
      Matrix.diagonal ![0, osRadius am rc t * osCosChi rc, osRadius am rc t * osCosChi rc] := by
  have hD : (1 + rc ^ 2 / 4) ≠ 0 := by positivity
  ext a b
  simp only [secondForm, osIn_christoffel ham ht]
  fin_cases a <;> fin_cases b <;>
    simp [Γf, Lf, Sf, Dn, F0, Hf, spatialNormSq_osInPoint,
      Fin.sum_univ_four, osInNormal, osInFrame, osInAcc, osInPoint, osRadius, osSinChi,
      osCosChi] <;>
    field_simp <;> ring

lemma osIn_inducedMetric {am rc t : ℝ} :
    inducedMetric (flrwMetric (osScale am) 1) (osInPoint rc t) (osInFrame rc) =
      Matrix.diagonal ![-1, osRadius am rc t ^ 2, osRadius am rc t ^ 2] := by
  have hD : (1 + rc ^ 2 / 4) ≠ 0 := by positivity
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [inducedMetric, metricPair, flrwMetric, Matrix.diagonal_apply, osInPoint,
      spatialNormSq_osInPoint, Fin.sum_univ_four, osInFrame, osRadius, osSinChi] <;>
    field_simp

private lemma osEx_mem_schRegion {M : ℝ} {T R : ℝ → ℝ} {τ : ℝ} (hR : 0 < R τ) (hH : R τ ≠ 2 * M) :
    osExteriorCurve T R τ ∈ schRegion M :=
  ⟨hR, sub_ne_zero.2 hH, by simp [osExteriorCurve]⟩

lemma osEx_secondForm_angular {M : ℝ} {T R : ℝ → ℝ} {τ : ℝ} (hR : 0 < R τ) (hH : R τ ≠ 2 * M)
    (a : Fin 3) (ha : a ≠ 0) :
    secondForm (schMetric M) (osExteriorCurve T R τ) (osExNormal T R τ) (osExFrame T R τ)
      (osExAcc T R τ) a a = deriv T τ * (R τ - 2 * M) := by
  simp only [secondForm, christoffel_sch _ (osEx_mem_schRegion hR hH)]
  fin_cases a
  · exact absurd rfl ha
  all_goals simp [schΓ, Fin.sum_univ_four, osExNormal, osExFrame, osExAcc, osExteriorCurve]; ring

/-- **GR-26.9.** The interior and exterior normal covectors are unit and annihilate the
tangent frames of the boundary. -/
theorem os_unit_normals {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc)
    {J : Set ℝ} (hJ : IsOpen J) (hJI : J ⊆ osInterval am)
    (hJH : ∀ τ ∈ J, osRadius am rc τ ≠ 2 * osMass am rc) {T : ℝ → ℝ}
    (hT : ∀ τ ∈ J, HasDerivAt T (osCosChi rc / (1 - 2 * osMass am rc / osRadius am rc τ)) τ)
    {τ : ℝ} (hτ : τ ∈ J) :
    covectorNormSq (flrwMetric (osScale am) 1) (osInPoint rc τ) (osInNormal am rc τ) = 1 ∧
      (∀ a, covectorPairing (osInNormal am rc τ) (osInFrame rc a) = 0) ∧
      covectorNormSq (schMetric (osMass am rc)) (osExteriorCurve T (osRadius am rc) τ)
        (osExNormal T (osRadius am rc) τ) = 1 ∧
      ∀ a, covectorPairing (osExNormal T (osRadius am rc) τ)
        (osExFrame T (osRadius am rc) τ a) = 0 := by
  have ha := osScale_pos ham (hJI hτ)
  have hD : (1 + rc ^ 2 / 4) ≠ 0 := by positivity
  have hR := osRadius_pos ham hrc (hJI hτ)
  have hH := hJH τ hτ
  have hH' : osRadius am rc τ - 2 * osMass am rc ≠ 0 := sub_ne_zero.2 hH
  have hf : 1 - 2 * osMass am rc / osRadius am rc τ ≠ 0 := by
    rw [one_sub_div hR.ne']; exact div_ne_zero hH' hR.ne'
  have hf' : 2 * osMass am rc / osRadius am rc τ - 1 ≠ 0 := fun h => hf (by linarith)
  have hnorm := (os_exterior_geodesic ham hrc hJ hJI hJH hT hτ).1
  rw [curveVelocity_ext] at hnorm
  simp [metricPair, schMetric, schD, Fin.sum_univ_four, osExteriorCurve,
    Matrix.diagonal_apply] at hnorm
  refine ⟨?_, fun a => ?_, ?_, fun a => ?_⟩
  · have hdiag : flrwMetric (osScale am) 1 (osInPoint rc τ) = Matrix.diagonal
        (fun μ => if μ = 0 then -1 else (osScale am τ / (1 + rc ^ 2 / 4)) ^ 2) := by
      simp [flrwMetric, osInPoint, spatialNormSq_osInPoint]
    rw [covectorNormSq, hdiag, inv_diag' _ (fun i => by split_ifs <;> positivity)]
    simp [Fin.sum_univ_four, osInNormal, Matrix.diagonal_apply]
    field_simp
  · fin_cases a <;> simp [covectorPairing, Fin.sum_univ_four, osInNormal, osInFrame]
  · rw [covectorNormSq, schMetric, Lightlike.inv_diagonal_of_ne (fun i => by
      fin_cases i <;> simp [schD, osExteriorCurve, hf, hf', hR.ne'])]
    simp [Fin.sum_univ_four, osExNormal, schD, osExteriorCurve, Matrix.diagonal_apply]
    field_simp
    field_simp at hnorm
    linear_combination hnorm
  · fin_cases a <;> simp [covectorPairing, Fin.sum_univ_four, osExNormal, osExFrame]; ring

/-- **GR-26.10.** First junction condition: the induced metrics on the boundary agree, both
`diag(−1, R², R²)` in the frame `(∂_τ, ∂_θ, ∂_φ)`. -/
theorem os_first_junction {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc)
    {J : Set ℝ} (hJ : IsOpen J) (hJI : J ⊆ osInterval am)
    (hJH : ∀ τ ∈ J, osRadius am rc τ ≠ 2 * osMass am rc) {T : ℝ → ℝ}
    (hT : ∀ τ ∈ J, HasDerivAt T (osCosChi rc / (1 - 2 * osMass am rc / osRadius am rc τ)) τ)
    {τ : ℝ} (hτ : τ ∈ J) :
    inducedMetric (flrwMetric (osScale am) 1) (osInPoint rc τ) (osInFrame rc) =
        inducedMetric (schMetric (osMass am rc)) (osExteriorCurve T (osRadius am rc) τ)
          (osExFrame T (osRadius am rc) τ) ∧
      inducedMetric (flrwMetric (osScale am) 1) (osInPoint rc τ) (osInFrame rc) =
        Matrix.diagonal ![-1, osRadius am rc τ ^ 2, osRadius am rc τ ^ 2] := by
  have hnorm := (os_exterior_geodesic ham hrc hJ hJI hJH hT hτ).1
  rw [curveVelocity_ext] at hnorm
  refine ⟨?_, osIn_inducedMetric⟩
  rw [osIn_inducedMetric]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [inducedMetric, osExFrame, osExteriorCurve]
  · rw [← hnorm]
    simp [metricPair, schMetric, schD, Fin.sum_univ_four, osExteriorCurve, Matrix.diagonal_apply]
  all_goals simp [metricPair, schMetric, schD, Fin.sum_univ_four, Matrix.diagonal_apply]

/-- **GR-26.11.** Second junction condition: the extrinsic curvatures agree, both
`diag(0, R cos χ₀, R cos χ₀)`. -/
theorem os_second_junction {am rc : ℝ} (ham : 0 < am) (hrc : 0 < rc)
    {J : Set ℝ} (hJ : IsOpen J) (hJI : J ⊆ osInterval am)
    (hJH : ∀ τ ∈ J, osRadius am rc τ ≠ 2 * osMass am rc) {T : ℝ → ℝ}
    (hT : ∀ τ ∈ J, HasDerivAt T (osCosChi rc / (1 - 2 * osMass am rc / osRadius am rc τ)) τ)
    {τ : ℝ} (hτ : τ ∈ J) :
    secondForm (flrwMetric (osScale am) 1) (osInPoint rc τ) (osInNormal am rc τ) (osInFrame rc)
        (osInAcc rc) =
      secondForm (schMetric (osMass am rc)) (osExteriorCurve T (osRadius am rc) τ)
        (osExNormal T (osRadius am rc) τ) (osExFrame T (osRadius am rc) τ)
        (osExAcc T (osRadius am rc) τ) ∧
    secondForm (flrwMetric (osScale am) 1) (osInPoint rc τ) (osInNormal am rc τ) (osInFrame rc)
        (osInAcc rc) =
      Matrix.diagonal ![0, osRadius am rc τ * osCosChi rc, osRadius am rc τ * osCosChi rc] := by
  have hR := osRadius_pos ham hrc (hJI hτ)
  have hH := hJH τ hτ
  have hH' : osRadius am rc τ - 2 * osMass am rc ≠ 0 := sub_ne_zero.2 hH
  have hf : 1 - 2 * osMass am rc / osRadius am rc τ ≠ 0 := by
    rw [one_sub_div hR.ne']; exact div_ne_zero hH' hR.ne'
  have hT1 := (hT τ hτ).deriv
  have hreg := osEx_mem_schRegion (M := osMass am rc) (T := T) hR hH
  have hgeo := (os_exterior_geodesic ham hrc hJ hJI hJH hT hτ).2
  have hX : ∀ μ, ![deriv (deriv T) τ, deriv (deriv (osRadius am rc)) τ, 0, 0] μ +
      ∑ ν, ∑ ρ, christoffel (schMetric (osMass am rc)) μ ν ρ
        (osExteriorCurve T (osRadius am rc) τ) *
        ![deriv T τ, deriv (osRadius am rc) τ, 0, 0] ν *
        ![deriv T τ, deriv (osRadius am rc) τ, 0, 0] ρ = 0 := by
    intro μ
    have h := hgeo μ
    rwa [curveAccel_ext, curveVelocity_ext] at h
  have hacc : osExAcc T (osRadius am rc) τ 0 0 =
      ![deriv (deriv T) τ, deriv (deriv (osRadius am rc)) τ, 0, 0] := by simp [osExAcc]
  have hfr : osExFrame T (osRadius am rc) τ 0 = ![deriv T τ, deriv (osRadius am rc) τ, 0, 0] := rfl
  have h00 : secondForm (schMetric (osMass am rc)) (osExteriorCurve T (osRadius am rc) τ)
      (osExNormal T (osRadius am rc) τ) (osExFrame T (osRadius am rc) τ)
      (osExAcc T (osRadius am rc) τ) 0 0 = 0 := by
    simp only [secondForm]
    rw [hacc, hfr]
    simp only [hX, mul_zero, Finset.sum_const_zero, neg_zero]
  have hang : ∀ a : Fin 3, a ≠ 0 → secondForm (schMetric (osMass am rc))
      (osExteriorCurve T (osRadius am rc) τ) (osExNormal T (osRadius am rc) τ)
      (osExFrame T (osRadius am rc) τ) (osExAcc T (osRadius am rc) τ) a a =
        osRadius am rc τ * osCosChi rc := by
    intro a ha
    rw [osEx_secondForm_angular hR hH a ha, hT1]
    field_simp
  have hin := osIn_secondForm (rc := rc) ham hrc (hJI hτ)
  refine ⟨?_, hin⟩
  rw [hin]
  ext a b
  fin_cases a <;> fin_cases b
  · exact h00.symm
  · simp only [secondForm, christoffel_sch _ hreg]
    simp [schΓ, Fin.sum_univ_four, osExNormal, osExFrame, osExAcc, osExteriorCurve]
  · simp only [secondForm, christoffel_sch _ hreg]
    simp [schΓ, Fin.sum_univ_four, osExNormal, osExFrame, osExAcc, osExteriorCurve]
  · simp only [secondForm, christoffel_sch _ hreg]
    simp [schΓ, Fin.sum_univ_four, osExNormal, osExFrame, osExAcc, osExteriorCurve]
  · exact (hang 1 (by decide)).symm
  · simp only [secondForm, christoffel_sch _ hreg]
    simp [schΓ, Fin.sum_univ_four, osExNormal, osExFrame, osExAcc, osExteriorCurve]
  · simp only [secondForm, christoffel_sch _ hreg]
    simp [schΓ, Fin.sum_univ_four, osExNormal, osExFrame, osExAcc, osExteriorCurve]
  · simp only [secondForm, christoffel_sch _ hreg]
    simp [schΓ, Fin.sum_univ_four, osExNormal, osExFrame, osExAcc, osExteriorCurve]
  · exact (hang 2 (by decide)).symm

/-- **GR-26.12.** The junction conditions fix the exterior mass: unit normalization of the
exterior boundary velocity and equality of `K_θθ` force `M′ = M` and `(1 − 2M′/R) T′ = cos χ₀`. -/
theorem os_mass_forced {am rc M' : ℝ} (ham : 0 < am) (hrc : 0 < rc) {T : ℝ → ℝ} {τ : ℝ}
    (hτ : τ ∈ osInterval am) (hH : osRadius am rc τ ≠ 2 * M')
    (hnorm : metricPair (schMetric M') (osExteriorCurve T (osRadius am rc) τ)
      (osExFrame T (osRadius am rc) τ 0) (osExFrame T (osRadius am rc) τ 0) = -1)
    (hK : secondForm (schMetric M') (osExteriorCurve T (osRadius am rc) τ)
        (osExNormal T (osRadius am rc) τ) (osExFrame T (osRadius am rc) τ)
        (osExAcc T (osRadius am rc) τ) 1 1 =
      secondForm (flrwMetric (osScale am) 1) (osInPoint rc τ) (osInNormal am rc τ) (osInFrame rc)
        (osInAcc rc) 1 1) :
    M' = osMass am rc ∧ (1 - 2 * M' / osRadius am rc τ) * deriv T τ = osCosChi rc := by
  have hR := osRadius_pos ham hrc hτ
  have hH' : osRadius am rc τ - 2 * M' ≠ 0 := sub_ne_zero.2 hH
  have hf : 1 - 2 * M' / osRadius am rc τ ≠ 0 := by
    rw [one_sub_div hR.ne']; exact div_ne_zero hH' hR.ne'
  have hf' : 2 * M' / osRadius am rc τ - 1 ≠ 0 := fun h => hf (by linarith)
  rw [osEx_secondForm_angular hR hH 1 (by decide), osIn_secondForm ham hrc hτ] at hK
  simp at hK
  obtain ⟨hR1, -⟩ := os_boundary_radial (rc := rc) ham hrc hτ
  have hE := osEnergy_sq (rc := rc) ham hrc
  have hET : (1 - 2 * M' / osRadius am rc τ) * deriv T τ = osCosChi rc := by
    rw [one_sub_div hR.ne', div_mul_eq_mul_div, div_eq_iff hR.ne']
    linear_combination hK
  refine ⟨?_, hET⟩
  simp [metricPair, schMetric, schD, Fin.sum_univ_four, osExteriorCurve, osExFrame,
    Matrix.diagonal_apply] at hnorm
  field_simp at hnorm
  have hkey : osRadius am rc τ * (deriv (osRadius am rc) τ ^ 2 - osCosChi rc ^ 2) =
      2 * osMass am rc - osRadius am rc τ := by
    rw [hR1, hE]; field_simp; ring
  have h2 : osRadius am rc τ * (osRadius am rc τ * (deriv (osRadius am rc) τ ^ 2 -
      osCosChi rc ^ 2) - (2 * M' - osRadius am rc τ)) = 0 := by
    linear_combination hnorm + (deriv T τ * (osRadius am rc τ - 2 * M') +
      osRadius am rc τ * osCosChi rc) * hK
  have h3 := (mul_eq_zero.1 h2).resolve_left hR.ne'
  linarith

end Coelestis.GeneralRelativity
