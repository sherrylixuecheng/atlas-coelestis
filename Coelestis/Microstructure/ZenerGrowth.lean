import Coelestis.Microstructure.ParabolicGrainGrowth

/-!
# MK-03 · Diffusion-controlled precipitate growth `X ∝ √(D t)`

**Theory.** Zener (1949): a precipitate of composition `c_p` grows from a supersaturated solid
solution of far-field composition `c_∞`; the interface is held at the equilibrium composition
`c_i`, and growth is limited by diffusion of solute (diffusivity `D > 0`) to the interface. In the
linear-gradient (Zener) approximation the concentration rises linearly from `c_i` at the interface
to `c_∞` over a distance comparable to the precipitate thickness `X`, so the flux arriving at the
interface is `D (c_∞ − c_i) / X`. Solute balance at the moving interface,
`(c_p − c_i) dX/dt = D (c_∞ − c_i) / X`, gives

  `dX/dt = k D / X`,  with supersaturation `k = (c_∞ − c_i) / (c_p − c_i)` (`supersaturation`).

Both the linear profile and the balance are model inputs here, not derived from the diffusion
equation. The rate is `zenerGrowthRate k D X = k D / X`. For a sphere of radius `r` Zener's
quasi-stationary field gives `r · dr/dt = k D`, the same equation.

**Statements.**
1. *Supersaturation* (MK-03.1, MK-03.2): for `c_i < c_∞ < c_p`, `0 < k < 1`; and for
   `c_p ≠ c_i`, `X ≠ 0` the interface balance holds iff `dX/dt = k D / X`.
2. *Explicit solution* (MK-03.3–MK-03.5): `X(t) = √(X₀² + 2 k D t)` (`zenerThickness`) has
   `X(0) = X₀` for `X₀ ≥ 0`, is positive for `t > 0` (or `X₀ > 0`), and solves the law wherever
   it is positive.
3. *Parabolic law* (MK-03.6, MK-03.7): any `X` continuous on `[0, T]`, positive and solving the law
   on `(0, T)`, with `X(0) = X₀`, satisfies `X(t)² = X₀² + 2 k D t` on `[0, T]`; if `X₀ ≥ 0` and
   `X > 0` on `(0, T]`, then `X = zenerThickness` on `[0, T]`. The start from zero thickness,
   `X₀ = 0`, is allowed: the law need only hold for `t > 0`.
4. *Growth from zero* (MK-03.8, MK-03.9): for `X₀ = 0`, `X(t) = √(2 k D t) = √(2k) · √(D t)`.
5. *Sphere* (MK-03.10): any positive radius with `r · dr/dt = k D` on `(0, T)` has
   `r(t)² = r₀² + 2 k D t`.
6. *Growth exponent* (MK-03.11): `X(t) / √t → √(2 k D)` as `t → ∞`.

**Proof sketch.** The law is the mean-field ODE of MK-07 (`grain_radius_sq_linear`) with
`α = k`, `M = D`, `γ = 1`: the mean value theorem applied to `X(t)² − 2 k D t`, no
Picard–Lindelöf argument.

**Not covered.** The exact similarity solution of the diffusion equation (Zener's `erfc` profile
for a plate, and the exact parabolic-rate constant `λ` with `X = λ √(D t)` that it determines);
derivation of the linear profile, of the flux balance or of the spherical quasi-stationary field;
capillarity (Gibbs–Thomson shift of `c_i`), interface-reaction control, soft impingement of the
diffusion fields of neighbouring precipitates, and composition-dependent `D`; coarsening (MK-10)
and shape instability (MK-12).

Proofs of the statements in `CoelestisStatements/Microstructure/ZenerGrowth.lean`, with the same
names; `lake comparator` checks that they match. Reuses MK-07
(`Coelestis.Microstructure.ParabolicGrainGrowth`: `grain_radius_sq_linear`, `parabolicRadius`,
`parabolicRadius_div_sqrt_tendsto`). Catalogue id MK-03
(propositions MK-03.1 to MK-03.11).
-/
namespace Coelestis.Microstructure

open Real Set Filter Topology

/-- Supersaturation `k = (c_∞ − c_i) / (c_p − c_i)` of a matrix of far-field composition `c_∞`
relative to the interface composition `c_i` and the precipitate composition `c_p`. -/
noncomputable def supersaturation (cInf cI cP : ℝ) : ℝ := (cInf - cI) / (cP - cI)
/-- Zener's linear-gradient growth rate `dX/dt = k D / X` (model input). -/
noncomputable def zenerGrowthRate (k D X : ℝ) : ℝ := k * D / X
/-- The parabolic thickness `X(t) = √(X₀² + 2 k D t)`. -/
noncomputable def zenerThickness (k D X₀ t : ℝ) : ℝ := Real.sqrt (X₀ ^ 2 + 2 * k * D * t)

/-- Zener's rate is the MK-07 mean-field rate with `α = k`, `M = D`, `γ = 1`. -/
private lemma zenerGrowthRate_eq (k D X : ℝ) :
    zenerGrowthRate k D X = boundaryVelocity D (drivingPressure k 1 X) := by
  simp only [zenerGrowthRate, boundaryVelocity, drivingPressure]; ring

/-- The parabolic thickness is the MK-07 parabolic radius with `α = k`, `M = D`, `γ = 1`. -/
private lemma zenerThickness_eq_parabolicRadius (k D X₀ : ℝ) :
    zenerThickness k D X₀ = parabolicRadius k D 1 X₀ := by
  funext t; simp only [zenerThickness, parabolicRadius, mul_one]

/-- **Supersaturation (MK-03.1).** For `c_i < c_∞ < c_p`, `0 < k < 1`. -/
theorem supersaturation_pos_lt_one {cInf cI cP : ℝ} (hI : cI < cInf) (hP : cInf < cP) :
    0 < supersaturation cInf cI cP ∧ supersaturation cInf cI cP < 1 := by
  have hden : 0 < cP - cI := by linarith
  refine ⟨div_pos (by linarith) hden, ?_⟩
  rw [supersaturation, div_lt_one hden]; linarith

/-- **Interface solute balance (MK-03.2).** With the linear-gradient flux `D (c_∞ − c_i) / X`,
the balance `(c_p − c_i) v = D (c_∞ − c_i) / X` holds iff `v = k D / X`. -/
theorem interface_balance_iff {cInf cI cP D X v : ℝ} (hP : cP ≠ cI) (hX : X ≠ 0) :
    (cP - cI) * v = D * (cInf - cI) / X ↔
      v = zenerGrowthRate (supersaturation cInf cI cP) D X := by
  have hP' : cP - cI ≠ 0 := sub_ne_zero.mpr hP
  simp only [zenerGrowthRate, supersaturation]
  constructor
  · intro h
    rw [eq_div_iff hX] at h
    field_simp
    linear_combination h
  · intro h
    rw [h]; field_simp

/-- **Initial value (MK-03.3).** `X(0) = X₀` for `X₀ ≥ 0`. -/
theorem zenerThickness_zero {X₀ : ℝ} (k D : ℝ) (hX₀ : 0 ≤ X₀) : zenerThickness k D X₀ 0 = X₀ := by
  simp [zenerThickness, Real.sqrt_sq hX₀]

private lemma arg_pos {k D X₀ t : ℝ} (hk : 0 < k) (hD : 0 < D) (ht : 0 ≤ t)
    (hstart : 0 < X₀ ∨ 0 < t) : 0 < X₀ ^ 2 + 2 * k * D * t := by
  rcases hstart with h | h
  · have : 0 ≤ 2 * k * D * t := by positivity
    have : 0 < X₀ ^ 2 := by positivity
    linarith
  · have : 0 < 2 * k * D * t := by positivity
    have : 0 ≤ X₀ ^ 2 := by positivity
    linarith

/-- **Positivity (MK-03.4).** For `k, D > 0`, `t ≥ 0` and `X₀ > 0` or `t > 0` (so not both
`X₀ = 0` and `t = 0`), the parabolic thickness is positive. -/
theorem zenerThickness_pos {k D X₀ t : ℝ} (hk : 0 < k) (hD : 0 < D) (ht : 0 ≤ t)
    (hstart : 0 < X₀ ∨ 0 < t) : 0 < zenerThickness k D X₀ t :=
  Real.sqrt_pos.mpr (arg_pos hk hD ht hstart)

/-- **Existence (MK-03.5).** Under the same conditions the parabolic thickness solves Zener's law
`dX/dt = k D / X` at `t`. -/
theorem zenerThickness_hasDerivAt {k D X₀ t : ℝ} (hk : 0 < k) (hD : 0 < D)
    (ht : 0 ≤ t) (hstart : 0 < X₀ ∨ 0 < t) :
    HasDerivAt (zenerThickness k D X₀) (zenerGrowthRate k D (zenerThickness k D X₀ t)) t := by
  have hpos := zenerThickness_pos hk hD ht hstart
  have harg := (arg_pos hk hD ht hstart).ne'
  have hlin : HasDerivAt (fun s => X₀ ^ 2 + 2 * k * D * s) (2 * k * D) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * k * D)).const_add (X₀ ^ 2)
  have h : HasDerivAt (zenerThickness k D X₀)
      (2 * k * D / (2 * zenerThickness k D X₀ t)) t := hlin.sqrt harg
  convert h using 1
  simp only [zenerGrowthRate]
  field_simp

/-- **Parabolic law (MK-03.6).** Any solution of `dX/dt = k D / X` on `(0, T)`, positive there,
continuous on `[0, T]` with `X(0) = X₀`, satisfies `X(t)² = X₀² + 2 k D t` on `[0, T]`. -/
theorem zener_thickness_sq {k D X₀ T : ℝ} (X : ℝ → ℝ)
    (hcont : ContinuousOn X (Icc 0 T))
    (hpos : ∀ t ∈ Ioo 0 T, 0 < X t)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt X (zenerGrowthRate k D (X t)) t)
    (hinit : X 0 = X₀) :
    ∀ t ∈ Icc 0 T, X t ^ 2 = X₀ ^ 2 + 2 * k * D * t := by
  intro t ht
  have h := grain_radius_sq_linear (α := k) (M := D) (γ := 1) X hcont hpos
    (fun s hs => by rw [← zenerGrowthRate_eq]; exact hode s hs) hinit t ht
  linarith

/-- **Uniqueness (MK-03.7).** A solution with `X(0) = X₀ ≥ 0`, positive on `(0, T]`, equals the
parabolic thickness on `[0, T]`. -/
theorem zener_thickness_eq {k D X₀ T : ℝ} (X : ℝ → ℝ) (hX₀ : 0 ≤ X₀)
    (hcont : ContinuousOn X (Icc 0 T))
    (hpos : ∀ t ∈ Ioc 0 T, 0 < X t)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt X (zenerGrowthRate k D (X t)) t)
    (hinit : X 0 = X₀) :
    ∀ t ∈ Icc 0 T, X t = zenerThickness k D X₀ t := by
  intro t ht
  have hsq := zener_thickness_sq X hcont (fun s hs => hpos s (Ioo_subset_Ioc_self hs)) hode
    hinit t ht
  have hnn : 0 ≤ X t := by
    rcases ht.1.lt_or_eq with h0 | h0
    · exact (hpos t ⟨h0, ht.2⟩).le
    · rw [← h0, hinit]; exact hX₀
  rw [zenerThickness, ← hsq, Real.sqrt_sq hnn]

/-- **Growth from zero thickness (MK-03.8).** A solution starting at `X(0) = 0`, positive on
`(0, T]`, is `X(t) = √(2 k D t)` on `[0, T]`. -/
theorem zener_growth_from_zero {k D T : ℝ} (X : ℝ → ℝ)
    (hcont : ContinuousOn X (Icc 0 T))
    (hpos : ∀ t ∈ Ioc 0 T, 0 < X t)
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt X (zenerGrowthRate k D (X t)) t)
    (hinit : X 0 = 0) :
    ∀ t ∈ Icc 0 T, X t = Real.sqrt (2 * k * D * t) := by
  intro t ht
  rw [zener_thickness_eq X le_rfl hcont hpos hode hinit t ht, zenerThickness]
  ring_nf

/-- **`X ∝ √(D t)` (MK-03.9).** From zero thickness, `X(t) = √(2k) · √(D t)` for `k ≥ 0`. -/
theorem zenerThickness_zero_init {k : ℝ} (D t : ℝ) (hk : 0 ≤ k) :
    zenerThickness k D 0 t = Real.sqrt (2 * k) * Real.sqrt (D * t) := by
  rw [zenerThickness, ← Real.sqrt_mul (by positivity)]
  ring_nf

/-- **Spherical precipitate (MK-03.10).** A radius `r`, continuous on `[0, T]`, positive on
`(0, T)` with derivative `ṙ` satisfying `r ṙ = k D` there and `r(0) = r₀`, obeys
`r(t)² = r₀² + 2 k D t` on `[0, T]`. -/
theorem zener_sphere_radius_sq {k D r₀ T : ℝ} (r rdot : ℝ → ℝ)
    (hcont : ContinuousOn r (Icc 0 T))
    (hpos : ∀ t ∈ Ioo 0 T, 0 < r t)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt r (rdot t) t)
    (hflux : ∀ t ∈ Ioo 0 T, r t * rdot t = k * D)
    (hinit : r 0 = r₀) :
    ∀ t ∈ Icc 0 T, r t ^ 2 = r₀ ^ 2 + 2 * k * D * t := by
  refine zener_thickness_sq r hcont hpos (fun t ht => ?_) hinit
  have hrate : rdot t = zenerGrowthRate k D (r t) := by
    rw [zenerGrowthRate, ← hflux t ht]
    field_simp [(hpos t ht).ne']
  rw [← hrate]; exact hderiv t ht

/-- **Growth exponent 1/2 (MK-03.11).** `X(t) / √t → √(2 k D)` as `t → ∞`. -/
theorem zenerThickness_div_sqrt_tendsto {k D X₀ : ℝ} (hk : 0 < k) (hD : 0 < D) :
    Tendsto (fun t => zenerThickness k D X₀ t / Real.sqrt t) atTop
      (𝓝 (Real.sqrt (2 * k * D))) := by
  rw [zenerThickness_eq_parabolicRadius]
  simpa using parabolicRadius_div_sqrt_tendsto (R₀ := X₀) hk hD one_pos

end Coelestis.Microstructure
