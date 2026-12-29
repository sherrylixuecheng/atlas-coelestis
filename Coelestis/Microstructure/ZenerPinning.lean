import Coelestis.Microstructure.ParabolicGrainGrowth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# MK-02 · Zener pinning: limiting grain radius `R_Z = 4 r / (3 f)` 

**Theory.** Zener's analysis, published by C. S. Smith (1948): small, inert, spherical second-phase
particles hold back a migrating grain boundary. Grain growth stops when the pressure that drives the
boundary (its curvature) is balanced by the pressure with which the particles pull it back. The
balance fixes a limiting grain radius that depends only on the particle radius `r` and the particle
volume fraction `f`.

**Setting and model inputs (all stated, none derived from a microscopic model).** Boundary energy
`γ > 0`, particle radius `r > 0`, particle volume fraction `0 < f`, grain radius `R > 0`.

* *Force from one particle* (`pinningForce r γ θ`). The boundary meets the sphere along a circle of
  radius `r cos θ`, where `θ` is the angle between the boundary plane and the radius to the contact
  line; the boundary tension `γ` pulls along the boundary, with component `γ sin θ` normal to the
  boundary plane. So `F(θ) = (2π r cos θ)(γ sin θ)`. Its maximum over `θ` is `π r γ`, reached at
  `θ = π/4` (45°).
* *Particles per unit volume* (`particleNumberDensity f r`): spheres of radius `r` filling the volume
  fraction `f` have number density `N_V = 3 f / (4 π r³)`, the unique `N_V` with
  `N_V · (4/3) π r³ = f`.
* *Particles per unit boundary area* (`arealParticleDensity f r`): a flat boundary is touched by
  every particle whose centre lies within distance `r` of it, i.e. in a slab of thickness `2 r`, so
  `N_A = N_V · 2 r` (random particle positions; the boundary is treated as planar on the scale of
  `r`). This gives `N_A = 3 f / (2 π r²)`. This slab density is the Gladman/Nes et al.
  version; Zener's own postulate `n_s = N_V · r` (half of it) is stated separately, MK-02.13–MK-02.17.
* *Zener pinning pressure* (`zenerPinningPressure f r γ`): every intersected particle exerts the
  maximal force, `Z = N_A · π r γ = 3 f γ / (2 r)`.
* *Driving pressure*: the curvature pressure `drivingPressure α γ R = α γ / R` of MK-07
  (`Coelestis.Microstructure.drivingPressure`, reused). **Convention:** Smith–Zener take `α = 2`,
  the Laplace pressure `2γ/R` of a spherical boundary of radius `R` (both principal curvatures
  `1/R`). This is the convention that gives the catalogued `R_Z = 4 r / (3 f)`. With `α = 1`
  (`γ/R`, one curvature, as in many later treatments) the same balance gives `2 r / (3 f)`.

**Statements.**
1. MK-02.1 `pinningForce_eq_sin_two_mul`: `F(θ) = π r γ sin 2θ`.
2. MK-02.2 `pinningForce_le_max`: `F(θ) ≤ π r γ` for all `θ` when `r, γ ≥ 0`.
3. MK-02.3 `pinningForce_pi_div_four`: `F(π/4) = π r γ`.
4. MK-02.4 `pinningForce_eq_max_iff`: for `r, γ > 0` and `θ ∈ [0, π/2]`, `F(θ) = π r γ ↔ θ = π/4`.
5. MK-02.5 `particleNumberDensity_spec`: `N_V · (4/3) π r³ = f`, and it is the only such `N_V`.
6. MK-02.6 `arealParticleDensity_eq`: `N_A = 3 f / (2 π r²)`.
7. MK-02.7 `zenerPinningPressure_eq`: `Z = 3 f γ / (2 r)`.
8. MK-02.8 `pressure_balance_iff`: for any `α`, `α γ / R = Z ↔ R = 2 α r / (3 f)`.
9. MK-02.9 `zener_limiting_radius` (main, Smith–Zener `2γ/R`): `2γ/R = Z ↔ R = 4 r / (3 f)`.
10. MK-02.10 `zener_limiting_radius_gamma_div`: with `γ/R`, `γ/R = Z ↔ R = 2 r / (3 f)`.
11. MK-02.11 `growth_stops_iff`: `2γ/R ≤ Z ↔ R_Z ≤ R` (the net driving pressure vanishes or is
    negative exactly from the Zener radius on).
12. MK-02.12 `growth_continues_iff`: `Z < 2γ/R ↔ R < R_Z`.
13. MK-02.13–MK-02.17, Zener's original route (Manohar et al. 1998, Sec. 2, Steps 2–5, Table 1):
    areal density `n_s = n_v · r = 3 f / (4 π r²)` (`zenerArealParticleDensity_eq`), pinning pressure
    `P_z = 3 f γ / (4 r)` (`zenerOriginalPinningPressure_eq`), balance with `γ/R` exactly at
    `R* = 4 r / (3 f)` (`zener_original_limiting_radius`), growth stops iff `R ≥ R*`
    (`zener_original_growth_stops_iff`), and the slab-density pressure is twice Zener's
    (`zenerPinningPressure_eq_two_mul_original`).

**Proof sketch.** `2 sin θ cos θ = sin 2θ` and `sin ≤ 1`; at `θ = π/4`, `sin(π/2) = 1`. On
`[0, π/2]`, `sin 2θ = 1` forces `cos 2θ = 0 = cos(π/2)` with `2θ ∈ [0, π]`, where `cos` is
injective. The rest is field arithmetic and `a/R ≤ b ↔ a/b ≤ R` for positive quantities.

**Not covered.** Particles that are not spheres or not randomly placed (e.g. correlated with the
boundaries, which raises `N_A`); coherent particles and the modified forces of Ashby or Hellman–Hillert;
boundary curvature on the particle scale and the dependence of the contact angle on the particle–matrix
energy; a distribution of particle sizes; particle coarsening or dissolution during annealing; the
kinetics of growth with drag `v = M (P − Z)`; grain-size distributions and the factors of later
refinements (Gladman, Hillert, Rios), which change the prefactor `4/3`.

Statements reviewed in `CoelestisStatements/Microstructure/ZenerPinning.lean`; this file proves
them under the same names. Reuses `drivingPressure` from MK-07
(`Coelestis.Microstructure.ParabolicGrainGrowth`) and Mathlib trigonometry. Catalogue id MK-02
(propositions MK-02.1 to MK-02.17).
-/

namespace Coelestis.Microstructure

open Real Set

/-- Zener's restraining force of one spherical particle of radius `r` on a boundary of energy `γ`
that meets it at angle `θ`: contact-line length `2π r cos θ` times the normal component `γ sin θ`
of the boundary tension. -/
noncomputable def pinningForce (r γ θ : ℝ) : ℝ := (2 * π * r * Real.cos θ) * (γ * Real.sin θ)

/-- Number of spherical particles of radius `r` per unit volume at volume fraction `f`:
`N_V = 3 f / (4 π r³)`. -/
noncomputable def particleNumberDensity (f r : ℝ) : ℝ := 3 * f / (4 * π * r ^ 3)

/-- Number of particles meeting a unit area of planar boundary: those with centres in a slab of
thickness `2 r`, `N_A = N_V · 2 r` (model input: random positions, planar boundary). -/
noncomputable def arealParticleDensity (f r : ℝ) : ℝ := particleNumberDensity f r * (2 * r)

/-- Zener pinning pressure: every intersected particle exerts the maximal force `π r γ`,
`Z = N_A · π r γ`. -/
noncomputable def zenerPinningPressure (f r γ : ℝ) : ℝ := arealParticleDensity f r * (π * r * γ)

/-- The Zener limiting grain radius `R_Z = 4 r / (3 f)` (Smith–Zener, driving pressure `2γ/R`). -/
noncomputable def zenerRadius (f r : ℝ) : ℝ := 4 * r / (3 * f)

/-- **MK-02.1.** The force of one particle is `F(θ) = π r γ sin 2θ`. -/
theorem pinningForce_eq_sin_two_mul (r γ θ : ℝ) :
    pinningForce r γ θ = π * r * γ * Real.sin (2 * θ) := by
  unfold pinningForce
  rw [Real.sin_two_mul]; ring

/-- **MK-02.2.** The force of one particle never exceeds `π r γ` (for `r, γ ≥ 0`). -/
theorem pinningForce_le_max {r γ : ℝ} (hr : 0 ≤ r) (hγ : 0 ≤ γ) (θ : ℝ) :
    pinningForce r γ θ ≤ π * r * γ := by
  rw [pinningForce_eq_sin_two_mul]
  have h : 0 ≤ π * r * γ := by positivity
  nlinarith [Real.sin_le_one (2 * θ)]

/-- **MK-02.3.** At `θ = π/4` (45°) the force of one particle is `π r γ`. -/
theorem pinningForce_pi_div_four (r γ : ℝ) : pinningForce r γ (π / 4) = π * r * γ := by
  rw [pinningForce_eq_sin_two_mul, show 2 * (π / 4) = π / 2 by ring, Real.sin_pi_div_two, mul_one]

/-- **MK-02.4.** For `r, γ > 0` and `0 ≤ θ ≤ π/2`, the maximal force `π r γ` is reached only at
`θ = π/4`. -/
theorem pinningForce_eq_max_iff {r γ θ : ℝ} (hr : 0 < r) (hγ : 0 < γ) (hθ : θ ∈ Icc 0 (π / 2)) :
    pinningForce r γ θ = π * r * γ ↔ θ = π / 4 := by
  rw [pinningForce_eq_sin_two_mul]
  have hpos : 0 < π * r * γ := by positivity
  constructor
  · intro h
    have hs : Real.sin (2 * θ) = 1 := by
      have := mul_left_cancel₀ hpos.ne' (h.trans (mul_one _).symm)
      exact this
    have hc : Real.cos (2 * θ) = 0 := by
      have := Real.sin_sq_add_cos_sq (2 * θ)
      rw [hs] at this
      nlinarith [sq_nonneg (Real.cos (2 * θ))]
    have h2 : 2 * θ = π / 2 := by
      apply Real.injOn_cos ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [hc, Real.cos_pi_div_two]
    linarith
  · rintro rfl
    rw [show 2 * (π / 4) = π / 2 by ring, Real.sin_pi_div_two, mul_one]

/-- **MK-02.5.** `N_V = 3 f / (4 π r³)` is the unique number density for which spheres of radius
`r > 0` fill the volume fraction `f`: `N · (4/3) π r³ = f ↔ N = N_V`. -/
theorem particleNumberDensity_spec {f r : ℝ} (hr : 0 < r) (N : ℝ) :
    N * (4 / 3 * π * r ^ 3) = f ↔ N = particleNumberDensity f r := by
  unfold particleNumberDensity
  have : (4 / 3 * π * r ^ 3) ≠ 0 := by positivity
  rw [eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith [h]

/-- **MK-02.6.** Particles per unit boundary area: `N_A = N_V · 2 r = 3 f / (2 π r²)`. -/
theorem arealParticleDensity_eq {f r : ℝ} (hr : 0 < r) :
    arealParticleDensity f r = 3 * f / (2 * π * r ^ 2) := by
  unfold arealParticleDensity particleNumberDensity
  field_simp
  ring

/-- **MK-02.7.** Zener pinning pressure `Z = (3 f / (2 π r²)) · π r γ = 3 f γ / (2 r)`. -/
theorem zenerPinningPressure_eq {f r γ : ℝ} (hr : 0 < r) :
    zenerPinningPressure f r γ = 3 * f * γ / (2 * r) := by
  rw [zenerPinningPressure, arealParticleDensity_eq hr]
  field_simp

/-- **MK-02.8.** General balance: with driving pressure `α γ / R` (any real `α`), the boundary is held
exactly when `R = 2 α r / (3 f)`. -/
theorem pressure_balance_iff {α f r γ R : ℝ} (hf : 0 < f) (hr : 0 < r) (hγ : 0 < γ)
    (hR : 0 < R) :
    drivingPressure α γ R = zenerPinningPressure f r γ ↔ R = 2 * α * r / (3 * f) := by
  rw [zenerPinningPressure_eq hr, drivingPressure, div_eq_div_iff hR.ne' (by positivity),
    eq_div_iff (by positivity)]
  constructor <;> intro h <;> nlinarith [mul_pos hf hγ]

/-- **MK-02.9 (Smith–Zener limiting radius).** With the Laplace driving pressure `2γ/R`, driving and
pinning pressures balance exactly at `R = R_Z = 4 r / (3 f)`. -/
theorem zener_limiting_radius {f r γ R : ℝ} (hf : 0 < f) (hr : 0 < r) (hγ : 0 < γ) (hR : 0 < R) :
    drivingPressure 2 γ R = zenerPinningPressure f r γ ↔ R = zenerRadius f r := by
  rw [pressure_balance_iff hf hr hγ hR, zenerRadius]
  ring_nf

/-- **MK-02.10.** With the driving pressure `γ/R` instead, the balance radius is `2 r / (3 f)`,
half of `R_Z`. -/
theorem zener_limiting_radius_gamma_div {f r γ R : ℝ} (hf : 0 < f) (hr : 0 < r) (hγ : 0 < γ)
    (hR : 0 < R) :
    drivingPressure 1 γ R = zenerPinningPressure f r γ ↔ R = 2 * r / (3 * f) := by
  rw [pressure_balance_iff hf hr hγ hR]
  ring_nf

/-- **MK-02.11.** Growth stops (driving pressure `2γ/R` at most the pinning pressure) exactly for
grains at least as large as the Zener radius. -/
theorem growth_stops_iff {f r γ R : ℝ} (hf : 0 < f) (hr : 0 < r) (hγ : 0 < γ) (hR : 0 < R) :
    drivingPressure 2 γ R ≤ zenerPinningPressure f r γ ↔ zenerRadius f r ≤ R := by
  rw [zenerPinningPressure_eq hr, drivingPressure, zenerRadius,
    div_le_div_iff₀ hR (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith [mul_pos hf hγ]

/-- **MK-02.12.** The driving pressure `2γ/R` exceeds the pinning pressure exactly for grains
smaller than the Zener radius. -/
theorem growth_continues_iff {f r γ R : ℝ} (hf : 0 < f) (hr : 0 < r) (hγ : 0 < γ) (hR : 0 < R) :
    zenerPinningPressure f r γ < drivingPressure 2 γ R ↔ R < zenerRadius f r := by
  rw [← not_le, ← not_le, growth_stops_iff hf hr hγ hR]

-- ==== appended: R-MK02-Zener (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## MK-02.13–MK-02.17 · Zener's original derivation (Smith 1948, as reconstructed by Manohar et al.)

Zener's own inputs, as Manohar, Ferry and Chandra (1998, ISIJ Int. 38, 913, Sec. 2, Steps 2–5 and
Table 1) report them: the particles per unit boundary area are `n_s = n_v · r` (Step 2, Eq. (4),
`n_s = 3 f / (4 π r²)`, a postulate for which "No explanation was given"), so the pinning pressure is
`P_z = F_s n_s = 3 f γ / (4 r)` (Step 3, Eq. (5a)); the driving pressure is `P_g = γ / R`
(Step 4, Eq. (7c), Smith's `γ/ρ_net` with `ρ_net = R`); the balance `P_z = P_g` (Step 5) gives
Zener's `R* = 4 r / (3 f)` (Table 1, column (7c)+(5a), "Likely"). The slab density `N_V · 2 r` and
`2γ/R` used above (MK-02.6–MK-02.9) are the Gladman/Nes et al. route (7e)+(5b), which Manohar's
Table 1 also marks "Likely" and which gives the same radius; MK-02.17 records why: the pinning
pressure doubles exactly as the driving pressure does. -/

/-- Zener's original areal density of particles on the boundary, `n_s = n_v · r` (Smith 1948 as
reported by Manohar et al. 1998, Step 2; model input, postulated without derivation). -/
noncomputable def zenerArealParticleDensity (f r : ℝ) : ℝ := particleNumberDensity f r * r

/-- Zener's original pinning pressure: every particle on the boundary exerts the maximal force
`π r γ`, `P_z = n_s · π r γ` (Manohar et al. 1998, Step 3). -/
noncomputable def zenerOriginalPinningPressure (f r γ : ℝ) : ℝ :=
  zenerArealParticleDensity f r * (π * r * γ)

/-- **MK-02.13 (Zener, Eq. (4) of Manohar et al.).** Zener's areal density
`n_s = n_v · r = 3 f / (4 π r²)`. -/
theorem zenerArealParticleDensity_eq {f r : ℝ} (hr : 0 < r) :
    zenerArealParticleDensity f r = 3 * f / (4 * π * r ^ 2) := by
  unfold zenerArealParticleDensity particleNumberDensity
  rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **MK-02.14 (Zener, Eq. (5a)).** Zener's original pinning pressure `P_z = 3 f γ / (4 r)`. -/
theorem zenerOriginalPinningPressure_eq {f r γ : ℝ} (hr : 0 < r) :
    zenerOriginalPinningPressure f r γ = 3 * f * γ / (4 * r) := by
  rw [zenerOriginalPinningPressure, zenerArealParticleDensity_eq hr, div_mul_eq_mul_div,
    div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **MK-02.15 (Zener's limiting radius, original route (7c)+(5a)).** With Smith's driving
pressure `γ / R`, Zener's pinning pressure balances it exactly at `R = 4 r / (3 f)`. -/
theorem zener_original_limiting_radius {f r γ R : ℝ} (hf : 0 < f) (hr : 0 < r) (hγ : 0 < γ)
    (hR : 0 < R) :
    drivingPressure 1 γ R = zenerOriginalPinningPressure f r γ ↔ R = zenerRadius f r := by
  rw [zenerOriginalPinningPressure_eq hr, drivingPressure, zenerRadius,
    div_eq_div_iff hR.ne' (by positivity), eq_div_iff (by positivity)]
  constructor <;> intro h <;> nlinarith [mul_pos hf hγ]

/-- **MK-02.16.** Original route: the driving pressure `γ / R` is at most Zener's pinning pressure
exactly for grains at least as large as `R* = 4 r / (3 f)`. -/
theorem zener_original_growth_stops_iff {f r γ R : ℝ} (hf : 0 < f) (hr : 0 < r) (hγ : 0 < γ)
    (hR : 0 < R) :
    drivingPressure 1 γ R ≤ zenerOriginalPinningPressure f r γ ↔ zenerRadius f r ≤ R := by
  rw [zenerOriginalPinningPressure_eq hr, drivingPressure, zenerRadius,
    div_le_div_iff₀ hR (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith [mul_pos hf hγ]

/-- **MK-02.17.** The Gladman/Nes slab density `N_V · 2 r` doubles Zener's pinning pressure
(`3 f γ / (2 r) = 2 · 3 f γ / (4 r)`), just as `2γ/R` doubles `γ/R`; hence both routes give
`4 r / (3 f)`. -/
theorem zenerPinningPressure_eq_two_mul_original (f r γ : ℝ) :
    zenerPinningPressure f r γ = 2 * zenerOriginalPinningPressure f r γ := by
  unfold zenerPinningPressure arealParticleDensity zenerOriginalPinningPressure
    zenerArealParticleDensity
  ring

end Coelestis.Microstructure
