import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Onsager reaction field (IM-09)

Onsager (1936) placed a point dipole `μ` (along `z`) at the centre of an empty spherical cavity of
radius `a` cut out of a uniform dielectric continuum of relative permittivity `ε`; `ε₀` is the
vacuum permittivity. With `r = ‖x‖` and `z = r cos θ`, the trial potentials are

* inside (`0 < r < a`): `φ_in = μ z / (4π ε₀ r³) − R z = g_in(r) cos θ`,
  `g_in(r) = μ / (4π ε₀ r²) − R r`;
* outside (`r > a`): `φ_out = A z / r³ = g_out(r) cos θ`, `g_out(r) = A / r²`.

Both are `l = 1` solutions of Laplace's equation: the radial factors satisfy
`g'' + (2/r) g' − 2 g / r² = 0` for `r > 0`. Because the angular factor `cos θ` is common,
continuity of `φ` and of the normal displacement `ε ∂ᵣφ` (permittivity `1` inside, `ε` outside)
at `r = a` reduce to the two linear equations `g_in(a) = g_out(a)` and
`g_in'(a) = ε g_out'(a)`. They hold if and only if

  `R = 2(ε − 1) μ / ((2ε + 1) 4π ε₀ a³)`,  `A = 3 μ / ((2ε + 1) 4π ε₀)`.

The uniform field `R ẑ` inside the cavity (from the `−R z` term) is the reaction field. The
reaction-field energy `−½ R μ = −(ε − 1) μ² / ((2ε + 1) 4π ε₀ a³)` is negative for a nonzero
dipole in a medium with `ε > 1`.

Setting and assumptions: SI-style units with `ε₀ > 0`, cavity radius `a > 0`, relative
permittivity `ε > 0` of the medium (so `2ε + 1 ≠ 0`); any real dipole moment `μ`.

Proof sketch: the radial ODEs follow by differentiating `r⁻²` and `r` twice. The matching
conditions are two linear equations in `(R, A)` with determinant proportional to `2ε + 1 ≠ 0`;
eliminate `A = m − R a³` (with `m = μ / (4π ε₀)`) to get `R`, then back-substitute.

Not covered:
* uniqueness only within the `l = 1` ansatz above; Laplace-equation uniqueness for the general
  transmission problem (and regularity at infinity) is not proved;
* harmonicity is stated for the radial ODE, not as `Δφ = 0` in `ℝ³`; the link to `ℝ³` is the
  identity `φ(x) = g(‖x‖) · (x₃ / ‖x‖)` for `x ≠ 0`;
* a point (not polarizable) dipole; no polarizability of the solute (the Onsager factor
  `1/(1 − f α)`), no non-spherical cavities, no frequency dependence; the Onsager dielectric
  constant of a polar liquid is a different result (vendored in `Stoodfast`).
-/

open Real

namespace Coelestis.Intermolecular

/-- Radial factor of the cavity potential: `g_in(r) = μ / (4π ε₀ r²) − R r`,
so `φ_in = g_in(r) cos θ`. -/
noncomputable def onsagerInnerRadial (μ ε₀ R r : ℝ) : ℝ :=
  μ / (4 * π * ε₀ * r ^ 2) - R * r

/-- Radial factor of the potential in the dielectric: `g_out(r) = A / r²`,
so `φ_out = g_out(r) cos θ`. -/
noncomputable def onsagerOuterRadial (A r : ℝ) : ℝ :=
  A / r ^ 2

/-- Onsager reaction-field coefficient `R = 2(ε − 1) μ / ((2ε + 1) 4π ε₀ a³)`. -/
noncomputable def onsagerReactionCoeff (μ ε₀ ε a : ℝ) : ℝ :=
  2 * (ε - 1) * μ / ((2 * ε + 1) * (4 * π * ε₀ * a ^ 3))

/-- Exterior dipole coefficient `A = 3 μ / ((2ε + 1) 4π ε₀)`. -/
noncomputable def onsagerOuterCoeff (μ ε₀ ε : ℝ) : ℝ :=
  3 * μ / ((2 * ε + 1) * (4 * π * ε₀))

/-- Energy of the dipole `μ` in the reaction field `R`: `−½ R μ`. -/
noncomputable def reactionFieldEnergy (μ R : ℝ) : ℝ :=
  -(1 / 2) * R * μ

/-- Cavity potential in `ℝ³`: `φ_in(x) = μ x₃ / (4π ε₀ ‖x‖³) − R x₃` (dipole along the third axis). -/
noncomputable def onsagerInnerPotential (μ ε₀ R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  μ * x 2 / (4 * π * ε₀ * ‖x‖ ^ 3) - R * x 2

/-- Potential in the dielectric in `ℝ³`: `φ_out(x) = A x₃ / ‖x‖³`. -/
noncomputable def onsagerOuterPotential (A : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  A * x 2 / ‖x‖ ^ 3

private theorem hasDerivAt_inner (μ ε₀ R : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (onsagerInnerRadial μ ε₀ R)
      (-(2 * (μ / (4 * π * ε₀))) * r ^ (-3 : ℤ) - R) r := by
  have hfun : onsagerInnerRadial μ ε₀ R = fun t => μ / (4 * π * ε₀) * t ^ (-2 : ℤ) - R * t := by
    funext t
    simp only [onsagerInnerRadial, zpow_neg, zpow_ofNat]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring
  rw [hfun]
  have h1 := (hasDerivAt_zpow (-2) r (Or.inl hr)).const_mul (μ / (4 * π * ε₀))
  have h2 := (hasDerivAt_id r).const_mul R
  exact (h1.sub h2).congr_deriv (by norm_num; ring)

private theorem hasDerivAt_outer (A : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (onsagerOuterRadial A) (-(2 * A) * r ^ (-3 : ℤ)) r := by
  have hfun : onsagerOuterRadial A = fun t => A * t ^ (-2 : ℤ) := by
    funext t
    simp only [onsagerOuterRadial, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  rw [hfun]
  convert (hasDerivAt_zpow (-2) r (Or.inl hr)).const_mul A using 1
  push_cast; ring

/-- **Interior harmonicity.** For `r ≠ 0` the cavity radial factor solves the `l = 1` radial
Laplace equation `g'' + (2/r) g' − 2 g / r² = 0`. -/
theorem onsagerInnerRadial_harmonic (μ ε₀ R : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (onsagerInnerRadial μ ε₀ R)) r + 2 / r * deriv (onsagerInnerRadial μ ε₀ R) r
      - 2 / r ^ 2 * onsagerInnerRadial μ ε₀ R r = 0 := by
  have hD : ∀ t, t ≠ 0 → deriv (onsagerInnerRadial μ ε₀ R) t
      = -(2 * (μ / (4 * π * ε₀))) * t ^ (-3 : ℤ) - R :=
    fun t ht => (hasDerivAt_inner μ ε₀ R ht).deriv
  have hev : deriv (onsagerInnerRadial μ ε₀ R) =ᶠ[nhds r]
      fun t => -(2 * (μ / (4 * π * ε₀))) * t ^ (-3 : ℤ) - R := by
    filter_upwards [isOpen_ne.mem_nhds hr] with t ht using hD t ht
  have hD2 : HasDerivAt (fun t : ℝ => -(2 * (μ / (4 * π * ε₀))) * t ^ (-3 : ℤ) - R)
      (-(2 * (μ / (4 * π * ε₀))) * ((-3 : ℤ) * r ^ (-3 - 1 : ℤ))) r :=
    ((hasDerivAt_zpow (-3) r (Or.inl hr)).const_mul _).sub_const R
  rw [hev.deriv_eq, hD2.deriv, hD r hr]
  simp only [onsagerInnerRadial, zpow_neg]
  norm_num
  field_simp
  ring

/-- **Exterior harmonicity.** For `r ≠ 0` the exterior radial factor solves the `l = 1` radial
Laplace equation `g'' + (2/r) g' − 2 g / r² = 0`. -/
theorem onsagerOuterRadial_harmonic (A : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (onsagerOuterRadial A)) r + 2 / r * deriv (onsagerOuterRadial A) r
      - 2 / r ^ 2 * onsagerOuterRadial A r = 0 := by
  have hD : ∀ t, t ≠ 0 → deriv (onsagerOuterRadial A) t = -(2 * A) * t ^ (-3 : ℤ) :=
    fun t ht => (hasDerivAt_outer A ht).deriv
  have hev : deriv (onsagerOuterRadial A) =ᶠ[nhds r] fun t => -(2 * A) * t ^ (-3 : ℤ) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with t ht using hD t ht
  have hD2 : HasDerivAt (fun t : ℝ => -(2 * A) * t ^ (-3 : ℤ))
      (-(2 * A) * ((-3 : ℤ) * r ^ (-3 - 1 : ℤ))) r :=
    (hasDerivAt_zpow (-3) r (Or.inl hr)).const_mul _
  rw [hev.deriv_eq, hD2.deriv, hD r hr]
  simp only [onsagerOuterRadial, zpow_neg]
  norm_num
  field_simp
  ring

/-- In `ℝ³` the cavity potential factorizes as `g_in(‖x‖) · cos θ` with `cos θ = x₃ / ‖x‖`. -/
theorem onsagerInnerPotential_eq (μ ε₀ R : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    onsagerInnerPotential μ ε₀ R x = onsagerInnerRadial μ ε₀ R ‖x‖ * (x 2 / ‖x‖) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [onsagerInnerPotential, onsagerInnerRadial]
  rcases eq_or_ne ε₀ 0 with h0 | h0
  · subst h0; simp; field_simp
  · have := pi_ne_zero
    field_simp

/-- In `ℝ³` the exterior potential factorizes as `g_out(‖x‖) · cos θ` with `cos θ = x₃ / ‖x‖`. -/
theorem onsagerOuterPotential_eq (A : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    onsagerOuterPotential A x = onsagerOuterRadial A ‖x‖ * (x 2 / ‖x‖) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [onsagerOuterPotential, onsagerOuterRadial]
  field_simp

/-- **Onsager matching.** Continuity of the potential and of `ε ∂ᵣφ` at the cavity surface
`r = a` hold exactly for the Onsager coefficients
`R = 2(ε − 1) μ / ((2ε + 1) 4π ε₀ a³)` and `A = 3 μ / ((2ε + 1) 4π ε₀)`. -/
theorem onsager_matching_iff (μ R A : ℝ) {ε₀ ε a : ℝ} (hε₀ : 0 < ε₀) (hε : 0 < ε)
    (ha : 0 < a) :
    (onsagerInnerRadial μ ε₀ R a = onsagerOuterRadial A a ∧
        deriv (onsagerInnerRadial μ ε₀ R) a = ε * deriv (onsagerOuterRadial A) a) ↔
      R = onsagerReactionCoeff μ ε₀ ε a ∧ A = onsagerOuterCoeff μ ε₀ ε := by
  rw [(hasDerivAt_inner μ ε₀ R ha.ne').deriv, (hasDerivAt_outer A ha.ne').deriv]
  simp only [onsagerInnerRadial, onsagerOuterRadial, onsagerReactionCoeff, onsagerOuterCoeff,
    zpow_neg]
  have hpi := pi_pos
  have hc : 0 < 4 * π * ε₀ := by positivity
  have h2ε : 0 < 2 * ε + 1 := by linarith
  set m := μ / (4 * π * ε₀) with hm
  have hμ : μ = m * (4 * π * ε₀) := by rw [hm]; field_simp
  rw [hμ]
  have ha2 : a ^ 2 ≠ 0 := by positivity
  have ha3 : a ^ 3 ≠ 0 := by positivity
  simp only [show ((3 : ℤ)) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
  constructor
  · rintro ⟨hcont, hflux⟩
    have e1 : A = m - R * a ^ 3 := by
      field_simp at hcont; nlinarith [hcont]
    have e2 : -(2 * m) - R * a ^ 3 = -(2 * ε * A) := by
      field_simp at hflux; linarith [hflux]
    have hR : R = 2 * (ε - 1) * m / ((2 * ε + 1) * a ^ 3) := by
      rw [eq_div_iff (by positivity)]
      rw [e1] at e2; linarith
    refine ⟨?_, ?_⟩
    · rw [hR]; field_simp
    · rw [e1, hR]; field_simp; ring
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · field_simp; ring
    · field_simp; ring

/-- **Reaction-field energy.** With the Onsager coefficient,
`−½ R μ = −(ε − 1) μ² / ((2ε + 1) 4π ε₀ a³)`. -/
theorem reactionFieldEnergy_onsager (μ : ℝ) {ε₀ ε a : ℝ} (hε₀ : 0 < ε₀) (hε : 0 < ε)
    (ha : 0 < a) :
    reactionFieldEnergy μ (onsagerReactionCoeff μ ε₀ ε a)
      = -((ε - 1) * μ ^ 2 / ((2 * ε + 1) * (4 * π * ε₀ * a ^ 3))) := by
  have hpi := pi_pos
  have h2ε : 0 < 2 * ε + 1 := by linarith
  simp only [reactionFieldEnergy, onsagerReactionCoeff]
  field_simp

/-- The reaction-field energy is negative exactly when the dipole is nonzero and the medium is
more polarizable than vacuum (`ε > 1`); here `ε ≥ 1`. -/
theorem reactionFieldEnergy_onsager_neg_iff (μ : ℝ) {ε₀ ε a : ℝ} (hε₀ : 0 < ε₀) (hε : 1 ≤ ε)
    (ha : 0 < a) :
    reactionFieldEnergy μ (onsagerReactionCoeff μ ε₀ ε a) < 0 ↔ 1 < ε ∧ μ ≠ 0 := by
  rw [reactionFieldEnergy_onsager μ hε₀ (by linarith) ha, neg_lt_zero]
  have hpi := pi_pos
  have hd : 0 < (2 * ε + 1) * (4 * π * ε₀ * a ^ 3) := by
    have : 0 < 2 * ε + 1 := by linarith
    positivity
  rw [div_pos_iff_of_pos_right hd]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hle
      have : ε = 1 := le_antisymm (not_lt.mp hle) hε
      subst this; simp at h
    · rintro rfl; simp at h
  · rintro ⟨h1, hμ⟩
    exact mul_pos (by linarith) (by positivity)

end Coelestis.Intermolecular
