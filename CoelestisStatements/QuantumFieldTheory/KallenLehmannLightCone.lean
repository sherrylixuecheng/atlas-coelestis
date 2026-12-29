import Mathlib

/-!
# QF-20 · Mass-shell disintegration of a boost–null-rotation invariant measure in 3+1 dimensions

Version: momentum space of 3+1 dimensional Minkowski spacetime, signature (+,−,−,−),
momenta written `(E, p_x, p_y, p_z)`. On the open half-space `p⁺ = E + p_z > 0` use the
coordinates `(m², s, q)` with `m² = E² − |p|²`, `s = log p⁺` and `q = (p_x, p_y)`. The boosts
along `z` and the null rotations fixing the null direction `(1,0,0,1)` form a two-step solvable
subgroup of the proper orthochronous Lorentz group that fixes `m²` and acts simply transitively
on `(s, q) ∈ ℝ³` by `(s, q) ↦ (s + t, q + eˢ a)`. Lebesgue measure `ds d²q` is invariant (it is
the invariant shell measure `d³p / E` written in light-cone coordinates) and, by uniqueness of
Haar measure for this group, every invariant measure that is finite on compact mass windows
times compact light-cone windows is `ρ(dm²) ⊗ ds d²q` for a unique mass-squared measure `ρ`.

This covers the timelike (`m² > 0`) and the null (`m² = 0`, `p⁺ > 0`) shells at once.
Rotation invariance about the `x`-axis removes the remaining null ray `p⁺ = 0` of the closed
forward cone except for the origin. On each shell `m² ≥ 0` the measure `ds d²q` is `d³p / E` with
`E = √(m² + |p|²)`. Together, for a locally finite measure carried by the closed forward cone, with no
atom at the origin (after vacuum subtraction, QF-149) and invariant under these Lorentz
transformations, `μ = ∫ ρ(dm²) d³p / E_m` with `ρ` supported on `[0, ∞)`. This is the textbook
spectral form up to the conventional factor `1/2`.

Not covered: the derivation of the spectral measure, its Lorentz invariance and its spectrum
support from a Wightman two-point distribution, the temperedness of `ρ`, and the Fourier pairing
with the free two-point functions.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

/-- The boost–null-rotation group element `g = (t, a)` acting on light-cone coordinates
`x = (s, q)`: `(s, q) ↦ (s + t, q + eˢ a)`. -/
noncomputable def klLightConeAct (g x : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  (x.1 + g.1, (x.2.1 + Real.exp x.1 * g.2.1, x.2.2 + Real.exp x.1 * g.2.2))

/-- The same action on `(m², s, q)`, fixing the invariant mass squared. -/
noncomputable def klMassLightConeAct (g : ℝ × (ℝ × ℝ)) (z : ℝ × (ℝ × (ℝ × ℝ))) :
    ℝ × (ℝ × (ℝ × ℝ)) :=
  (z.1, klLightConeAct g z.2)

/-- Minkowski square `E² − p_x² − p_y² − p_z²` of a momentum `(E, p_x, p_y, p_z)`. -/
def klMinkowskiSq (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  p.1 ^ 2 - p.2.1 ^ 2 - p.2.2.1 ^ 2 - p.2.2.2 ^ 2

/-- The momentum `(E, p_x, p_y, p_z)` with mass squared `m²`, `p⁺ = eˢ` and `p_⊥ = q`;
here `p⁻ = (m² + |q|²) e⁻ˢ`, `E = (p⁺ + p⁻)/2` and `p_z = (p⁺ − p⁻)/2`. -/
noncomputable def klLightConeMomentum (z : ℝ × (ℝ × (ℝ × ℝ))) : ℝ × ℝ × ℝ × ℝ :=
  ((Real.exp z.2.1 + (z.1 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2) * Real.exp (-z.2.1)) / 2,
    z.2.2.1, z.2.2.2,
    (Real.exp z.2.1 - (z.1 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2) * Real.exp (-z.2.1)) / 2)

/-- Mass-squared and light-cone coordinates `(m², log p⁺, p_⊥)` of a momentum. -/
noncomputable def klLightConeCoord (p : ℝ × ℝ × ℝ × ℝ) : ℝ × (ℝ × (ℝ × ℝ)) :=
  (klMinkowskiSq p, Real.log (p.1 + p.2.2.2), (p.2.1, p.2.2.1))

/-- The Lorentz transformation of `g = (t, a)` on momenta: a null rotation by `a` fixing the
direction `(1,0,0,1)` followed by a boost of rapidity `t` along `z`. In light-cone components
`p⁺ ↦ eᵗ p⁺`, `p_⊥ ↦ p_⊥ + a p⁺`, `p⁻ ↦ e⁻ᵗ (p⁻ + 2 a·p_⊥ + |a|² p⁺)`. -/
noncomputable def klNullRotationBoost (g : ℝ × (ℝ × ℝ)) (p : ℝ × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  ((Real.exp g.1 * (p.1 + p.2.2.2) + Real.exp (-g.1) * ((p.1 - p.2.2.2) +
      2 * (g.2.1 * p.2.1 + g.2.2 * p.2.2.1) + (g.2.1 ^ 2 + g.2.2 ^ 2) * (p.1 + p.2.2.2))) / 2,
    p.2.1 + g.2.1 * (p.1 + p.2.2.2), p.2.2.1 + g.2.2 * (p.1 + p.2.2.2),
    (Real.exp g.1 * (p.1 + p.2.2.2) - Real.exp (-g.1) * ((p.1 - p.2.2.2) +
      2 * (g.2.1 * p.2.1 + g.2.2 * p.2.2.1) + (g.2.1 ^ 2 + g.2.2 ^ 2) * (p.1 + p.2.2.2))) / 2)

/-- Rotation by the angle `θ` about the `x`-axis, acting on `(p_y, p_z)`. -/
noncomputable def klRotYZ (θ : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1, p.2.1, p.2.2.1 * Real.cos θ - p.2.2.2 * Real.sin θ,
    p.2.2.1 * Real.sin θ + p.2.2.2 * Real.cos θ)

/-- The closed forward cone `E ≥ |p|`. -/
def klForwardCone : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 ≤ p.1 ^ 2}

/-- The longitudinal momentum `p_z = (eˢ − c e⁻ˢ)/2` along a shell fibre with
`c = m² + |p_⊥|²`. -/
noncomputable def klShellZ (c s : ℝ) : ℝ :=
  (Real.exp s - c * Real.exp (-s)) / 2

/-- The spatial momentum `(p_x, p_y, p_z)` on the shell of mass squared `m2` at light-cone
coordinates `x = (s, q)`. -/
noncomputable def klShellSpatial (m2 : ℝ) (x : ℝ × (ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  (x.2.1, x.2.2, klShellZ (m2 + x.2.1 ^ 2 + x.2.2 ^ 2) x.1)

/-- Lebesgue measure `ds d²q` is invariant under the boost–null-rotation action. -/
theorem kl_light_cone_volume_preserving (g : ℝ × (ℝ × ℝ)) :
    MeasurePreserving (klLightConeAct g) volume volume := by
  sorry

/-- The momentum built from `(m², s, q)` has Minkowski square `m²`. -/
theorem kl_light_cone_momentum_mass_sq (z : ℝ × (ℝ × (ℝ × ℝ))) :
    klMinkowskiSq (klLightConeMomentum z) = z.1 := by
  sorry

/-- Its light-cone component `E + p_z` is `eˢ`, hence positive. -/
theorem kl_light_cone_momentum_plus (z : ℝ × (ℝ × (ℝ × ℝ))) :
    (klLightConeMomentum z).1 + (klLightConeMomentum z).2.2.2 = Real.exp z.2.1 := by
  sorry

/-- Coordinates of the momentum recover `(m², s, q)`. -/
theorem kl_light_cone_coord_momentum (z : ℝ × (ℝ × (ℝ × ℝ))) :
    klLightConeCoord (klLightConeMomentum z) = z := by
  sorry

/-- On `E + p_z > 0` the momentum is recovered from its coordinates. -/
theorem kl_light_cone_momentum_coord (p : ℝ × ℝ × ℝ × ℝ) (hPlus : 0 < p.1 + p.2.2.2) :
    klLightConeMomentum (klLightConeCoord p) = p := by
  sorry

/-- The transformation preserves the Minkowski square. -/
theorem kl_null_rotation_boost_minkowski (g : ℝ × (ℝ × ℝ)) (p : ℝ × ℝ × ℝ × ℝ) :
    klMinkowskiSq (klNullRotationBoost g p) = klMinkowskiSq p := by
  sorry

/-- The coordinate action is the Lorentz transformation of the momentum. -/
theorem kl_light_cone_act_momentum (g : ℝ × (ℝ × ℝ)) (z : ℝ × (ℝ × (ℝ × ℝ))) :
    klLightConeMomentum (klMassLightConeAct g z) = klNullRotationBoost g (klLightConeMomentum z) := by
  sorry

/-- **Invariant mass-shell disintegration.** A measure on `(m², s, q)` invariant under the
boost–null-rotation group and finite on compact mass windows times compact light-cone windows
is the product of a unique mass-squared measure with Lebesgue measure `ds d²q`. -/
theorem kl_light_cone_factorization (ν : Measure (ℝ × (ℝ × (ℝ × ℝ))))
    (hInv : ∀ g, ν.map (klMassLightConeAct g) = ν)
    (hFinite : ∀ M : Set ℝ, IsCompact M → ∀ K : Set (ℝ × (ℝ × ℝ)), IsCompact K →
      ν (M ×ˢ K) < ∞) :
    ∃! ρ : Measure ℝ, ν = ρ.prod volume := by
  sorry

/-- **Momentum-space form.** A positive measure on momentum space carried by `E + p_z > 0`,
invariant under the boosts along `z` and the null rotations, and finite on compact windows of
`(m², log p⁺, p_⊥)`, is the image of `ρ(dm²) ⊗ ds d²q` under the shell parametrization for a
unique mass-squared measure `ρ`. -/
theorem kl_light_cone_momentum_factorization (μ : Measure (ℝ × ℝ × ℝ × ℝ))
    (hPlus : μ {p | p.1 + p.2.2.2 ≤ 0} = 0)
    (hInv : ∀ g, μ.map (klNullRotationBoost g) = μ)
    (hFinite : ∀ M : Set ℝ, IsCompact M → ∀ K : Set (ℝ × (ℝ × ℝ)), IsCompact K →
      μ.map klLightConeCoord (M ×ˢ K) < ∞) :
    ∃! ρ : Measure ℝ, μ = (ρ.prod volume).map klLightConeMomentum := by
  sorry

/-- **Null ray.** For a locally finite measure carried by the closed forward cone and invariant
under the rotations about the `x`-axis, the half-space `E + p_z ≤ 0` carries only the atom at
the origin. -/
theorem kl_null_ray_eq_vacuum (μ : Measure (ℝ × ℝ × ℝ × ℝ)) [IsFiniteMeasureOnCompacts μ]
    (hRot : ∀ θ, μ.map (klRotYZ θ) = μ) (hCone : μ klForwardConeᶜ = 0) :
    μ {p | p.1 + p.2.2.2 ≤ 0} = μ {0} := by
  sorry

/-- **Shell change of variables.** On the shell of mass squared `m2 ≥ 0` the light-cone
measure `ds d²q` is the invariant measure `d³p / E`, `E = √(m2 + |p|²)`. -/
theorem kl_shell_spatial_lintegral (m2 : ℝ) (hm : 0 ≤ m2) (F : ℝ × ℝ × ℝ → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ x, F (klShellSpatial m2 x) =
      ∫⁻ q : ℝ × ℝ, ∫⁻ pz : ℝ,
        ENNReal.ofReal (1 / Real.sqrt (m2 + q.1 ^ 2 + q.2 ^ 2 + pz ^ 2)) * F (q.1, q.2, pz) := by
  sorry

/-- **Källén–Lehmann spectral measure, textbook form.** A locally finite measure on momentum
space carried by the closed forward cone, with no atom at the origin, invariant under the boosts
along `z`, the null rotations and the rotations about the `x`-axis, is a superposition of the
invariant shell measures: `μ = ∫ ρ(dm²) d³p / E_m(p)` for a mass-squared measure `ρ` on
`[0, ∞)`. (The textbook `d³p / (2E)` differs by the factor 2, absorbed into `ρ`.) -/
theorem kl_spectral_shell_representation (μ : Measure (ℝ × ℝ × ℝ × ℝ))
    [IsFiniteMeasureOnCompacts μ] (hCone : μ klForwardConeᶜ = 0) (hVac : μ {0} = 0)
    (hInv : ∀ g, μ.map (klNullRotationBoost g) = μ) (hRot : ∀ θ, μ.map (klRotYZ θ) = μ) :
    ∃ ρ : Measure ℝ, ρ (Iio 0) = 0 ∧ μ = (ρ.prod volume).map klLightConeMomentum ∧
      ∀ F : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞, Measurable F →
        ∫⁻ p, F p ∂μ = ∫⁻ m2, (∫⁻ q : ℝ × ℝ, ∫⁻ pz : ℝ,
          ENNReal.ofReal (1 / Real.sqrt (m2 + q.1 ^ 2 + q.2 ^ 2 + pz ^ 2)) *
            F (Real.sqrt (m2 + q.1 ^ 2 + q.2 ^ 2 + pz ^ 2), q.1, q.2, pz)) ∂ρ := by
  sorry

end Coelestis.QuantumFieldTheory
