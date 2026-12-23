import Coelestis.CondensedMatter.GLSupercriticalLowerBound

/-!
# CD-20 · Sign change of the planar normal–superconducting surface energy (assembly)

**Theory.** Ginzburg–Landau theory of a planar interface between a normal and a
superconducting half-space at the thermodynamic critical field. The surface energy is
positive in type-I superconductors, zero at the critical Ginzburg–Landau parameter
κ = 1/√2, and negative in type-II superconductors.

**Setting.** One-dimensional reduced model in the units of the CD-20 drafts: the Gibbs
density at the critical field is `glPlanarDensity κ f f′ A A′`
= κ⁻² f′² + A′² − √2 A′ + (1 − f²)²/2 + A² f² (`GLPlanarBogomolny`, CD-47). The admissible
energies `glInterfaceEnergies κ` (`GLWholeLineEnergy`) are the limits along the symmetric
exhaustion [−n, n] of the integrated density, over C¹ pairs (f, A) with continuous
derivatives, superconducting left end (f → 1, A → 0, A′ → 0), normal right end (f → 0,
A′ → 1/√2) and A f² → 0 at both ends. The surface energy is the infimum `sInf` of this set.
No hypothesis beyond 0 < κ (needed only on the subcritical side) is added.

**Results.**
* `gl_surface_energy_bddBelow`, `gl_surface_energy_lower`: every admissible energy is at
  least −√2 π, so the infimum is a real number for every κ.
* `gl_surface_energy_subcritical_uniform`, `gl_surface_energy_subcritical_pos`: below
  criticality the energies are bounded below by a positive constant, so the infimum is
  positive.
* `gl_surface_energy_critical_zero`, `gl_surface_energy_critical_attained`: at
  κ = 1/√2 the infimum is 0 and is attained by the critical (Bogomolny) profile.
* `gl_surface_energy_supercritical_neg`: above criticality the infimum is negative.
* `gl_surface_energy_minimum_sign`: the sign of an attained minimum.
* `gl_surface_energy_sign` (headline) and `gl_surface_energy_sign_iff`: the trichotomy.

**Proof sketch.** Re-export of `gl_subcritical_infimum_pos`, `gl_interface_uniform_positive`,
`gl_critical_infimum`, `gl_interface_transition`, `gl_minimum_sign`,
`gl_interface_energy_lower`, `gl_interface_energies_bddBelow` and
`gl_supercritical_infimum_strictly_negative`; the iff form follows by trichotomy of κ
against 1/√2.

**Not covered.** Existence of a minimizing profile away from κ = 1/√2 (the sign statements
there concern the infimum), the full three-dimensional functional, fields other than the
thermodynamic critical field, and admissible classes other than the one above.

Catalogue id: CD-20 (with CD-47 for the square completion).
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- Every admissible planar interface energy is at least −√2 π
(re-export of `gl_interface_energy_lower`). -/
theorem gl_surface_energy_lower (κ : ℝ) {E : ℝ} (hE : E ∈ glInterfaceEnergies κ) :
    -(Real.sqrt 2 * Real.pi) ≤ E :=
  gl_interface_energy_lower κ hE

/-- The admissible energies are bounded below for every κ
(re-export of `gl_interface_energies_bddBelow`). -/
theorem gl_surface_energy_bddBelow (κ : ℝ) : BddBelow (glInterfaceEnergies κ) :=
  gl_interface_energies_bddBelow κ

/-- A positive gradient coefficient κ⁻² − 2 gives a uniform positive lower bound
(re-export of `gl_interface_uniform_positive`). -/
theorem gl_surface_energy_subcritical_uniform (κ : ℝ) (hk : 0 < (κ ^ 2)⁻¹ - 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ E ∈ glInterfaceEnergies κ, ε ≤ E :=
  gl_interface_uniform_positive κ hk

/-- Below criticality the surface energy is positive
(re-export of `gl_subcritical_infimum_pos`). -/
theorem gl_surface_energy_subcritical_pos {κ : ℝ} (hk : 0 < κ)
    (h : κ < 1 / Real.sqrt 2) :
    BddBelow (glInterfaceEnergies κ) ∧ 0 < sInf (glInterfaceEnergies κ) :=
  gl_subcritical_infimum_pos hk h

/-- At criticality the surface energy is zero (re-export of `gl_critical_infimum`). -/
theorem gl_surface_energy_critical_zero :
    sInf (glInterfaceEnergies (1 / Real.sqrt 2)) = 0 :=
  gl_critical_infimum

/-- At criticality zero is attained, so it is a minimum
(the critical clause of `gl_interface_transition`). -/
theorem gl_surface_energy_critical_attained :
    IsLeast (glInterfaceEnergies (1 / Real.sqrt 2)) 0 :=
  (gl_interface_transition (1 / Real.sqrt 2) (by positivity)).2.1 rfl

/-- Above criticality the surface energy is negative
(re-export of `gl_supercritical_infimum_strictly_negative`). -/
theorem gl_surface_energy_supercritical_neg {κ : ℝ} (h : 1 / Real.sqrt 2 < κ) :
    sInf (glInterfaceEnergies κ) < 0 :=
  gl_supercritical_infimum_strictly_negative h

/-- Sign of an attained minimum (re-export of `gl_minimum_sign`). -/
theorem gl_surface_energy_minimum_sign (κ E : ℝ) (hk : 0 < κ)
    (hm : IsLeast (glInterfaceEnergies κ) E) :
    (0 < E ↔ κ < 1 / Real.sqrt 2) ∧
    (E = 0 ↔ κ = 1 / Real.sqrt 2) ∧
    (E < 0 ↔ 1 / Real.sqrt 2 < κ) :=
  gl_minimum_sign κ E hk hm

/-- **CD-20 headline.** For 0 < κ the planar N–S surface energy (infimum of the admissible
whole-line interface energies) is a real number, and it is positive for κ < 1/√2, zero and
attained for κ = 1/√2, and negative for κ > 1/√2. -/
theorem gl_surface_energy_sign (κ : ℝ) (hk : 0 < κ) :
    BddBelow (glInterfaceEnergies κ) ∧
    (κ < 1 / Real.sqrt 2 → 0 < sInf (glInterfaceEnergies κ)) ∧
    (κ = 1 / Real.sqrt 2 →
      sInf (glInterfaceEnergies κ) = 0 ∧ IsLeast (glInterfaceEnergies κ) 0) ∧
    (1 / Real.sqrt 2 < κ → sInf (glInterfaceEnergies κ) < 0) := by
  refine ⟨gl_surface_energy_bddBelow κ, fun h => (gl_surface_energy_subcritical_pos hk h).2,
    ?_, gl_surface_energy_supercritical_neg⟩
  rintro rfl
  exact ⟨gl_surface_energy_critical_zero, gl_surface_energy_critical_attained⟩

/-- The same sign change as a three-way equivalence for 0 < κ. -/
theorem gl_surface_energy_sign_iff (κ : ℝ) (hk : 0 < κ) :
    (0 < sInf (glInterfaceEnergies κ) ↔ κ < 1 / Real.sqrt 2) ∧
    (sInf (glInterfaceEnergies κ) = 0 ↔ κ = 1 / Real.sqrt 2) ∧
    (sInf (glInterfaceEnergies κ) < 0 ↔ 1 / Real.sqrt 2 < κ) := by
  obtain ⟨-, hsub, hcrit, hsup⟩ := gl_surface_energy_sign κ hk
  rcases lt_trichotomy κ (1 / Real.sqrt 2) with hlt | heq | hgt
  · have hpos := hsub hlt
    exact ⟨⟨fun _ => hlt, fun _ => hpos⟩, ⟨fun h0 => absurd h0 hpos.ne', fun h => absurd h hlt.ne⟩,
      ⟨fun h0 => absurd h0 (not_lt.2 hpos.le), fun h => absurd h (not_lt.2 hlt.le)⟩⟩
  · have hzero := (hcrit heq).1
    exact ⟨⟨fun h0 => absurd h0 (by rw [hzero]; exact lt_irrefl 0),
        fun h => absurd h (by rw [heq]; exact lt_irrefl _)⟩,
      ⟨fun _ => heq, fun _ => hzero⟩,
      ⟨fun h0 => absurd h0 (by rw [hzero]; exact lt_irrefl 0),
        fun h => absurd h (by rw [heq]; exact lt_irrefl _)⟩⟩
  · have hneg := hsup hgt
    exact ⟨⟨fun h0 => absurd h0 (not_lt.2 hneg.le), fun h => absurd h (not_lt.2 hgt.le)⟩,
      ⟨fun h0 => absurd h0 hneg.ne, fun h => absurd h hgt.ne'⟩, ⟨fun _ => hgt, fun _ => hneg⟩⟩

end Coelestis.CondensedMatter
