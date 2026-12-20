import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Electromigration: Huntington–Grone drift flux and the Blech critical product

**Theory.** In a metal line carrying an electric current density `j`, the field is `E = ρ j`
(resistivity `ρ`), and a diffusing atom feels the direct-plus-electron-wind force
`F = Z* e ρ j` with effective valence `Z*` (Huntington–Grone 1961). With absolute mobility `B`
(drift velocity per unit force) the drift velocity is `v = B F`, and the Einstein relation
`D = B k T` (DD-01) turns it into `v = (D / kT) Z* e ρ j`; the atomic flux of a concentration
`c` of mobile atoms is `J = c v` (`emFlux_eq_huntingtonGrone`).

*Blech back stress.* Atoms piled up at the anode build a compressive stress there and a tensile
stress at the cathode. With atomic volume `Ω` and stress `σ(x)` (tension positive), the chemical
potential of a lattice atom is `μ₀ − Ω σ(x)`, so the stress exerts the force `Ω σ'(x)`. For the
linear profile between the cathode stress `σc` (at `x = 0`) and the anode stress `σa` (at `x = L`)
that force is `Ω (σa − σc) / L` (`hasDerivAt_stressForce`). The net flux vanishes iff
`Z* e ρ j L = Ω (σc − σa)` (`netFlux_eq_zero_iff`). If the line can sustain a stress difference
of at most `Δσ_max`, a flux-free steady state exists iff
`j L ≤ (jL)_c = Δσ_max Ω / (Z* e ρ)` (`blech_criterion`): short lines are immortal.

**Setting and assumptions.** One-dimensional line of length `L > 0`, constant coefficients,
linear response. Explicit hypotheses: Einstein relation `hEinstein : D = B k T`; positive
temperature and Boltzmann constant; positive concentration, mobility and atomic volume;
`hWind : 0 < Z* e ρ` (atoms drift with the electron wind, the usual case for `Z* < 0` once the
sign of `e` and of `j` is fixed by convention); the back-stress profile is linear (steady state of
the stress-diffusion problem without sinks). The sustainable stress difference `Δσ_max` is an
input (material yield or extrusion threshold).

**Version.** Huntington–Grone driving force in the scalar form `Z* e ρ j`; Blech threshold from
balancing that force against a uniform stress gradient.

**Not covered.** The microscopic theory of `Z*` (direct versus wind contributions), the
time-dependent Korhonen stress equation and its approach to the steady state, void nucleation
and growth, grain-boundary or interface diffusion paths, Joule heating and Black's law for the
median time to failure.

**Proof sketch.** Substitution and clearing denominators; the Blech criterion takes
`σc = Z* e ρ j L / Ω`, `σa = 0` for the converse.

Catalogue id: unassigned (new). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

/-- Electromigration driving force `F = Z* e ρ j` (field `E = ρ j` times effective charge). -/
def windForce (Zstar e ρ j : ℝ) : ℝ := Zstar * e * ρ * j

/-- Electromigration flux `J = c B F` of a concentration `c` of atoms with mobility `B`. -/
def emFlux (c B Zstar e ρ j : ℝ) : ℝ := c * (B * windForce Zstar e ρ j)

/-- **Huntington–Grone form.** Under the Einstein relation `D = B k T`,
`J = c (D / kT) Z* e ρ j`. -/
theorem emFlux_eq_huntingtonGrone {c B D k T Zstar e ρ j : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hEinstein : D = B * k * T) :
    emFlux c B Zstar e ρ j = c * (D / (k * T)) * (Zstar * e * ρ * j) := by
  subst hEinstein
  have : k * T ≠ 0 := (mul_pos hk hT).ne'
  simp only [emFlux, windForce]
  field_simp

/-- Linear stress profile between the cathode stress `σc` at `x = 0` and the anode stress `σa`
at `x = L`. -/
noncomputable def linearStress (σc σa L x : ℝ) : ℝ := σc + (σa - σc) * x / L

/-- The stress force `Ω σ'(x)` of the linear profile is `Ω (σa − σc) / L`. -/
theorem hasDerivAt_stressForce (Ω σc σa L x : ℝ) :
    HasDerivAt (fun y => Ω * linearStress σc σa L y) (Ω * ((σa - σc) / L)) x := by
  have h : HasDerivAt (fun y => σc + (σa - σc) * y / L) ((σa - σc) / L) x := by
    exact HasDerivAt.congr_deriv
      ((((hasDerivAt_id x).const_mul (σa - σc)).div_const L).const_add σc) (by ring)
  exact h.const_mul Ω

/-- Net atomic flux `c B (Z* e ρ j + Ω (σa − σc) / L)` under wind force and back stress. -/
noncomputable def netFlux (c B Zstar e ρ j Ω σc σa L : ℝ) : ℝ :=
  c * (B * (windForce Zstar e ρ j + Ω * ((σa - σc) / L)))

/-- Blech critical product `(jL)_c = Δσ Ω / (Z* e ρ)`. -/
noncomputable def blechProduct (Δσ Ω Zstar e ρ : ℝ) : ℝ := Δσ * Ω / (Zstar * e * ρ)

/-- The net flux vanishes iff the wind force balances the back-stress force:
`Z* e ρ j L = Ω (σc − σa)`. -/
theorem netFlux_eq_zero_iff {c B Zstar e ρ j Ω σc σa L : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hL : 0 < L) :
    netFlux c B Zstar e ρ j Ω σc σa L = 0 ↔ Zstar * e * ρ * j * L = Ω * (σc - σa) := by
  simp only [netFlux, windForce, mul_eq_zero, hc.ne', hB.ne', false_or]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    field_simp
    linarith

/-- **Blech criterion.** If the line sustains a stress difference `σc − σa` of at most
`Δσ_max`, a linear back-stress profile with zero net flux exists iff `j L ≤ (jL)_c`. -/
theorem blech_criterion {c B Zstar e ρ j Ω L Δσmax : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hL : 0 < L) (hΩ : 0 < Ω) (hWind : 0 < Zstar * e * ρ) :
    (∃ σc σa : ℝ, σc - σa ≤ Δσmax ∧ netFlux c B Zstar e ρ j Ω σc σa L = 0) ↔
      j * L ≤ blechProduct Δσmax Ω Zstar e ρ := by
  simp only [netFlux_eq_zero_iff hc hB hL, blechProduct, le_div_iff₀ hWind]
  constructor
  · rintro ⟨σc, σa, hΔ, hbal⟩
    have := mul_le_mul_of_nonneg_left hΔ hΩ.le
    nlinarith
  · intro h
    refine ⟨Zstar * e * ρ * j * L / Ω, 0, ?_, ?_⟩
    · rw [sub_zero, div_le_iff₀ hΩ]; nlinarith
    · rw [sub_zero]
      field_simp

end Coelestis.DefectsDiffusion
