import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Stoodfast.Physics.Electromagnetism.Electrostatics

/-!
# Born solvation energy (IM-07)

Born (1920) modelled an ion as a conducting sphere of radius `a` carrying charge `q`, immersed in
a uniform dielectric continuum of relative permittivity `ε`. The vacuum permittivity is `ε₀`.
Outside the sphere the field is the Coulomb field `E(r) = q / (4π ε₀ ε r²)`, and inside the
conductor it vanishes. The electrostatic self-energy is the field energy stored outside the
sphere,

  `W(ε) = ∫_a^∞ (ε₀ ε / 2) E(r)² 4π r² dr`,

an improper integral, written here as a Lebesgue integral over the half-line `Ioi a`. Its value
is `W(ε) = q² / (8π ε₀ ε a)`. The Born solvation free energy is the work of moving the ion from
vacuum (`ε = 1`) into the dielectric:

  `ΔG_solv = W(ε) − W(1) = −(q² / (8π ε₀ a)) (1 − 1/ε)`.

It is negative exactly when the ion is charged and `ε > 1`, and it decreases as `ε` grows.

Setting and assumptions: SI-style units with `ε₀ > 0`, radius `a > 0`, relative permittivity
`ε ≥ 1`; any real charge `q`. The Coulomb field is the vendored
`Stoodfast.Physics.EM.coulombField` with absolute permittivity `ε₀ ε`.

Not covered:
* the solvent is a linear, isotropic, homogeneous dielectric continuum (no molecular structure,
  no nonlocal or frequency-dependent response);
* no dielectric saturation near the ion, and no electrostriction;
* the cavity radius `a` is an input; how to choose it (ionic, Born or empirically fitted radii)
  is outside the model, as are non-electrostatic (cavitation, dispersion) contributions and the
  entropy/enthalpy split of `ΔG_solv`.
-/

open MeasureTheory Set Real

namespace Coelestis.Intermolecular

/-- Radial integrand of the field energy outside the ion: the energy density
`(ε₀ ε / 2) E(r)²` times the area `4π r²` of the spherical shell at radius `r`. -/
noncomputable def bornFieldEnergyDensity (q ε₀ ε r : ℝ) : ℝ :=
  (ε₀ * ε / 2) * Stoodfast.Physics.EM.coulombField q (ε₀ * ε) r ^ 2 * (4 * π * r ^ 2)

/-- Electrostatic self-energy of a charged conducting sphere of radius `a` in a dielectric of
relative permittivity `ε`: the field energy `∫_a^∞ (ε₀ ε / 2) E(r)² 4π r² dr`. -/
noncomputable def bornSelfEnergy (q ε₀ ε a : ℝ) : ℝ :=
  ∫ r in Ioi a, bornFieldEnergyDensity q ε₀ ε r

/-- Born solvation free energy: the self-energy in the dielectric minus that in vacuum. -/
noncomputable def bornSolvationEnergy (q ε₀ ε a : ℝ) : ℝ :=
  bornSelfEnergy q ε₀ ε a - bornSelfEnergy q ε₀ 1 a

/-- On the exterior of the ion the integrand is `q² / (8π ε₀ ε) · r⁻²`. -/
private theorem bornFieldEnergyDensity_eqOn (q : ℝ) {ε₀ ε a : ℝ} (hε₀ : ε₀ ≠ 0) (hε : ε ≠ 0)
    (ha : 0 < a) :
    EqOn (bornFieldEnergyDensity q ε₀ ε) (fun r => q ^ 2 / (8 * π * ε₀ * ε) * r ^ (-2 : ℝ))
      (Ioi a) := by
  intro r hr
  have hr0 : r ≠ 0 := (ha.trans hr).ne'
  simp only [bornFieldEnergyDensity, Stoodfast.Physics.EM.coulombField]
  rw [rpow_neg (ha.trans hr).le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have := pi_ne_zero
  field_simp
  ring

/-- The field-energy integrand is integrable on the exterior `(a, ∞)` of the ion. -/
theorem bornFieldEnergyDensity_integrableOn (q : ℝ) {ε₀ ε a : ℝ} (hε₀ : 0 < ε₀)
    (hε : 1 ≤ ε) (ha : 0 < a) :
    IntegrableOn (bornFieldEnergyDensity q ε₀ ε) (Ioi a) := by
  have hεpos : 0 < ε := by linarith
  have hI : IntegrableOn (fun r : ℝ => q ^ 2 / (8 * π * ε₀ * ε) * r ^ (-2 : ℝ)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha).const_mul _
  refine IntegrableOn.congr_fun hI (fun r hr => (bornFieldEnergyDensity_eqOn q hε₀.ne' hεpos.ne' ha hr).symm)
    measurableSet_Ioi

/-- **Born self-energy.** The field energy outside the sphere is `q² / (8π ε₀ ε a)`. -/
theorem bornSelfEnergy_eq (q : ℝ) {ε₀ ε a : ℝ} (hε₀ : 0 < ε₀) (hε : 1 ≤ ε) (ha : 0 < a) :
    bornSelfEnergy q ε₀ ε a = q ^ 2 / (8 * π * ε₀ * ε * a) := by
  have hεpos : 0 < ε := by linarith
  rw [bornSelfEnergy, setIntegral_congr_fun measurableSet_Ioi
    (bornFieldEnergyDensity_eqOn q hε₀.ne' hεpos.ne' ha), integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha]
  have : a ^ ((-2 : ℝ) + 1) = a⁻¹ := by
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]
  rw [this]
  field_simp
  ring

/-- **Born solvation energy.** `ΔG_solv = −(q² / (8π ε₀ a)) (1 − 1/ε)`. -/
theorem bornSolvationEnergy_eq (q : ℝ) {ε₀ ε a : ℝ} (hε₀ : 0 < ε₀) (hε : 1 ≤ ε) (ha : 0 < a) :
    bornSolvationEnergy q ε₀ ε a = -(q ^ 2 / (8 * π * ε₀ * a)) * (1 - 1 / ε) := by
  have hεpos : 0 < ε := by linarith
  rw [bornSolvationEnergy, bornSelfEnergy_eq q hε₀ hε ha, bornSelfEnergy_eq q hε₀ le_rfl ha]
  field_simp
  ring

/-- Solvation is favourable (`ΔG_solv < 0`) exactly when the ion is charged and the medium is
more polarizable than vacuum (`ε > 1`). -/
theorem bornSolvationEnergy_neg_iff (q : ℝ) {ε₀ ε a : ℝ} (hε₀ : 0 < ε₀) (hε : 1 ≤ ε)
    (ha : 0 < a) :
    bornSolvationEnergy q ε₀ ε a < 0 ↔ 1 < ε ∧ q ≠ 0 := by
  have hεpos : 0 < ε := by linarith
  rw [bornSolvationEnergy_eq q hε₀ hε ha]
  have hc : 0 < 8 * π * ε₀ * a := by positivity
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hle
      have : ε = 1 := le_antisymm (not_lt.mp hle) hε
      subst this
      norm_num at h
    · rintro rfl
      norm_num at h
  · rintro ⟨h1, hq⟩
    have hq2 : 0 < q ^ 2 := by positivity
    have hd : 0 < 1 - 1 / ε := by
      rw [sub_pos, div_lt_one hεpos]; exact h1
    have : 0 < q ^ 2 / (8 * π * ε₀ * a) * (1 - 1 / ε) := mul_pos (div_pos hq2 hc) hd
    linarith

/-- `ΔG_solv` is antitone in `ε` on `[1, ∞)`: larger relative permittivity lowers the predicted energy. -/
theorem bornSolvationEnergy_antitoneOn (q : ℝ) {ε₀ a : ℝ} (hε₀ : 0 < ε₀) (ha : 0 < a) :
    AntitoneOn (fun ε => bornSolvationEnergy q ε₀ ε a) (Ici 1) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  simp only [bornSolvationEnergy_eq q hε₀ hx ha, bornSolvationEnergy_eq q hε₀ hy ha]
  have hx0 : 0 < x := by linarith
  have hc : 0 ≤ q ^ 2 / (8 * π * ε₀ * a) := by positivity
  have : 1 / y ≤ 1 / x := one_div_le_one_div_of_le hx0 hxy
  nlinarith

/-- For a charged ion `ΔG_solv` is strictly decreasing in `ε` on `[1, ∞)`. -/
theorem bornSolvationEnergy_strictAntiOn {q ε₀ a : ℝ} (hq : q ≠ 0) (hε₀ : 0 < ε₀) (ha : 0 < a) :
    StrictAntiOn (fun ε => bornSolvationEnergy q ε₀ ε a) (Ici 1) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  simp only [bornSolvationEnergy_eq q hε₀ hx ha, bornSolvationEnergy_eq q hε₀ hy ha]
  have hx0 : 0 < x := by linarith
  have hc : 0 < q ^ 2 / (8 * π * ε₀ * a) := by positivity
  have : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx0 hxy
  nlinarith

end Coelestis.Intermolecular
