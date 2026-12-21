import Coelestis.Astrophysics.BondiTransonicProfiles
import Coelestis.Astrophysics.BondiAccretion
open Filter
open scoped Topology

/-!
# AC-16 · Physical-field reconstruction and global-solution interface

The dimensionless Mach profile is converted to physical velocity and density using the
critical sonic radius and Bondi mass flux.  The `BondiGlobalSolution` structure records the
ODE-level continuity and Bernoulli equations together with explicit far-field boundary data.
Existence of a member of this structure, and regularity at the sonic point, remain hypotheses.
-/

set_option autoImplicit false
namespace Coelestis.Astrophysics

open Filter Topology

structure BondiPhysicalParameters where
  G : ℝ
  M : ℝ
  c : ℝ
  ρinf : ℝ
  hG : 0 < G
  hM : 0 < M
  hc : 0 < c
  hρinf : 0 < ρinf

noncomputable def BondiPhysicalParameters.sonicRadius (p : BondiPhysicalParameters) : ℝ :=
  p.G * p.M / (2 * p.c ^ 2)

noncomputable def BondiPhysicalParameters.massFlux (p : BondiPhysicalParameters) : ℝ :=
  4 * Real.pi * isothermalBondiLambda * p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3

noncomputable def bondiVelocity (p : BondiPhysicalParameters) (x w : ℝ) : ℝ := p.c * w

noncomputable def bondiDensity (p : BondiPhysicalParameters) (x w : ℝ) : ℝ :=
  p.ρinf * Real.exp (3 / 2) / (x ^ 2 * w)

structure BondiGlobalSolution (p : BondiPhysicalParameters) where
  ρ : ℝ → ℝ
  v : ℝ → ℝ
  vPrime : ℝ → ℝ
  positive : ∀ r, 0 < r → 0 < ρ r ∧ 0 < v r
  continuity : ∀ r, 0 < r →
    4 * Real.pi * r ^ 2 * ρ r * v r = p.massFlux
  windEquation : ∀ r, 0 < r →
    r ^ 2 * (v r ^ 2 - p.c ^ 2) * vPrime r =
      v r * (2 * p.c ^ 2 * r - p.G * p.M)
  bernoulli : ∀ r, 0 < r →
    v r ^ 2 / 2 + p.c ^ 2 * Real.log (ρ r) - p.G * p.M / r =
      p.c ^ 2 * Real.log p.ρinf
  farFieldDensity : Tendsto ρ atTop (𝓝 p.ρinf)
  farFieldVelocity : Tendsto v atTop (𝓝 0)

/-- Reconstruction from a positive Mach value at a positive normalized radius. -/
theorem bondi_reconstruction_continuity (p : BondiPhysicalParameters) {x w : ℝ}
    (hx : 0 < x) (hw : 0 < w) :
    4 * Real.pi * (p.sonicRadius * x) ^ 2 * bondiDensity p x w *
        bondiVelocity p x w = p.massFlux := by
  dsimp [BondiPhysicalParameters.massFlux, BondiPhysicalParameters.sonicRadius]
  unfold bondiDensity bondiVelocity isothermalBondiLambda
  have hcx : p.c ^ 2 ≠ 0 := pow_ne_zero 2 p.hc.ne'
  have hden : x ^ 2 * w ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx.ne') hw.ne'
  field_simp [hden, hcx]
  ring

/-- The reconstructed fields are positive whenever the normalized radius and Mach value are. -/
theorem bondi_reconstruction_positive (p : BondiPhysicalParameters) {x w : ℝ}
    (hx : 0 < x) (hw : 0 < w) :
    0 < bondiDensity p x w ∧ 0 < bondiVelocity p x w := by
  constructor
  · unfold bondiDensity
    exact div_pos (mul_pos p.hρinf (Real.exp_pos _))
      (mul_pos (sq_pos_of_pos hx) hw)
  · unfold bondiVelocity
    exact mul_pos p.hc hw

/-- The selected positive Mach root, defined for every positive normalized radius.
This is a genuine construction from the unique root theorem, rather than an
existence witness for physical fields. -/
noncomputable def bondiMachProfile : ℝ → ℝ :=
  Classical.choose bondi_isothermal_transonic_profile

theorem bondiMachProfile_spec (x : ℝ) (hx : 0 < x) :
    IsBondiIsothermalMach x (bondiMachProfile x) := by
  exact (Classical.choose_spec bondi_isothermal_transonic_profile).1 x hx

theorem bondiMachProfile_sonic_derivative : HasDerivAt bondiMachProfile (-1) 1 := by
  exact (Classical.choose_spec bondi_isothermal_transonic_profile).2

theorem bondiMachProfile_pos (x : ℝ) (hx : 0 < x) : 0 < bondiMachProfile x :=
  (bondiMachProfile_spec x hx).1

noncomputable def bondiPhysicalVelocity (p : BondiPhysicalParameters) (r : ℝ) : ℝ :=
  bondiVelocity p (r / p.sonicRadius) (bondiMachProfile (r / p.sonicRadius))

noncomputable def bondiPhysicalDensity (p : BondiPhysicalParameters) (r : ℝ) : ℝ :=
  bondiDensity p (r / p.sonicRadius) (bondiMachProfile (r / p.sonicRadius))

theorem bondi_sonicRadius_pos (p : BondiPhysicalParameters) : 0 < p.sonicRadius := by
  dsimp [BondiPhysicalParameters.sonicRadius]
  positivity [p.hG, p.hM, p.hc]

theorem bondiPhysicalVelocity_sonic_derivative (p : BondiPhysicalParameters) :
    HasDerivAt (bondiPhysicalVelocity p) (-p.c / p.sonicRadius) p.sonicRadius := by
  have hrs : p.sonicRadius ≠ 0 := (bondi_sonicRadius_pos p).ne'
  have hx : HasDerivAt (fun r : ℝ => r / p.sonicRadius)
      (1 / p.sonicRadius) p.sonicRadius := by
    convert (hasDerivAt_id' p.sonicRadius).div_const p.sonicRadius using 1 <;>
      field_simp
  have hratio : p.sonicRadius / p.sonicRadius = (1 : ℝ) := div_self hrs
  have hprof : HasDerivAt bondiMachProfile (-1) (p.sonicRadius / p.sonicRadius) := by
    simpa [hratio] using bondiMachProfile_sonic_derivative
  have hm : HasDerivAt (fun r : ℝ => bondiMachProfile (r / p.sonicRadius))
      (-1 / p.sonicRadius) p.sonicRadius := by
    have hm0 := hprof.comp_of_eq p.sonicRadius hx (Eq.refl _)
    convert hm0 using 1 <;> simp [Function.comp_def, div_eq_mul_inv]
  have hv := (hasDerivAt_const p.sonicRadius p.c).mul hm
  change HasDerivAt (fun r : ℝ => p.c * bondiMachProfile (r / p.sonicRadius))
      (-p.c / p.sonicRadius) p.sonicRadius
  convert hv using 1 <;> simp [bondiVelocity, Function.comp_def, div_eq_mul_inv] <;> ring



theorem bondiPhysicalFields_positive (p : BondiPhysicalParameters) {r : ℝ} (hr : 0 < r) :
    0 < bondiPhysicalDensity p r ∧ 0 < bondiPhysicalVelocity p r := by
  have hrs : 0 < p.sonicRadius := bondi_sonicRadius_pos p
  have hx : 0 < r / p.sonicRadius := div_pos hr hrs
  exact bondi_reconstruction_positive p hx (bondiMachProfile_pos _ hx)

theorem bondiPhysicalFields_continuity (p : BondiPhysicalParameters) {r : ℝ} (hr : 0 < r) :
    4 * Real.pi * r ^ 2 * bondiPhysicalDensity p r * bondiPhysicalVelocity p r = p.massFlux := by
  have hrs : 0 < p.sonicRadius := bondi_sonicRadius_pos p
  have hx : 0 < r / p.sonicRadius := div_pos hr hrs
  have hcont := bondi_reconstruction_continuity p hx (bondiMachProfile_pos _ hx)
  rw [show p.sonicRadius * (r / p.sonicRadius) = r by field_simp [hrs.ne']] at hcont
  simpa [bondiPhysicalDensity, bondiPhysicalVelocity] using hcont

theorem bondiPhysicalFields_bernoulli (p : BondiPhysicalParameters) {r : ℝ} (hr : 0 < r) :
    bondiPhysicalVelocity p r ^ 2 / 2 + p.c ^ 2 * Real.log (bondiPhysicalDensity p r) -
        p.G * p.M / r = p.c ^ 2 * Real.log p.ρinf := by
  have hrs : 0 < p.sonicRadius := bondi_sonicRadius_pos p
  have hx : 0 < r / p.sonicRadius := div_pos hr hrs
  have hw : 0 < bondiMachProfile (r / p.sonicRadius) := bondiMachProfile_pos _ hx
  have hs : IsBondiIsothermalMach (r / p.sonicRadius) (bondiMachProfile (r / p.sonicRadius)) :=
    bondiMachProfile_spec _ hx
  have hρ : 0 < bondiDensity p (r / p.sonicRadius) (bondiMachProfile (r / p.sonicRadius)) :=
    (bondi_reconstruction_positive p hx hw).1
  have hlog : Real.log (bondiDensity p (r / p.sonicRadius) (bondiMachProfile (r / p.sonicRadius))) =
      Real.log p.ρinf + 3 / 2 - 2 * Real.log (r / p.sonicRadius) -
        Real.log (bondiMachProfile (r / p.sonicRadius)) := by
    unfold bondiDensity
    rw [Real.log_div (mul_pos p.hρinf (Real.exp_pos _)).ne' (mul_ne_zero (pow_ne_zero 2 hx.ne') hw.ne')]
    rw [Real.log_mul p.hρinf.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [Real.log_mul (pow_ne_zero 2 hx.ne') hw.ne', Real.log_pow]
    ring
  rw [bondiPhysicalVelocity, bondiPhysicalDensity, hlog]
  unfold bondiVelocity
  have hrel := hs.2
  unfold bondiMachPotential bondiRadiusPotential at hrel
  have hrel0 := hrel.1
  have hsonic : p.G * p.M / p.sonicRadius = 2 * p.c ^ 2 := by
    unfold BondiPhysicalParameters.sonicRadius
    field_simp [p.hG.ne', p.hM.ne', p.hc.ne']
  have hradius : r = p.sonicRadius * (r / p.sonicRadius) := by
    field_simp [hrs.ne']
  have hgrav : p.G * p.M / r = 2 * p.c ^ 2 / (r / p.sonicRadius) := by
    calc
      p.G * p.M / r = (p.G * p.M / p.sonicRadius) / (r / p.sonicRadius) := by
        field_simp [hr.ne', hrs.ne']
      _ = 2 * p.c ^ 2 / (r / p.sonicRadius) := by rw [hsonic]
  rw [hgrav]
  linear_combination p.c ^ 2 * hrel0


/-- AC-16 parent contract under explicit global existence and field uniqueness hypotheses. -/
theorem bondi_global_solution_exists_unique (p : BondiPhysicalParameters)
    (hExist : ∃ S : BondiGlobalSolution p, True)
    (hUnique : ∀ (S T : BondiGlobalSolution p), S.ρ = T.ρ ∧ S.v = T.v) :
    ∃ S : BondiGlobalSolution p,
      (∀ T : BondiGlobalSolution p, S.ρ = T.ρ ∧ S.v = T.v) := by
  rcases hExist with ⟨S, _⟩
  exact ⟨S, fun T => hUnique S T⟩

end Coelestis.Astrophysics
