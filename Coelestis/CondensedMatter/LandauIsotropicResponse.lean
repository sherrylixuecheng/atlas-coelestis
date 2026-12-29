import Coelestis.CondensedMatter.LandauFermiSurfaceDOS

/-!
# CD-97 · Isotropic static response from the quadratic Landau interaction

A three-dimensional, unpolarized, zero-temperature continuum liquid has a
common local inverse of the radial dispersion for both spins. In the uniform
mode, the interaction-energy density in the spin density deviations (x, y)
is quadratic in the total density x+y and spin imbalance x-y. Its partial
derivatives shift the quasiparticle energies. For a differentiable branch,
a perturbed spin Fermi ball is filled up to the energy cutoff after subtracting
that spin's shift. Differentiation yields the two coupled linear equations;
their sum and difference give the static density and spin responses.

The result uses the isotropic quadratic interaction model, continuum state
counting, and a local equilibrium branch. It does not derive the interaction
from a microscopic Hamiltonian or establish the existence of an interacting
branch or the Galilean relation for the mass.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.CondensedMatter

/-- Isotropic interaction-energy density in the deviations of the two spin densities. -/
noncomputable def landauIsotropicInteraction (N0 : ℝ) (Fs Fa : ℝ → ℝ)
    (x y : ℝ) : ℝ :=
  (landauF0 Fs * (x + y) ^ 2 + landauF0 Fa * (x - y) ^ 2) / (2 * N0)

/-- The spin-up and spin-down energy shifts are the partial derivatives of the
isotropic interaction-energy density. -/
theorem landau_isotropic_interaction_partials (N0 x y : ℝ)
    (Fs Fa : ℝ → ℝ) (hDOS : N0 ≠ 0) :
    HasDerivAt (fun z => landauIsotropicInteraction N0 Fs Fa z y)
      ((landauF0 Fs * (x + y) + landauF0 Fa * (x - y)) / N0) x ∧
    HasDerivAt (fun z => landauIsotropicInteraction N0 Fs Fa x z)
      ((landauF0 Fs * (x + y) - landauF0 Fa * (x - y)) / N0) y := by
  constructor
  · have hTotal := (hasDerivAt_id' x).add_const y
    have hSpin := (hasDerivAt_id' x).sub_const y
    have hEnergy := (((hTotal.fun_pow 2).const_mul (landauF0 Fs)).add
      ((hSpin.fun_pow 2).const_mul (landauF0 Fa))).div_const (2 * N0)
    convert hEnergy using 1
    · rfl
    · norm_num <;> field_simp [hDOS] <;> ring
  · have hTotal := (hasDerivAt_id' y).const_add x
    have hSpin := (hasDerivAt_id' y).const_sub x
    have hEnergy := (((hTotal.fun_pow 2).const_mul (landauF0 Fs)).add
      ((hSpin.fun_pow 2).const_mul (landauF0 Fa))).div_const (2 * N0)
    convert hEnergy using 1
    · rfl
    · norm_num <;> field_simp [hDOS] <;> ring

/-- The self-consistent spin occupations yield the density derivative and the
magnetization derivative for simultaneous chemical-potential and Zeeman probes. -/
theorem landau_isotropic_static_response
    {mass pF ħ εF μB H dμ dnUp dnDown : ℝ}
    (disp radius qUp qDown Fs Fa : ℝ → ℝ)
    (hm : 0 < mass) (hpF : 0 < pF) (hħ : 0 < ħ)
    (hFermi : radius εF = pF) (hRadius : ContinuousAt radius εF)
    (hDispersion : HasDerivAt disp (pF / mass) pF)
    (hInverse : ∀ᶠ e in 𝓝 εF, disp (radius e) = e)
    (hOriginUp : qUp 0 = 0) (hOriginDown : qDown 0 = 0)
    (hDUp : HasDerivAt qUp dnUp 0) (hDDown : HasDerivAt qDown dnDown 0)
    (hStableS : 0 < 1 + landauF0 Fs) (hStableA : 0 < 1 + landauF0 Fa)
    (hFillUp : ∀ᶠ t in 𝓝 (0 : ℝ),
      qUp t = (fermiBallParticleDensity ħ (radius (εF + t * (dμ + μB * H) -
        deriv (fun z => landauIsotropicInteraction (fermiDOS mass pF ħ) Fs Fa z (qDown t))
          (qUp t))) - fermiBallParticleDensity ħ pF) / 2)
    (hFillDown : ∀ᶠ t in 𝓝 (0 : ℝ),
      qDown t = (fermiBallParticleDensity ħ (radius (εF + t * (dμ - μB * H) -
        deriv (fun z => landauIsotropicInteraction (fermiDOS mass pF ħ) Fs Fa (qUp t) z)
          (qDown t))) - fermiBallParticleDensity ħ pF) / 2) :
    HasDerivAt (fun t => qUp t + qDown t)
      (fermiDOS mass pF ħ / (1 + landauF0 Fs) * dμ) 0 ∧
    HasDerivAt (fun t => μB * (qUp t - qDown t))
      (μB ^ 2 * fermiDOS mass pF ħ / (1 + landauF0 Fa) * H) 0 := by
  let N0 := fermiDOS mass pF ħ
  have hN0 : N0 ≠ 0 := by
    unfold N0 fermiDOS
    positivity
  let δUp := (landauF0 Fs * (dnUp + dnDown) + landauF0 Fa * (dnUp - dnDown)) / N0
  let δDown := (landauF0 Fs * (dnUp + dnDown) - landauF0 Fa * (dnUp - dnDown)) / N0
  let shiftUp (t : ℝ) :=
    (landauF0 Fs * (qUp t + qDown t) + landauF0 Fa * (qUp t - qDown t)) / N0
  let shiftDown (t : ℝ) :=
    (landauF0 Fs * (qUp t + qDown t) - landauF0 Fa * (qUp t - qDown t)) / N0
  have hTotal := (hDUp.add hDDown).const_mul (landauF0 Fs)
  have hSpin := (hDUp.sub hDDown).const_mul (landauF0 Fa)
  have hShiftUp : HasDerivAt shiftUp δUp 0 := (hTotal.add hSpin).div_const N0
  have hShiftDown : HasDerivAt shiftDown δDown 0 := (hTotal.sub hSpin).div_const N0
  have hCount := fermi_ball_density_of_states disp radius hm hpF hħ hFermi hRadius
    hDispersion hInverse
  have hChannel (probe slope : ℝ) (shift q : ℝ → ℝ)
      (hShift : HasDerivAt shift slope 0) (hZero : shift 0 = 0)
      (hFill : ∀ᶠ t in 𝓝 (0 : ℝ),
        q t = (fermiBallParticleDensity ħ (radius (εF + t * probe - shift t)) -
          fermiBallParticleDensity ħ pF) / 2) :
      HasDerivAt q (N0 / 2 * (probe - slope)) 0 := by
    have hCut := (((hasDerivAt_id' (0 : ℝ)).mul_const probe).const_add εF).sub hShift
    have hCutZero : εF = εF + (0 : ℝ) * probe - shift 0 := by simp [hZero]
    have hD := (hCount.comp_of_eq 0 hCut hCutZero)
    convert ((hD.sub_const (fermiBallParticleDensity ħ pF)).div_const 2).congr_of_eventuallyEq
      hFill using 1
    dsimp only [N0]
    ring
  have hOccUp : dnUp = N0 / 2 * (dμ + μB * H - δUp) := hDUp.unique
    (hChannel _ _ shiftUp qUp hShiftUp (by simp [shiftUp, hOriginUp, hOriginDown])
      (hFillUp.mono fun t ht => by
        rwa [(landau_isotropic_interaction_partials N0 (qUp t) (qDown t) Fs Fa hN0).1.deriv] at ht))
  have hOccDown : dnDown = N0 / 2 * (dμ - μB * H - δDown) := hDDown.unique
    (hChannel _ _ shiftDown qDown hShiftDown (by simp [shiftDown, hOriginUp, hOriginDown])
      (hFillDown.mono fun t ht => by
        rwa [(landau_isotropic_interaction_partials N0 (qUp t) (qDown t) Fs Fa hN0).2.deriv] at ht))
  have hLandauUp : N0 * δUp =
      landauF0 Fs * (dnUp + dnDown) + landauF0 Fa * (dnUp - dnDown) := by
    dsimp only [δUp]
    rw [mul_comm N0, div_mul_cancel₀ _ hN0]
  have hLandauDown : N0 * δDown =
      landauF0 Fs * (dnUp + dnDown) - landauF0 Fa * (dnUp - dnDown) := by
    dsimp only [δDown]
    rw [mul_comm N0, div_mul_cancel₀ _ hN0]
  have hDensity := landau_density_response N0 μB H dμ dnUp dnDown δUp δDown Fs Fa
    hOccUp hOccDown hLandauUp hLandauDown
  have hMagnetization := landau_spin_response N0 μB H dμ dnUp dnDown δUp δDown Fs Fa
    hOccUp hOccDown hLandauUp hLandauDown
  constructor
  · convert hDUp.add hDDown using 1
    change N0 / (1 + landauF0 Fs) * dμ = dnUp + dnDown
    rw [div_mul_eq_mul_div, div_eq_iff hStableS.ne']
    linear_combination -hDensity
  · convert (hDUp.sub hDDown).const_mul μB using 1
    change μB ^ 2 * N0 / (1 + landauF0 Fa) * H = μB * (dnUp - dnDown)
    rw [div_mul_eq_mul_div, div_eq_iff hStableA.ne']
    linear_combination -μB * hMagnetization

end Coelestis.CondensedMatter
